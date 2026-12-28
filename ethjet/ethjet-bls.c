#include "ethjet-bls.h"
#include <blst.h>
#include <string.h>
#include <stdlib.h>

/* EIP-2537 encoding sizes */
#define FP_SIZE           48
#define FP_PADDING        16
#define FP_PADDED_SIZE    (FP_PADDING + FP_SIZE)   /* 64 */
#define SCALAR_SIZE       32
#define G1_POINT_SIZE     (2 * FP_PADDED_SIZE)     /* 128 */
#define G2_POINT_SIZE     (4 * FP_PADDED_SIZE)     /* 256 */
#define G1_SCALAR_PAIR    (G1_POINT_SIZE + SCALAR_SIZE)  /* 160 */
#define G2_SCALAR_PAIR    (G2_POINT_SIZE + SCALAR_SIZE)  /* 288 */
#define PAIRING_PAIR      (G1_POINT_SIZE + G2_POINT_SIZE) /* 384 */

/* BLS12-381 field modulus p (big-endian)
 * p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
 */
static const uint8_t BLS_MODULUS[48] = {
    0x1a, 0x01, 0x11, 0xea, 0x39, 0x7f, 0xe6, 0x9a,
    0x4b, 0x1b, 0xa7, 0xb6, 0x43, 0x4b, 0xac, 0xd7,
    0x64, 0x77, 0x4b, 0x84, 0xf3, 0x85, 0x12, 0xbf,
    0x67, 0x30, 0xd2, 0xa0, 0xf6, 0xb0, 0xf6, 0x24,
    0x1e, 0xab, 0xff, 0xfe, 0xb1, 0x53, 0xff, 0xff,
    0xb9, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xaa, 0xab
};

static int decode_fp(blst_fp *out, const uint8_t *in) {
    static const uint8_t zero[FP_PADDING];
    if (memcmp(in, zero, FP_PADDING) != 0 ||
        memcmp(in + FP_PADDING, BLS_MODULUS, FP_SIZE) >= 0) return 0;
    blst_fp_from_bendian(out, in + FP_PADDING);
    return 1;
}

static void encode_fp(uint8_t *out, const blst_fp *fp) {
    memset(out, 0, FP_PADDING);
    blst_bendian_from_fp(out + FP_PADDING, fp);
}

/* EIP-2537 encodes c0 before c1, unlike the compressed BLS wire format. */
static int decode_fp2(blst_fp2 *out, const uint8_t *in) {
    return decode_fp(&out->fp[0], in) && decode_fp(&out->fp[1], in + FP_PADDED_SIZE);
}

/* blst uses the same affine (0, 0) convention for infinity as EIP-2537. */
static int decode_g1_point(blst_p1_affine *out, const uint8_t *in, int subgroup_check) {
    return decode_fp(&out->x, in) && decode_fp(&out->y, in + FP_PADDED_SIZE) &&
           blst_p1_affine_on_curve(out) && (!subgroup_check || blst_p1_affine_in_g1(out));
}

static int decode_g2_point(blst_p2_affine *out, const uint8_t *in, int subgroup_check) {
    return decode_fp2(&out->x, in) && decode_fp2(&out->y, in + 2 * FP_PADDED_SIZE) &&
           blst_p2_affine_on_curve(out) && (!subgroup_check || blst_p2_affine_in_g2(out));
}

static void encode_g1_point(uint8_t *out, const blst_p1 *p) {
    blst_p1_affine a;
    blst_p1_to_affine(&a, p);
    encode_fp(out, &a.x);
    encode_fp(out + FP_PADDED_SIZE, &a.y);
}

static void encode_g2_point(uint8_t *out, const blst_p2 *p) {
    blst_p2_affine a;
    blst_p2_to_affine(&a, p);
    encode_fp(out, &a.x.fp[0]);
    encode_fp(out + FP_PADDED_SIZE, &a.x.fp[1]);
    encode_fp(out + 2 * FP_PADDED_SIZE, &a.y.fp[0]);
    encode_fp(out + 3 * FP_PADDED_SIZE, &a.y.fp[1]);
}

/* Addition alone accepts points outside the prime-order subgroup. */
int ethjet_bls_g1add(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size) {
    blst_p1_affine a, b;
    blst_p1 result;
    if (in_size != 2 * G1_POINT_SIZE || out_size != G1_POINT_SIZE ||
        !decode_g1_point(&a, in, 0) || !decode_g1_point(&b, in + G1_POINT_SIZE, 0)) return 0;
    blst_p1_from_affine(&result, &a);
    blst_p1_add_or_double_affine(&result, &result, &b);
    encode_g1_point(out, &result);
    return 1;
}

int ethjet_bls_g2add(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size) {
    blst_p2_affine a, b;
    blst_p2 result;
    if (in_size != 2 * G2_POINT_SIZE || out_size != G2_POINT_SIZE ||
        !decode_g2_point(&a, in, 0) || !decode_g2_point(&b, in + G2_POINT_SIZE, 0)) return 0;
    blst_p2_from_affine(&result, &a);
    blst_p2_add_or_double_affine(&result, &result, &b);
    encode_g2_point(out, &result);
    return 1;
}

/* Pass contiguous arrays to blst using its {first, NULL} convention.
 * Validate even zero-scalar points. Skip infinities only after decoding.
 * blst handles single-pair MSM internally; scalars use all 256 bits. */
int ethjet_bls_g1msm(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size) {
    if (out_size != G1_POINT_SIZE || in_size == 0 || in_size % G1_SCALAR_PAIR != 0) return 0;
    size_t k = in_size / G1_SCALAR_PAIR;
    blst_p1_affine *points = calloc(k, sizeof(*points));
    blst_scalar *scalars = calloc(k, sizeof(*scalars));
    int status = -1;
    if (!points || !scalars) goto cleanup;

    size_t count = 0;
    for (size_t i = 0; i < k; i++, in += G1_SCALAR_PAIR) {
        if (!decode_g1_point(&points[count], in, 1)) {
            status = 0;
            goto cleanup;
        }
        if (blst_p1_affine_is_inf(&points[count])) continue;
        blst_scalar_from_bendian(&scalars[count++], in + G1_POINT_SIZE);
    }
    if (count == 0) {
        memset(out, 0, G1_POINT_SIZE);
    } else {
        limb_t *scratch = malloc(blst_p1s_mult_pippenger_scratch_sizeof(count));
        if (!scratch) goto cleanup;
        const blst_p1_affine *ps[] = {points, NULL};
        const byte *ss[] = {scalars[0].b, NULL};
        blst_p1 result;
        blst_p1s_mult_pippenger(&result, ps, count, ss, 256, scratch);
        free(scratch);
        encode_g1_point(out, &result);
    }
    status = 1;
cleanup:
    free(points);
    free(scalars);
    return status;
}

int ethjet_bls_g2msm(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size) {
    if (out_size != G2_POINT_SIZE || in_size == 0 || in_size % G2_SCALAR_PAIR != 0) return 0;
    size_t k = in_size / G2_SCALAR_PAIR;
    blst_p2_affine *points = calloc(k, sizeof(*points));
    blst_scalar *scalars = calloc(k, sizeof(*scalars));
    int status = -1;
    if (!points || !scalars) goto cleanup;

    size_t count = 0;
    for (size_t i = 0; i < k; i++, in += G2_SCALAR_PAIR) {
        if (!decode_g2_point(&points[count], in, 1)) {
            status = 0;
            goto cleanup;
        }
        if (blst_p2_affine_is_inf(&points[count])) continue;
        blst_scalar_from_bendian(&scalars[count++], in + G2_POINT_SIZE);
    }
    if (count == 0) {
        memset(out, 0, G2_POINT_SIZE);
    } else {
        limb_t *scratch = malloc(blst_p2s_mult_pippenger_scratch_sizeof(count));
        if (!scratch) goto cleanup;
        const blst_p2_affine *ps[] = {points, NULL};
        const byte *ss[] = {scalars[0].b, NULL};
        blst_p2 result;
        blst_p2s_mult_pippenger(&result, ps, count, ss, 256, scratch);
        free(scratch);
        encode_g2_point(out, &result);
    }
    status = 1;
cleanup:
    free(points);
    free(scalars);
    return status;
}

int ethjet_bls_pairing(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size) {
    if (out_size != 32 || in_size == 0 || in_size % PAIRING_PAIR != 0) return 0;
    size_t k = in_size / PAIRING_PAIR;
    blst_p1_affine *g1 = calloc(k, sizeof(*g1));
    blst_p2_affine *g2 = calloc(k, sizeof(*g2));
    int status = -1;
    if (!g1 || !g2) goto cleanup;

    size_t count = 0;
    for (size_t i = 0; i < k; i++, in += PAIRING_PAIR) {
        if (!decode_g1_point(&g1[count], in, 1) ||
            !decode_g2_point(&g2[count], in + G1_POINT_SIZE, 1)) {
            status = 0;
            goto cleanup;
        }
        /* Both points must be valid even if this factor equals one. */
        if (!blst_p1_affine_is_inf(&g1[count]) && !blst_p2_affine_is_inf(&g2[count])) count++;
    }
    memset(out, 0, 32);
    if (count == 0) {
        out[31] = 1;
    } else {
        const blst_p1_affine *ps[] = {g1, NULL};
        const blst_p2_affine *qs[] = {g2, NULL};
        blst_fp12 result;
        blst_miller_loop_n(&result, qs, ps, count);
        blst_final_exp(&result, &result);
        out[31] = blst_fp12_is_one(&result);
    }
    status = 1;
cleanup:
    free(g1);
    free(g2);
    return status;
}

int ethjet_bls_map_fp_to_g1(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size) {
    blst_fp u;
    blst_p1 result;
    if (in_size != FP_PADDED_SIZE || out_size != G1_POINT_SIZE || !decode_fp(&u, in)) return 0;
    blst_map_to_g1(&result, &u, NULL);
    encode_g1_point(out, &result);
    return 1;
}

int ethjet_bls_map_fp2_to_g2(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size) {
    blst_fp2 u;
    blst_p2 result;
    if (in_size != 2 * FP_PADDED_SIZE || out_size != G2_POINT_SIZE || !decode_fp2(&u, in)) return 0;
    blst_map_to_g2(&result, &u, NULL);
    encode_g2_point(out, &result);
    return 1;
}
