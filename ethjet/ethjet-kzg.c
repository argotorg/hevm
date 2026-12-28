#include <ckzg.h>
#include <kzg-trusted-setup-data.h>
#include <stdlib.h>
#include <string.h>

/* BLS modulus as bytes (big-endian)
 * 52435875175126190479447740508185965837690552500527637822603658699938581184513 */
static const uint8_t OUTPUT_BLS_MODULUS[32] = {
    0x73, 0xed, 0xa7, 0x53, 0x29, 0x9d, 0x7d, 0x48,
    0x33, 0x39, 0xd8, 0x08, 0x09, 0xa1, 0xd8, 0x05,
    0x53, 0xbd, 0xa4, 0x02, 0xff, 0xfe, 0x5b, 0xfe,
    0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01
};

KZGSettings *ethjet_kzg_init(void) {
    KZGSettings *settings = malloc(sizeof(*settings));
    if (!settings) return NULL;
    if (load_trusted_setup(settings,
                           kzg_g1_monomial, sizeof(kzg_g1_monomial),
                           kzg_g1_lagrange, sizeof(kzg_g1_lagrange),
                           kzg_g2_monomial, sizeof(kzg_g2_monomial), 0) != C_KZG_OK) {
        /* load_trusted_setup releases its internal allocations on failure. */
        free(settings);
        return NULL;
    }
    return settings;
}

void ethjet_kzg_free(KZGSettings *settings) {
    free_trusted_setup(settings);
    free(settings);
}

int ethjet_point_evaluation(const KZGSettings *settings,
                            const uint8_t *in, size_t in_size,
                            uint8_t *out, size_t out_size) {
    if (in_size != 192 || out_size != 64) return 0;

    Bytes32 z, y, versioned_hash;
    Bytes48 commitment, proof;
    memcpy(z.bytes, in + 32, 32);
    memcpy(y.bytes, in + 64, 32);
    memcpy(commitment.bytes, in + 96, 48);
    memcpy(proof.bytes, in + 144, 48);
    blst_sha256(versioned_hash.bytes, commitment.bytes, 48);
    versioned_hash.bytes[0] = 1;
    if (memcmp(in, versioned_hash.bytes, 32) != 0) return 0;

    /* c-kzg checks canonical z and y and validates both compressed G1 points. */
    bool ok = false;
    C_KZG_RET ret = verify_kzg_proof(&ok, &commitment, &z, &y, &proof, settings);
    if (ret == C_KZG_BADARGS) return 0;
    if (ret != C_KZG_OK) return -1;
    if (!ok) return 0;

    memset(out, 0, 32);
    out[30] = 0x10; /* FIELD_ELEMENTS_PER_BLOB = 4096 */
    memcpy(out + 32, OUTPUT_BLS_MODULUS, 32);
    return 1;
}
