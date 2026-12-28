#ifndef ETHJET_BLS_H
#define ETHJET_BLS_H

#include <stdint.h>
#include <stddef.h>

/* EIP-2537: 1 for success, 0 for invalid input, -1 for allocation failure. */
int ethjet_bls_g1add(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size);
int ethjet_bls_g1msm(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size);
int ethjet_bls_g2add(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size);
int ethjet_bls_g2msm(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size);
int ethjet_bls_pairing(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size);
int ethjet_bls_map_fp_to_g1(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size);
int ethjet_bls_map_fp2_to_g2(const uint8_t *in, size_t in_size, uint8_t *out, size_t out_size);

#endif
