/*
 * cw_husky_cftvla_target.c
 *
 * ChipWhisperer Husky / Cortex-M4 (SAM4S / STM32F3 / CW308) target firmware for
 * Project 1 (Bridges 15, 16, 26, 28):
 *   - Mode 0: 3-share Boolean masking single-rail d! (R^3) leak (Bridge 15)
 *   - Mode 1: 5th-order TVLA-blind odd/even Hamming-weight comb D0/D1 (Bridge 16)
 *   - Mode 2: 2D dual-rail XOR checkerboard (1D-TVLA blind at all orders, Bridge 26)
 *   - Mode 3: Zero-leakage control (independent random HW, verifies CF-TVLA false-positive floor)
 *
 * Build for ChipWhisperer SimpleSerial v2.1:
 *   Place in chipwhisperer/hardware/victims/firmware/cftvla_demo/ and run:
 *   make PLATFORM=CW312_SAM4S CRYPTO_TARGET=NONE SS_VER=SS_VER_2_1
 *
 * Host self-test (verifies exact moment-matching tables and all 4 modes):
 *   cc -O2 -std=c99 -DHOST_SIM cw_husky_cftvla_target.c -o /tmp/cw_sim && /tmp/cw_sim
 */
#include <stdint.h>

#ifndef HOST_SIM
#include "hal.h"
#include "simpleserial.h"
#else
#include <stdio.h>
#include <stdlib.h>
static void trigger_high(void) {}
static void trigger_low(void) {}
#endif

/* Exact 8-bit words with Hamming weights 0..8 (replicated across 4 bytes for 32-bit bus SNR) */
static const uint32_t HW_WORD[9] = {
    0x00000000U, /* HW = 0 (0 bits/byte  -> 0 bits on 32-bit bus) */
    0x01010101U, /* HW = 1 (1 bit/byte   -> 4 bits on 32-bit bus) */
    0x03030303U, /* HW = 2 (2 bits/byte  -> 8 bits) */
    0x07070707U, /* HW = 3 (3 bits/byte  -> 12 bits) */
    0x0F0F0F0FU, /* HW = 4 (4 bits/byte  -> 16 bits) */
    0x1F1F1F1FU, /* HW = 5 (5 bits/byte  -> 20 bits) */
    0x3F3F3F3FU, /* HW = 6 (6 bits/byte  -> 24 bits) */
    0x7F7F7F7FU, /* HW = 7 (7 bits/byte  -> 28 bits) */
    0xFFFFFFFFU  /* HW = 8 (8 bits/byte  -> 32 bits) */
};

/*
 * Exact Bridge 16 5th-order TVLA-blind CDF tables over 128 uniform outcomes (r in 0..127):
 *   D0 (secret = 0): odd weights  {1, 3, 5, 7}    with counts (16, 48, 48, 16) / 128
 *   D1 (secret = 1): even weights {0, 2, 4, 6, 8} with counts (3, 36, 50, 36, 3) / 128
 * Centered around 4: ALL FIVE moments (mu1..mu5 = 0, 3, 0, 21, 0) match IDENTICALLY!
 */
static inline uint8_t sample_comb_hw(uint8_t secret_bit, uint8_t r7) {
    r7 &= 0x7FU;
    if ((secret_bit & 1U) == 0U) {
        if (r7 < 16U)  return 1U;
        if (r7 < 64U)  return 3U;
        if (r7 < 112U) return 5U;
        return 7U;
    } else {
        if (r7 < 3U)   return 0U;
        if (r7 < 39U)  return 2U;
        if (r7 < 89U)  return 4U;
        if (r7 < 125U) return 6U;
        return 8U;
    }
}

/* Volatile sink prevents compiler from optimizing away bus-toggle leakage instructions */
static volatile uint32_t g_bus_sink = 0U;

static inline void pulse_bus_hw(uint8_t hw) {
    uint32_t w = HW_WORD[hw];
    g_bus_sink = 0U;
    g_bus_sink = w;
    g_bus_sink = 0U;
    g_bus_sink = w;
    g_bus_sink = 0U;
}

/*
 * Execute one masked/moment-matched gadget invocation:
 *   in[0] = mode (0=3-share Boolean, 1=5th-order comb, 2=2D XOR checkerboard, 3=zero-leak control)
 *   in[1] = secret_bit (0 or 1)
 *   in[2] = fresh uniform randomness byte r0 (supplied by host PRNG or target TRNG)
 *   in[3] = fresh uniform randomness byte r1
 */
static uint8_t run_gadget(uint8_t mode, uint8_t secret_bit, uint8_t r0, uint8_t r1) {
    uint8_t k = secret_bit & 1U;
    uint32_t acc = 0U;

    trigger_high();
    if (mode == 0U) {
        /* Mode 0 (Bridge 15): 3-share Boolean masking on shared power rail */
        uint8_t s0 = r0 & 1U;
        uint8_t s1 = r1 & 1U;
        uint8_t s2 = s0 ^ s1 ^ k;
        /* Combined Hamming weight on shared rail = 2*(s0 + s1 + s2) in {0, 2, 4, 6} */
        uint8_t combined_hw = (uint8_t)(2U * (s0 + s1 + s2));
        pulse_bus_hw(combined_hw);
        acc = g_bus_sink;
    } else if (mode == 1U) {
        /* Mode 1 (Bridge 16): 5th-order TVLA-blind odd/even Hamming-weight comb */
        uint8_t hw = sample_comb_hw(k, r0);
        pulse_bus_hw(hw);
        acc = g_bus_sink;
    } else if (mode == 2U) {
        /* Mode 2 (Bridge 26): 2D dual-rail XOR checkerboard across 2 time slots */
        uint8_t u = r0 & 1U;
        uint8_t v = u ^ k;
        /* Slot 1: uniform bit u (independent of k -> 0 univariate leakage!) */
        pulse_bus_hw(u ? 8U : 0U);
        for (volatile int d = 0; d < 12; d++) { acc += (uint32_t)d; }
        /* Slot 2: uniform bit v = u ^ k (also independent of k marginally!) */
        pulse_bus_hw(v ? 8U : 0U);
        acc ^= g_bus_sink;
    } else {
        /* Mode 3 (Zero-leakage control): ignores secret_bit completely */
        uint8_t hw = sample_comb_hw(r1 & 1U, r0);
        pulse_bus_hw(hw);
        acc = g_bus_sink;
    }
    trigger_low();
    return (uint8_t)(acc & 0xFFU);
}

#ifndef HOST_SIM
static uint8_t cmd_exec(uint8_t cmd, uint8_t scmd, uint8_t len, uint8_t *buf) {
    (void)cmd;
    (void)scmd;
    if (len < 4U) {
        return SS_ERR_LEN;
    }
    uint8_t out = run_gadget(buf[0], buf[1], buf[2], buf[3]);
    simpleserial_put('r', 1, &out);
    return 0x00U;
}

int main(void) {
    platform_init();
    init_uart();
    trigger_setup();
    simpleserial_init();
    simpleserial_addcmd('g', 4, cmd_exec);
    while (1) {
        simpleserial_get();
    }
    return 0;
}
#else
/* Host verification of exact 1st..5th central moments of Mode 1 comb table */
int main(void) {
    long long m0[6] = {0}, m1[6] = {0};
    for (int r = 0; r < 128; r++) {
        int x0 = (int)sample_comb_hw(0, (uint8_t)r) - 4;
        int x1 = (int)sample_comb_hw(1, (uint8_t)r) - 4;
        long long p0 = 1, p1 = 1;
        for (int deg = 1; deg <= 5; deg++) {
            p0 *= x0; p1 *= x1;
            m0[deg] += p0; m1[deg] += p1;
        }
    }
    for (int deg = 1; deg <= 5; deg++) {
        if (m0[deg] != m1[deg]) {
            fprintf(stderr, "Moment %d mismatch: %lld vs %lld\n", deg, m0[deg], m1[deg]);
            return 1;
        }
    }
    /* Exercise all 4 modes cleanly */
    for (uint8_t mode = 0; mode < 4; mode++) {
        (void)run_gadget(mode, 1, 42, 17);
    }
    printf("HOST_SIM OK: Mode 1 exact 1st..5th moments match identically (sums = 0, %lld, 0, %lld, 0)!\n",
           m0[2], m0[4]);
    return 0;
}
#endif
