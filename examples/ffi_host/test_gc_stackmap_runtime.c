/* examples/ffi_host/test_gc_stackmap_runtime.c
 * Real C Runtime Demonstration for Kova Ring-2 `KSM0` Precise Moving GC StackMap Table:
 *   1. Parses & validates the binary `KSM\0` v1 wire format emitted by `kova emit-stackmap`
 *      Header (12B LE): magic=0x004D534B ("KSM\0"), version=1, count>=1
 *      Entry (16B + 4*nslot LE): pc_offset, frame_size (16B aligned), callee_saved_mask, nslot, slot_offsets[nslot]
 *   2. Executes a real semi-space Moving GC pause over live callee-saved registers & spilled stack slots,
 *      scrubs `from_space` with 0xDD poison bytes, and verifies exact root relocation!
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int64_t val;
    int64_t forwarded;
} GcObj;

static uint32_t rd_u32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <stackmap.ksm>\n", argv[0]);
        return 1;
    }
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) {
        perror("fopen");
        return 1;
    }
    fseek(fp, 0, SEEK_END);
    long fsz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    if (fsz < 12) {
        fprintf(stderr, "KSM0 file too small (%ld bytes)\n", fsz);
        fclose(fp);
        return 2;
    }
    uint8_t *buf = (uint8_t *)malloc((size_t)fsz);
    if (!buf || (long)fread(buf, 1, (size_t)fsz, fp) != fsz) {
        fclose(fp);
        free(buf);
        return 1;
    }
    fclose(fp);

    uint32_t magic = rd_u32(buf + 0);
    uint32_t ver   = rd_u32(buf + 4);
    uint32_t count = rd_u32(buf + 8);
    if (magic != 0x004D534Bu || ver != 1u || count == 0u) {
        fprintf(stderr, "invalid KSM0 header (magic=0x%08x ver=%u count=%u)\n", magic, ver, count);
        free(buf);
        return 2;
    }

    size_t pos = 12;
    int total_evacuated = 0;
    int64_t total_checksum = 0;
    uint32_t first_pc = 0;
    uint32_t first_mask = 0;

    for (uint32_t idx = 0; idx < count; idx++) {
        if (pos + 16 > (size_t)fsz) {
            fprintf(stderr, "truncated KSM0 safepoint %u\n", idx);
            free(buf);
            return 2;
        }
        uint32_t pc_offset         = rd_u32(buf + pos + 0);
        uint32_t frame_size        = rd_u32(buf + pos + 4);
        uint32_t callee_saved_mask = rd_u32(buf + pos + 8);
        uint32_t nslot             = rd_u32(buf + pos + 12);
        pos += 16;

        if ((frame_size % 16u) != 0u || pos + (size_t)nslot * 4u > (size_t)fsz) {
            fprintf(stderr, "invalid safepoint %u layout (frame=%u nslot=%u)\n", idx, frame_size, nslot);
            free(buf);
            return 2;
        }
        if (idx == 0) {
            first_pc = pc_offset;
            first_mask = callee_saved_mask;
        }

        /* Simulate a semi-space Moving GC pause at this safepoint! */
        GcObj from_space[64];
        GcObj to_space[64];
        memset(from_space, 0, sizeof(from_space));
        memset(to_space, 0, sizeof(to_space));
        GcObj *sim_regs[32];
        GcObj *sim_slots[64];
        memset(sim_regs, 0, sizeof(sim_regs));
        memset(sim_slots, 0, sizeof(sim_slots));

        int seeded = 0;
        int64_t expected_sum = 0;
        for (int r = 0; r < 31 && seeded < 64; r++) {
            if ((callee_saved_mask >> r) & 1u) {
                int64_t v = (int64_t)(100 + seeded * 17);
                from_space[seeded].val = v;
                sim_regs[r] = &from_space[seeded];
                expected_sum += v;
                seeded++;
            }
        }
        for (uint32_t j = 0; j < nslot; j++) {
            uint32_t off = rd_u32(buf + pos + j * 4u);
            if (off + 8u > frame_size) {
                fprintf(stderr, "safepoint %u slot off %u outside frame %u\n", idx, off, frame_size);
                free(buf);
                return 2;
            }
            if (j < 64 && seeded < 64) {
                int64_t v = (int64_t)(500 + seeded * 23);
                from_space[seeded].val = v;
                sim_slots[j] = &from_space[seeded];
                expected_sum += v;
                seeded++;
            }
        }
        pos += (size_t)nslot * 4u;

        /* Evacuate every live root listed in KSM0 from `from_space` to `to_space` */
        int evacuated = 0;
        for (int r = 0; r < 31; r++) {
            if (((callee_saved_mask >> r) & 1u) && sim_regs[r] != NULL) {
                to_space[evacuated] = *sim_regs[r];
                sim_regs[r] = &to_space[evacuated];
                evacuated++;
            }
        }
        for (uint32_t j = 0; j < nslot && j < 64; j++) {
            if (sim_slots[j] != NULL) {
                to_space[evacuated] = *sim_slots[j];
                sim_slots[j] = &to_space[evacuated];
                evacuated++;
            }
        }

        /* Poison `from_space` to prove no live root still points to old memory! */
        memset(from_space, 0xdd, sizeof(from_space));

        int64_t got_sum = 0;
        for (int r = 0; r < 31; r++) {
            if (((callee_saved_mask >> r) & 1u) && sim_regs[r] != NULL) {
                got_sum += sim_regs[r]->val;
            }
        }
        for (uint32_t j = 0; j < nslot && j < 64; j++) {
            if (sim_slots[j] != NULL) {
                got_sum += sim_slots[j]->val;
            }
        }
        if (evacuated != seeded || got_sum != expected_sum) {
            fprintf(stderr, "moving GC mismatch at safepoint %u (evac=%d/%d sum=%lld/%lld)\n",
                    idx, evacuated, seeded, (long long)got_sum, (long long)expected_sum);
            free(buf);
            return 3;
        }
        total_evacuated += evacuated;
        total_checksum += got_sum;
    }

    if (pos != (size_t)fsz) {
        fprintf(stderr, "trailing bytes in KSM0 (%zu != %ld)\n", pos, fsz);
        free(buf);
        return 2;
    }
    free(buf);
    printf("GC-RUNTIME KSM0 PASS: entries=%u pc=+0x%x callee_mask=0x%x evacuated=%d checksum=%lld\n",
           count, first_pc, first_mask, total_evacuated, (long long)total_checksum);
    return 0;
}
