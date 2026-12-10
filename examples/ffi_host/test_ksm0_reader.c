/* Standalone C host parser & verifier for Kova Ring-2 `KSM0` binary GC StackMap tables. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint32_t read_u32_le(const uint8_t* p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

int main(int argc, char** argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <file.ksm>\n", argv[0]);
        return 1;
    }
    FILE* f = fopen(argv[1], "rb");
    if (!f) { perror("fopen"); return 1; }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz < 12) { fprintf(stderr, "KSM0 too short (%ld bytes)\n", sz); fclose(f); return 1; }
    uint8_t* buf = (uint8_t*)malloc((size_t)sz);
    if (!buf || (long)fread(buf, 1, (size_t)sz, f) != sz) {
        fprintf(stderr, "read failed\n"); free(buf); fclose(f); return 1;
    }
    fclose(f);

    uint32_t magic = read_u32_le(buf + 0);
    uint32_t ver   = read_u32_le(buf + 4);
    uint32_t count = read_u32_le(buf + 8);
    if (magic != 0x004D534Bu) {
        fprintf(stderr, "bad KSM0 magic: 0x%08x\n", magic); free(buf); return 1;
    }
    if (ver != 1u) {
        fprintf(stderr, "bad KSM0 version: %u\n", ver); free(buf); return 1;
    }
    if (count == 0u) {
        fprintf(stderr, "expected >= 1 safepoint entry, got 0\n"); free(buf); return 1;
    }

    size_t pos = 12;
    for (uint32_t i = 0; i < count; ++i) {
        if (pos + 16 > (size_t)sz) {
            fprintf(stderr, "truncated safepoint %u\n", i); free(buf); return 1;
        }
        uint32_t pc    = read_u32_le(buf + pos + 0);
        uint32_t frame = read_u32_le(buf + pos + 4);
        uint32_t mask  = read_u32_le(buf + pos + 8);
        uint32_t nslot = read_u32_le(buf + pos + 12);
        pos += 16;
        if ((frame % 16u) != 0u) {
            fprintf(stderr, "safepoint %u frame_size %u not 16B aligned\n", i, frame);
            free(buf); return 1;
        }
        if (pos + (size_t)nslot * 4u > (size_t)sz) {
            fprintf(stderr, "truncated slot list at safepoint %u\n", i);
            free(buf); return 1;
        }
        for (uint32_t j = 0; j < nslot; ++j) {
            uint32_t off = read_u32_le(buf + pos + j * 4u);
            if (off + 8u > frame) {
                fprintf(stderr, "root slot off %u outside frame %u\n", off, frame);
                free(buf); return 1;
            }
        }
        pos += (size_t)nslot * 4u;
        printf("  safepoint[%u]: pc=0x%x frame=%uB callee_mask=0x%x live_slots=%u\n",
               i, pc, frame, mask, nslot);
    }
    if (pos != (size_t)sz) {
        fprintf(stderr, "trailing bytes in KSM0 (%zu != %ld)\n", pos, sz);
        free(buf); return 1;
    }
    printf("C HOST KSM0 VERIFY PASS: magic=KSM0 v%u, %u safepoint(s), %ld bytes!\n", ver, count, sz);
    free(buf);
    return 0;
}
