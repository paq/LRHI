#include "../native/vulkan.c"
#include <assert.h>
#include <stdio.h>
int main(int argc, char **argv) {
    assert(argc == 6);
    for (unsigned i = 0; i < 5; ++i) {
        FILE *f = fopen(argv[i+1], "rb");
        assert(f);
        uint32_t data[16384];
        size_t n = fread(data, 1, sizeof(data), f);
        assert(feof(f));
        fclose(f);
        assert(stage_valid(data, n, i, 3));
        assert(!stage_valid(data, n, (i+1)%5, 3));
        assert(!stage_valid(data, n-1, i, 3));
        // Mutate the actual Slang float4 links to float3 and float16.
        for (size_t k = 5; k < n / 4; k += data[k] >> 16) {
            if (data[k] == ((4u << 16) | 23) && data[k+3] == 4) {
                data[k+3] = 3;
                assert(!stage_valid(data, n, i, 3));
                data[k+3] = 4;
            }
            if (data[k] == ((3u << 16) | 22) && data[k+2] == 32) {
                data[k+2] = 16;
                assert(!stage_valid(data, n, i, 3));
                data[k+2] = 32;
            }
        }
        if (i > 0 && i < 4) assert(!stage_valid(data, n, i, 4));
    }
}
