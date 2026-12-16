/* Optional accelerator for bounded integer scalar products. */
#include <stdint.h>
#include <stddef.h>

void dot(size_t n, size_t m, size_t d,
         const int64_t *a, const int64_t *b, uint64_t *out) {
    for (size_t r=0; r<m; ++r) {
        for (size_t i=0; i<n; ++i) {
            __int128 z=0;
            for (size_t j=0; j<d; ++j)
                z+=(__int128)a[i*d+j]*b[r*d+j];
            unsigned __int128 t=(unsigned __int128)z;
            out[2*(r*n+i)]=(uint64_t)t;
            out[2*(r*n+i)+1]=(uint64_t)(t>>64);
        }
    }
}

