/* Exact averages of the Conway coefficients a_2, a_4, a_6 over all petal
 * diagrams with 2n+1 petals.
 *
 * The Conway polynomial comes from the Alexander matrix of the star diagram,
 * evaluated at several points modulo a prime.  No loops and no Gauss diagram
 * formula are used, so this is independent of the proof in the paper.
 *
 *   cc -O2 -o petal_average petal_average.c
 *   ./petal_average n [part parts]
 *
 * prints n, the number of diagrams, and the sums of a_2, a_4, a_6.
 * With part and parts only every parts-th permutation is used.
 */
#include <stdio.h>
#include <stdlib.h>

typedef unsigned long long u64;
#define P 2147483629ULL /* a prime below 2^31 */
#define MAXS 16         /* strands */
#define MAXC 80         /* crossings */

static int N, M;                       /* strands, crossings */
static int order[MAXS][MAXS];          /* strands met by strand a, in order */
static int name[MAXS][MAXS];           /* crossing of two strands */
static int in[MAXC], out[MAXC], over[MAXC], sign[MAXC];

static u64 power(u64 a, u64 e) {
    u64 r = 1;
    for (a %= P; e; e >>= 1, a = a * a % P)
        if (e & 1) r = r * a % P;
    return r;
}
static u64 inverse(u64 a) { return power(a, P - 2); }

static void setup(int n) {
    N = 2 * n + 1;
    M = 0;
    for (int i = 0; i < N; i++)
        for (int j = i + 2; j < N; j++)
            if (i || j != N - 1) name[i][j] = name[j][i] = M++;
    for (int a = 0; a < N; a++) {
        double key[MAXS];
        int k = 0;
        for (int j = 0; j < N; j++) {
            int d = j - a, m = abs(d);
            if (m < 2 || m == N - 1) continue;
            double t = d % 2 == 0 ? 0 : d > 0 ? N : -N;
            int p = k++;
            for (t -= d; p && key[p - 1] > t; p--) {
                key[p] = key[p - 1];
                order[a][p] = order[a][p - 1];
            }
            key[p] = t;
            order[a][p] = j;
        }
    }
}

/* Arcs, overpasses and signs of the diagram with heights h. */
static void diagram(const int *h) {
    int arc = 0;
    for (int a = 0; a < N; a++)
        for (int x = 0; x < N - 3; x++) {
            int j = order[a][x], c = name[a][j];
            if (h[a] < h[j]) {
                in[c] = arc;
                arc = (arc + 1) % M;
                out[c] = arc;
            } else
                over[c] = arc;
            int lo = a < j ? a : j, hi = a < j ? j : a;
            sign[c] = ((hi - lo) % 2 ? -1 : 1) * (h[lo] > h[hi] ? 1 : -1);
        }
}

/* A first minor of the Alexander matrix at t, modulo P. */
static u64 minor_at(u64 t) {
    static u64 A[MAXC][MAXC];
    int m = M - 1;
    u64 det = 1;
    for (int c = 0; c < m; c++) {
        for (int x = 0; x < m; x++) A[c][x] = 0;
        int o = over[c], i = sign[c] > 0 ? in[c] : out[c], k = sign[c] > 0 ? out[c] : in[c];
        if (o < m) A[c][o] = (A[c][o] + 1 + P - t) % P;
        if (i < m) A[c][i] = (A[c][i] + t) % P;
        if (k < m) A[c][k] = (A[c][k] + P - 1) % P;
    }
    for (int c = 0; c < m; c++) {
        int p = c;
        while (p < m && !A[p][c]) p++;
        if (p == m) return 0;
        if (p != c) {
            for (int x = c; x < m; x++) {
                u64 w = A[p][x];
                A[p][x] = A[c][x];
                A[c][x] = w;
            }
            det = P - det;
        }
        det = det * A[c][c] % P;
        u64 v = inverse(A[c][c]);
        for (int r = c + 1; r < m; r++) {
            if (!A[r][c]) continue;
            u64 f = P - A[r][c] * v % P;
            for (int x = c; x < m; x++) A[r][x] = (A[r][x] + f * A[c][x]) % P;
        }
    }
    return det;
}

static int next_permutation(int *p, int n) {
    int i = n - 2, j = n - 1;
    while (i >= 0 && p[i] > p[i + 1]) i--;
    if (i < 0) return 0;
    while (p[j] < p[i]) j--;
    int w = p[i]; p[i] = p[j]; p[j] = w;
    for (int x = i + 1, y = n - 1; x < y; x++, y--) { w = p[x]; p[x] = p[y]; p[y] = w; }
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 4) return 2;
    int n = atoi(argv[1]), part = argc == 4 ? atoi(argv[2]) : 0, parts = argc == 4 ? atoi(argv[3]) : 1;
    if (n < 2 || n > 6) return 2;
    setup(n);
    /* t = s^2, z = s - 1/s, w = z^2.  The degree in w is at most the genus of
     * the star diagram's Seifert surface, which is below M/2. */
    static u64 V[MAXC][2 * MAXC], t[MAXC];
    int K = M / 2 + 1;
    for (int r = 0; r < K; r++) {
        u64 s = r + 2, z = (s + P - inverse(s)) % P, x = 1;
        t[r] = s * s;
        for (int c = 0; c < K; c++, x = x * (z * z % P) % P) {
            V[r][c] = x;
            V[r][K + c] = r == c;
        }
    }
    for (int c = 0; c < K; c++) { /* invert the Vandermonde matrix */
        u64 v = inverse(V[c][c]);
        for (int x = 0; x < 2 * K; x++) V[c][x] = V[c][x] * v % P;
        for (int r = 0; r < K; r++) {
            u64 f = P - V[r][c];
            if (r != c)
                for (int x = 0; x < 2 * K; x++) V[r][x] = (V[r][x] + f * V[c][x]) % P;
        }
    }
    int h[MAXS];
    for (int i = 0; i < N; i++) h[i] = i;
    long long count = 0, index = 0, total[4] = {0};
    do {
        if (index++ % parts != part) continue;
        diagram(h);
        /* The minor is +-t^e Conway(z).  Ratios at t and 1/t give e, t = 1 the sign. */
        u64 q = minor_at(t[1]) * inverse(minor_at(inverse(t[1]))) % P, s = 1, unit = minor_at(1);
        int e = 0;
        while (e <= M && s != q) { s = s * (t[1] * t[1] % P) % P; e++; }
        if (e > M || (unit != 1 && unit != P - 1)) { fprintf(stderr, "normalization failed\n"); return 1; }
        u64 value[MAXC];
        for (int k = 0; k < K; k++) value[k] = minor_at(t[k]) * inverse(power(t[k], e)) % P * unit % P;
        for (int r = 0; r < 4 && r < K; r++) {
            u64 a = 0;
            for (int k = 0; k < K; k++) a = (a + V[r][K + k] * value[k]) % P;
            long long c = a > P / 2 ? (long long)a - (long long)P : (long long)a;
            if (r == 0 && c != 1) { fprintf(stderr, "a_0 is not 1\n"); return 1; }
            total[r] += c;
        }
        count++;
    } while (next_permutation(h + 1, N - 1));
    printf("%d %lld %lld %lld %lld\n", n, count, total[1], total[2], total[3]);
    return 0;
}
