// Helper for alexander_degree.py. Reads n and N, then the n*n integer exponents w(i,j) of a matrix.
// Writes the determinant of the matrix with entries t^w(i,j) at the points t = g^k, k = 0..N-1,
// modulo the prime P = 998244353, where g = 3^((P-1)/N) has order N (N a power of two).
// Gaussian elimination in Montgomery form. Compile: cc -O2 -o alexander_det alexander_det.c
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define P 998244353u
typedef uint32_t u; typedef uint64_t U;
static u pw(u a,U e){U r=1,b=a;while(e){if(e&1)r=r*b%P;b=b*b%P;e>>=1;}return r;}
static u PI; // -p^{-1} mod 2^32
static inline u red(U x){u m=(u)x*PI;u r=(x+(U)m*P)>>32;return r>=P?r-P:r;}
int main(){int n;long N;if(scanf("%d %ld",&n,&N)!=2)return 1;int*w=malloc(sizeof(int)*n*n);
 for(int i=0;i<n*n;i++)if(scanf("%d",w+i)!=1)return 1;
 PI=1;for(int i=0;i<5;i++)PI*=2-P*PI;PI=-PI;u R=(u)(((U)1<<32)%P),R2=(U)R*R%P;
 u g=pw(3,(P-1)/N);u*tab=malloc(4*N);U x=1;for(long i=0;i<N;i++){tab[i]=red(x*R2);x=x*g%P;}
 u*A=aligned_alloc(64,(4*(size_t)n*n+63)/64*64);
 for(long k=0;k<N;k++){for(int i=0;i<n*n;i++){long e=((long)w[i]*k)%N;if(e<0)e+=N;A[i]=tab[e];}
  u d=R;int s=0;
  for(int c=0;c<n;c++){int r=c;while(r<n&&!A[r*n+c])r++;if(r==n){d=0;break;}
   if(r!=c){s^=1;for(int j=c;j<n;j++){u t=A[r*n+j];A[r*n+j]=A[c*n+j];A[c*n+j]=t;}}
   d=red((U)d*A[c*n+c]);u iv=red((U)pw(red(A[c*n+c]),P-2)*R2);
   u*restrict q=A+c*n;
   for(int i=c+1;i<n;i++){u*restrict a=A+i*n;u f=a[c];if(!f)continue;f=P-red((U)f*iv);
    for(int j=c+1;j<n;j++){U y=(U)f*q[j];u m=(u)y*PI;u z=(y+(U)m*P)>>32;u v=a[j]+z;v=v>=P?v-P:v;a[j]=v>=P?v-P:v;}}}
  d=red(d);if(s&&d)d=P-d;printf("%u\n",d);}
}
