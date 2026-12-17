/* Exact enumeration of T_k over F_{3^m}, with no floating point.
 * The only large buffer is shared by the forward and inverse transforms.
 * Compile with GCC or Clang (requires __int128). */
#ifdef LEAN_MINGW
extern int __mingw_printf(const char *, ...);
#define printf __mingw_printf
extern void *calloc(unsigned long long, unsigned long long);
extern void free(void *);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#include "relations.h"
typedef unsigned int u32;
typedef unsigned long long u64;
typedef long long i64;
typedef __int128 i128;
#define REQUIRE(c) do { if (!(c)) { printf("check failed at line %d\n", __LINE__); return 1; } } while (0)
static const u32 P = 3221225473u; /* 3*2^30 + 1 */
static inline u32 mul(u32 a,u32 b) { return (u64)a*b % P; }
static inline u32 add(u32 a,u32 b) {
    u64 t=(u64)a+b;
    return (u32)(t>=P?t-P:t);
}
static inline u32 sub(u32 a,u32 b) { return a>=b?a-b:P-(b-a); }
static inline i64 balanced(u32 a) { return a>P/2?(i64)a-P:(i64)a; }
static u32 power(u32 a,u32 n) {
    u32 v=1;
    for (;n;n>>=1,a=mul(a,a)) if(n&1) v=mul(v,a);
    return v;
}

static void ntt(u32 *a,u32 n,int inverse) {
    for(u32 i=1,j=0;i<n;i++) {
        u32 bit=n/2;
        for(;j&bit;bit>>=1) j^=bit;
        j^=bit;
        if(i<j) { u32 t=a[i];a[i]=a[j];a[j]=t; }
    }
    for(u32 len=2;len<=n;len*=2) {
        u32 step=power(5,(P-1)/len);
        if(inverse) step=power(step,P-2);
        for(u32 i=0;i<n;i+=len) {
            u32 w=1;
            for(u32 j=i;j<i+len/2;j++) {
                u32 x=a[j],y=mul(w,a[j+len/2]);
                a[j]=add(x,y);
                a[j+len/2]=sub(x,y);
                w=mul(w,step);
            }
        }
    }
    if(inverse) {
        u32 t=power(n,P-2);
        for(u32 i=0;i<n;i++) a[i]=mul(a[i],t);
    }
}

/* Trace of the powers of a primitive element. Newton sums for the first m
 * terms, followed by the linear recurrence from the generator polynomial. */
static void traces(unsigned char *tr,u32 L,u32 m) {
    u32 c[18],k=relations[m];
    for(u32 j=0;j<m;j++,k/=3) c[j]=k%3;
    tr[0]=m%3;
    for(u32 i=1;i<m;i++) {
        u32 val=i*c[m-i];
        for(u32 j=1;j<i;j++) val+=c[m-j]*tr[i-j];
        tr[i]=val%3;
    }
    for(u32 i=m;i<L;i++) {
        u32 val=0;
        for(u32 j=0;j<m;j++) val+=c[j]*tr[i-m+j];
        tr[i]=val%3;
    }
}

static int check(u32 m) {
    u32 q=1;
    for(u32 i=0;i<m;i++) q*=3;
    u32 L=q-1,n=1;
    while(n<4*L-3) n*=2;
    REQUIRE(n<=(1u<<29) && (P-1)%n==0);
    u32 *a=calloc(n,sizeof(*a));
    unsigned char *tr=calloc(L,1);
    REQUIRE(a && tr);
    traces(tr,L,m);
    const u32 zeta=power(5,(P-1)/3);
    const u32 sym[3]={1,zeta,mul(zeta,zeta)};
    u32 hist[3]={0,0,0};
    for(u32 j=0;j<L;j++) {
        REQUIRE(tr[(3*j)%L]==tr[j]);
        REQUIRE((tr[j]+tr[(j+L/2)%L])%3==0);
        a[j]=sym[tr[j]];
        hist[tr[j]]++;
    }
    REQUIRE(hist[0]+1==q/3 && hist[1]==q/3 && hist[2]==q/3);
    ntt(a,n,0);
    /* Evaluate A(z)^2 A(z^2). Process odd frequencies first, then those
     * divisible by 2 exactly once, etc. Thus a[2*j mod n] is still original. */
    for(u32 low=1;low<n;low*=2)
        for(u32 j=low;j<n;j+=2*low)
            a[j]=mul(mul(a[j],a[j]),a[(2*j)&(n-1)]);
    a[0]=mul(a[0],mul(a[0],a[0]));
    ntt(a,n,1);
    for(u32 j=4*L-3;j<n;j++) REQUIRE(!a[j]);
    for(u32 j=L;j<4*L-3;j++) a[j%L]=add(a[j%L],a[j]);
    /* Each true T is integral by the simultaneous sign involution.
     * Equality of the second moments certifies EVERY centered lift. */
    i128 Q=q,total=0,sq=0;
    i64 lo=P,hi=-(i64)P;
    u32 imin=0,imax=0;
    u64 hash=14695981039346656037ull;
    for(u32 k=0;k<L;k++) {
        i64 v=balanced(a[k]);
        total+=v; sq+=(i128)v*v;
        if(v<lo) { lo=v; imin=k; }
        if(v>hi) { hi=v; imax=k; }
        REQUIRE(a[k]==a[(3*k)%L]);
        hash=(hash^(u64)v)*1099511628211ull;
    }
    REQUIRE(sq==Q*Q*Q-2*Q*Q-Q-1);
    REQUIRE(total==-1);
    REQUIRE(lo>=-4*(i64)q && hi<=4*(i64)q);
    const u32 shifts[]={1,2,3,4,7,18,L/2,L/2+1,L-1};
    for(u32 j=0;j<sizeof(shifts)/sizeof(*shifts);j++) {
        u32 h=shifts[j]%L;
        i128 r=0;
        for(u32 i=0;i<L;i++) r+=(i128)balanced(a[i])*balanced(a[(i+h)%L]);
        REQUIRE(r==Q*Q*((h==0?Q:0)-(h%2==0?2:0))-Q-1);
    }
    /* Independent enumeration of the double sum for every parameter for m<=5. */
    if(m<=5) for(u32 k=0;k<L;k++) {
        i64 h[3]={0,0,0};
        for(u32 i=0;i<L;i++) for(u32 j=0;j<L;j++)
            h[(tr[i]+tr[j]+tr[(k+3*L-2*i-j)%L])%3]++;
        REQUIRE(h[1]==h[2] && h[0]-h[1]==balanced(a[k]));
    }
    printf("%u,%u,%u,%u,%lld,%u,%lld,%u,%016llx\n",m,q,L,relations[m],lo,imin,hi,imax,hash);
    free(tr); free(a);
    return 0;
}

int main(int argc,char **argv) {
    int m=argc==2?atoi(argv[1]):0;
    REQUIRE(m>=1 && m<=17);
    for(u32 k=2;(u64)k*k<=P;k++) REQUIRE(P%k);
    REQUIRE(power(5,(P-1)/2)==P-1 && power(5,(P-1)/3)!=1);
    return check((u32)m);
}
