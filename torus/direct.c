/* Independent full direct sum for the near-extremum over F_{3^12}.
 * Uses neither the NTT nor the Newton trace recurrence nor the moment check.
 * A portable C99 build needs no libraries except libc. */
#ifdef LEAN_MINGW
extern int __mingw_printf(const char *, ...);
#define printf __mingw_printf
#else
#include <stdio.h>
#endif
typedef unsigned long long u64;
enum { m=12, q=531441, L=q-1, k=163520 };
static unsigned char seen[q],trace[L],backward[2*L];
/* T^12 = 1+2T+T^2+T^3+T^4 */
static const int c[m]={1,2,1,1,1};
#define CHECK(e) do { if(!(e)) { printf("failure at %d\n",__LINE__);return 1; } } while(0)
static void step(int *a) {
    int top=a[m-1];
    for(int i=m-1;i>0;i--) a[i]=(a[i-1]+top*c[i])%3;
    a[0]=top;
}
int main(void) {
    int a[m]={1},parameter[m]={0};
    CHECK(k*13==4*L);
    for(int j=0;j<L;j++) {
        int id=0,b[m],sum=0;
        for(int r=m-1;r>=0;r--) {
            id=3*id+a[r]; b[r]=a[r];
            if(j==k) parameter[r]=a[r];
        }
        CHECK(id!=0 && !seen[id]);
        seen[id]=1;
        /* Column r of the multiplication matrix is T^j times T^r. */
        for(int r=0;r<m;r++) { sum+=b[r]; step(b); }
        trace[j]=sum%3;
        step(a);
    }
    for(int r=0;r<m;r++) CHECK(a[r]==(r==0));
    for(int j=0;j<2*L;j++) backward[j]=trace[(2*L-j)%L];
    u64 hist[3]={0};
    for(int i=0;i<L;i++) {
        const unsigned char *b=backward+((2*i+L-k)%L);
        u64 h0=0,h1=0;
        for(int j=0;j<L;j++) {
            unsigned v=trace[i]+trace[j]+b[j];
            h0+=(v==0 || v==3 || v==6);
            h1+=(v==1 || v==4);
        }
        hist[0]+=h0;hist[1]+=h1;hist[2]+=L-h0-h1;
    }
    CHECK(hist[0]+hist[1]+hist[2]==(u64)L*L && hist[1]==hist[2]);
    printf("parameter low to high:");
    for(int i=0;i<m;i++) printf(" %d",parameter[i]);
    printf("\nq=%d, pairs=%llu, trace counts=(%llu,%llu,%llu), sum=%lld\n",
           q,(u64)L*L,hist[0],hist[1],hist[2],(long long)hist[0]-(long long)hist[1]);
    CHECK(hist[0]==hist[1]+2122849);
    return 0;
}
