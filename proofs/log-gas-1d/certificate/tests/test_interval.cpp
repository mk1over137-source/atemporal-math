// Test (not part of the proof): prints enclosures of exp, log, sqrt, + - * / for random arguments; test_interval.py compares them.
#include "../interval/interval.h"
#include <random>
int main(int, char**v){ std::mt19937_64 r(atoi(v[1])); int n=atoi(v[2]); auto U=[&]{return (r()>>11)*0x1p-53;}; auto E=[&](int a){return std::ldexp(U()+.5,(int)(U()*2*a)-a)*(r()&1?1:-1);};
  for(int i=0;i<n;i++){ double a=E(i%3?30:900),b=E(i%3?30:900); auto P=[&](const char*o,I x){ printf("%s %a %a %a %a %d\n",o,a,b,x.l,x.h,(int)ERR); ERR=false; };
    P("+",I(a)+I(b)); P("-",I(a)-I(b)); P("*",I(a)*I(b)); P("/",I(a)/I(b)); P("s",isqrt(I(std::fabs(a)))); P("l",ilog(I(std::fabs(a))));
    if(i%2) a=1+E(40)*1e-3; P("l",ilog(I(std::fabs(a)))); a=(U()-.5)*(i%2?1300:4); P("e",iexp(I(a))); a=1e-310*U(); b=U(); P("*",I(a)*I(b)); P("/",I(b*1e-200)/I(1e150)); P("l",ilog(I(a))); }
  I z=ln2(); printf("2 0x1p+1 0x1p+1 %a %a 0\n",z.l,z.h); }
