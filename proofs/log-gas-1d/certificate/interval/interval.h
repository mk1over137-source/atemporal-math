// Interval arithmetic on IEEE double numbers.  Used by partA.cpp and partB.cpp.  No external library.
//
// ROUNDING.  Only + - * / and sqrt are used on numbers that enter a proof.  IEEE 754 requires these five operations to be
// correctly rounded (round to nearest).  exp and log are NOT taken from the C library (libm is not correctly rounded);
// they are computed below from + - * / with proved remainders.
//   Let x=fl(e) be the rounded value of an exact result e.  If x is a normal number then |x-e| <= 2^-53 |x|.
//   dn(x)=fl(x-fl(fl(|x|*EP)+TN)), EP=2.3e-16.  The subtraction itself has error <= 2^-53|dn|.  Because
//   2*2^-53 = 2.2205e-16 < 2.3e-16 (3.5 per cent room for second order terms), dn(x) <= e.  up(x) >= e in the same way.
//   DENORMAL RESULTS / UNDERFLOW: then |x-e| <= 2^-1074, or <= 2.3e-308 if the processor flushes denormal numbers to zero.
//   Both are far below TN=1e-300, which is always added.  So the bounds hold also there.
//   OVERFLOW / NaN: every operation checks that its result is finite and below 1e290.  If not, the flag ERR is set.  A box
//   whose computation set ERR is never accepted.
#pragma once
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cfloat>
#include <limits>
#include <algorithm>
#include <vector>
#include <string>
#include <cstring>
#include <ctime>
#ifdef __FAST_MATH__
#error "do not compile with -ffast-math"
#endif
static_assert(std::numeric_limits<double>::is_iec559 && FLT_EVAL_METHOD==0, "needs IEEE double arithmetic without extended precision");
using std::min; using std::max;

static const double EP=2.3e-16, TN=1e-300, HUGE_=1e290;
static bool ERR=false;                                   // set when a computation is not valid on the current box
static inline double chk(double x){ if(!(std::fabs(x)<HUGE_)) ERR=true; return x; }    // catches inf and NaN
static inline double dn(double x){return x-(std::fabs(x)*EP+TN);}
static inline double up(double x){return x+(std::fabs(x)*EP+TN);}

struct I{double l,h; I():l(0),h(0){} I(double a):l(a),h(a){} I(double a,double b):l(a),h(b){}};
static inline I operator+(I a,I b){return I(dn(chk(a.l+b.l)),up(chk(a.h+b.h)));}
static inline I operator-(I a){return I(-a.h,-a.l);}
static inline I operator-(I a,I b){return I(dn(chk(a.l-b.h)),up(chk(a.h-b.l)));}
static inline I hull4(double p,double q,double r,double s){ chk(p);chk(q);chk(r);chk(s); return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))); }
static inline I operator*(I a,I b){return hull4(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h);}
static inline I operator/(I a,I b){ if(!(b.l>0||b.h<0)){ERR=true;return I(-HUGE_,HUGE_);} return hull4(a.l/b.l,a.l/b.h,a.h/b.l,a.h/b.h);}
static inline double mg(I a){return max(std::fabs(a.l),std::fabs(a.h));}                 // max |x|
static inline I pm(double b){ if(!(b>=0)) ERR=true; chk(b); return I(-b,b); }                                  // [-b,b]
static inline I sq(I z){ double a=mg(z), b=(z.l<=0&&z.h>=0)?0.:min(std::fabs(z.l),std::fabs(z.h)); return I(max(0.,dn(b*b)),up(chk(a*a)));}
static inline I ipow(I a,int n){ I r(1); for(int k=0;k<n;k++) r=r*a; return r; }
static inline I isqrt(I a){ if(!(a.l>=0)){ERR=true;return I(0,HUGE_);} return I(max(0.,dn(std::sqrt(a.l))),up(chk(std::sqrt(a.h))));}

// upper / lower bounds of single operations on numbers >= 0 (for tail bounds)
static inline double addU(double a,double b){return up(chk(a+b));}
static inline double mulU(double a,double b){return up(chk(a*b));}
static inline double divU(double a,double b){ if(!(b>0)) {ERR=true; return HUGE_;} return up(chk(a/b));}
static inline double subL(double a,double b){return dn(chk(a-b));}

// 2 artanh(s), |s|<=.34:  2 sum_{j<=N} s^{2j+1}/(2j+1) + remainder,  |remainder| <= 2 |s|^{2N+3}/(1-s^2)
static inline I artanh2(I s,int N){
  I s2=sq(s),t=s,r=s; for(int j=1;j<=N;j++){t=t*s2; r=r+t/I(2*j+1);}
  if(!(mg(s)<=.34)) ERR=true;
  return (r+pm(divU(mulU(mg(t),s2.h),subL(1,s2.h))))*I(2); }
static inline I ln2(){ static const I L=artanh2(I(1)/I(3),20); return L; }                                   // log 2 = 2 artanh(1/3)
// enclosure of log x, x>0 a double:  x=m 2^k exactly, .707<m<1.415, log x=2 artanh((m-1)/(m+1))+k log 2
static inline I logpt(double x){
  if(!(x>0)||!(x<HUGE_)){ERR=true;return I(-HUGE_,HUGE_);}
  int k; double m=std::frexp(x,&k); if(m<.70710678){m*=2;k--;}                                             // frexp and *2 are exact
  return artanh2((I(m)-I(1))/(I(m)+I(1)),13)+I(k)*ln2(); }
// enclosure of exp x:  r=x-k log 2, |r|<1/2, exp r = sum_{j<=N} r^j/j! + remainder, |remainder| <= 2|r|^{N+1}/(N+1)!
static inline I exppt(double x){
  if(!(x<600)){ERR=true;return I(0,HUGE_);}  if(x<-690) return I(0,1.1e-299);                                 // e^-690 < 1.1e-299
  double k=std::floor(x*1.4426950408889634+.5); I r=I(x)-I(k)*ln2(); if(!(mg(r)<.5)){ERR=true;return I(0,HUGE_);}
  I t(1),s(1); const int N=17; for(int j=1;j<=N;j++){t=t*r/I(j); s=s+t;}
  s=s+pm(mulU(2,divU(mulU(mg(t),mg(r)),N+1)));
  return s*I(std::ldexp(1.,(int)k)); }                                                                  // a power of 2, exact
static inline I iexp(I a){ I p=exppt(a.l), q=(a.h==a.l)?p:exppt(a.h); return I(max(0.,p.l),q.h); }
static inline I ilog(I a){ if(!(a.l>0)){ERR=true;return I(-HUGE_,HUGE_);} I p=logpt(a.l), q=(a.h==a.l)?p:logpt(a.h); return I(p.l,q.h); }
static inline double mid(double a,double b){return .5*(a+b);}
// upper bound of the distance from the computed midpoint c to a and to b
static inline double hw(double a,double b){double c=mid(a,b);return max(up(b-c),up(c-a));}
