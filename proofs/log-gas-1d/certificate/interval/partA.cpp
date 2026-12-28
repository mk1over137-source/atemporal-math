// Second program, part (A):  G(g,y)>0 on (0,1)x(0,1), and G>=(8/100)g(1-g)y^2 for .1<=g<=.55, y<=.3.
// Written independently of the Arb program: double intervals, other tail bounds, another formula for ehat, other regions.
//
//   G = 2 log((v+3J)/4) - 3 log((ehat+M)/2) - g log((1+gy)^2/((1-p)(1+2gy))),  p=y/(2(1+gy)), v=(1-y)^{2g}, J=F(-2g,-2g;1;y),
//   M = sum_n (-g)_n^2(3g+1)_n/((1/2)_n(g+1)_n n!) p^n F(-2g,n-g;n+g+1;y)
//   ehat = (rho1^{2g}+rho2^{2g})/2, rho=sqrt(1-p)-+sqrt(y-p)   (closed form, y away from 0)
//        = (1-p)^g F(-g,1/2-g;1/2;w),  w=(y-p)/(1-p)=y(1+2gy)/(2+(2g-1)y)      (regular at y=0)
//
// JETS.  J holds intervals for the Taylor coefficients c_ij of dg^i dy^j, i<=NI, j<=NJ, valid at every point of the box.
// TAILS (Cauchy).  The series are also bounded on the complex polydisc |g'-g|<=H1, |y'-y|<=H2 around each point (g,y) of the
//   box.  A remainder f that is analytic there with |f|<=B has |c_ij| <= B/(H1^i H2^j).  See addtail.
#include "interval.h"
static int NI,NJ; static double H1,H2;                       // set by setd; H1=0 if NI=0, H2=0 if NJ=0
struct J{I c[4][4];};
#define FOR for(int i=0;i<=NI;i++)for(int j=0;j<=NJ;j++)
static J cst(I a){J r;r.c[0][0]=a;return r;}
static J operator+(const J&a,const J&b){J r;FOR r.c[i][j]=a.c[i][j]+b.c[i][j];return r;}
static J operator-(const J&a,const J&b){J r;FOR r.c[i][j]=a.c[i][j]-b.c[i][j];return r;}
static J operator*(const J&a,I b){J r;FOR r.c[i][j]=a.c[i][j]*b;return r;}
static J operator*(const J&a,const J&b){J r;FOR{I s(0);for(int k=0;k<=i;k++)for(int l=0;l<=j;l++)s=s+a.c[k][l]*b.c[i-k][j-l];r.c[i][j]=s;}return r;}
// sum_k co[k] N^k, N=a without constant term; N^k=0 for k>NI+NJ, so the sum is finite and exact.  NI+NJ<=5.
static J comp(const J&a,I*co){ int d=NI+NJ; J N=a;N.c[0][0]=I(0); J r=cst(co[d]); for(int k=d-1;k>=0;k--){r=r*N;r.c[0][0]=r.c[0][0]+co[k];} return r;}
static J inv(const J&a){I co[8];co[0]=I(1)/a.c[0][0];for(int k=1;k<8;k++)co[k]=-(co[k-1]*co[0]);return comp(a,co);}
static J jlog(const J&a){I co[8];co[0]=ilog(a.c[0][0]);I q=I(1)/a.c[0][0],p(1);for(int k=1;k<8;k++){p=p*q;co[k]=p/I(k%2?k:-k);}return comp(a,co);}
static J jexp(const J&a){I co[8];co[0]=iexp(a.c[0][0]);for(int k=1;k<8;k++)co[k]=co[k-1]/I(k);return comp(a,co);}
static J jsqrt(const J&a){I co[8];co[0]=isqrt(a.c[0][0]);I q=I(1)/a.c[0][0];for(int k=1;k<8;k++)co[k]=co[k-1]*q*I(1.5-k)/I(k);return comp(a,co);}
// t*(c+s dg) and t/(c+s dg) in place, s exact
static void mulL(J&t,I c,double s){for(int j=0;j<=NJ;j++)for(int i=NI;i>=0;i--){t.c[i][j]=t.c[i][j]*c+(i?t.c[i-1][j]*I(s):I(0));}}
static void divL(J&t,I c,double s){for(int j=0;j<=NJ;j++)for(int i=0;i<=NI;i++){t.c[i][j]=(t.c[i][j]-(i?t.c[i-1][j]*I(s):I(0)))/c;}}
// add a remainder that is bounded by B on the polydisc: Cauchy's estimate
static void addtail(J&t,double B){ if(!(B>=0)||!(B<1e200)){ERR=true;return;} FOR{ I w=ipow(I(H1),i)*ipow(I(H2),j); t.c[i][j]=t.c[i][j]+pm(divU(B,w.l)); }}

struct Aff{double a0,a1;};                                    // the parameter a0+a1 g, a0 and a1 exact
// F(A,B;C;x), x a jet with |x'|<=X on the polydisc, g in the interval g.
// T is an upper bound of |t_m| on the polydisc (t_m the m-th term):  |a'+m|<=|a+m|+ha, |c'+m|>=c+m-hc>0.
// Remainder after term K.  With na=a+ha, nb=b+hb, nc=c-hc (upper, upper, lower ends) the ratio of the terms m>=K is at most
//    (m+na)(m+nb)/((m+nc)(m+1)) X.
//  (geometric) r=max(1,(K+na)/(K+nc))max(1,(K+nb)/(K+1))X<1:  sum_{m>K}|t_m| <= T r/(1-r).
//  (Gauss)     X<=1, bs=min(na,nb)<=1, bs<=nc, al=max(na,nb):  ratio <= (m+al)/(m+al+1+sp), sp=nc-al-bs, since
//              (m+nc)(m+1)-(m+bs)(m+1+nc-bs)=(nc-bs)(1-bs)>=0;  if sp>0:  sum_{m>K}|t_m| <= T (K+al)/sp.
static J F21(Aff A,Aff B,Aff C,I g,const J&x,double X,double tol){
  J t=cst(I(1)),s=cst(I(1)); I a=I(A.a0)+I(A.a1)*g,b=I(B.a0)+I(B.a1)*g,c=I(C.a0)+I(C.a1)*g;
  double ha=mulU(std::fabs(A.a1),H1),hb=mulU(std::fabs(B.a1),H1),hc=mulU(std::fabs(C.a1),H1),T=1;
  double na=up(a.h+ha),nb=up(b.h+hb),nc=subL(c.l,hc);
  for(int m=0;m<200000;m++){
    I am=a+I(m),bm=b+I(m),cm=c+I(m); double cl=subL(cm.l,hc); if(!(cl>0)){ERR=true;return s;}
    mulL(t,am,A.a1);mulL(t,bm,B.a1);divL(t,cm*I(m+1),C.a1*(m+1)); t=t*x; s=s+t;
    T=mulU(mulU(T,divU(mulU(addU(mg(am),ha),addU(mg(bm),hb)),dn(cl*(m+1)))),X);                       // now T>=|t_{m+1}|
    if(ERR) return s;
    int K=m+1; if(K<3||K%8||!(subL(dn(a.l+K),ha)>0)||!(subL(dn(b.l+K),hb)>0)||!(dn(K+nc)>0)) continue;
    double best=1e300, d=dn(K+nc);
    double r=mulU(mulU(max(1.0,divU(up(K+na),d)),max(1.0,divU(up(K+nb),K+1.0))),X); if(r<1) best=divU(mulU(T,r),subL(1,r));
    double bs=min(na,nb),al=max(na,nb),sp=dn(subL(nc,al)-bs); if(X<=1&&bs<=1&&bs<=nc&&sp>0) best=min(best,divU(mulU(T,up(K+al)),sp));
    if(best<=tol||K>=60000){addtail(s,best);return s;}                       // addtail sets ERR if best is still 1e300
  } ERR=true;return s;}

static J gj(I g){J r=cst(g);if(NI)r.c[1][0]=I(1);return r;}
static J yj(I y){J r=cst(y);if(NJ)r.c[0][1]=I(1);return r;}
static double TOL=1e-10;                                      // aimed size of tails; heuristic
// M.  X>=|y'|, P>=|p'| on the polydisc.  T is a bound of the outer term |t_n| there.  Remainder from term n on (n>=4, H1<=1/4):
//  |F(-2g',n-g';n+g'+1;y')| <= Fb(n)=1+2(g+H1)[1+(1+2H1)/2 (1+(n+2+H1)/s1)], s1=1+4g-4H1>0:  the term m=1 is <= 2|g'|, the next
//  ratio is <= |1-2g'|/2 <= (1+2H1)/2 because |1-2g|<=1, and from m=2 on the Gauss comparison holds with bs=-2g+2H1, al=n-g+H1,
//  nc=n+1+g-H1, sum <= 1+(2+al)/s1.   Fb(n+1)/Fb(n)<=1+1/n.
//  Outer ratio <= P (n+1+3g+3H1)/(n+1+g-H1), decreasing in n, because (n+H1)^2<=(n+1/2)(n+1).
static J Mf(I g,const J&Y,const J&p,double X,double P){
  J s=cst(I(0)),t=cst(I(1)); double T=1, gl=max(0.0,g.l),gh=g.h;
  if(H1>0.25||X>1){ERR=true;return s;}  I h(H1); double s1=(I(1)+I(4)*I(gl)-I(4)*h).l; if(!(s1>0)){ERR=true;return s;}
  for(int n=0;n<400;n++){ if(ERR) return s;
    if(n>=4){ double Fb=(I(1)+I(2)*(I(gh)+h)*(I(1)+(I(.5)+h)*(I(1)+(I(n+2)+h)/I(s1)))).h;
      double r=(I(P)*(I(n+1)+I(3)*I(gh)+I(3)*h)/(I(n+1)+I(gl)-h)*(I(1)+I(1)/I(n))).h;
      if(r<1){double B=divU(mulU(T,Fb),subL(1,r)); if(B<TOL){addtail(s,B);return s;}}}
    s=s+t*F21({0,-2},{(double)n,-1},{n+1.0,1},g,Y,X,max(TOL/50/max(T,1e-30),1e-13));
    I ng=I(n)-g; mulL(t,ng,-1);mulL(t,ng,-1);mulL(t,I(n+1)+I(3)*g,3);divL(t,I(n+1)+g,1);t=t*(I(1)/I((n+.5)*(n+1)));t=t*p;
    I ang=I(mg(ng))+h; T=(I(T)*ang*ang*(I(n+1)+I(3)*I(gh)+I(3)*h)/((I(n+1)+I(gl)-h)*I((n+.5)*(n+1)))*I(P)).h;
  } ERR=true;return s;}

struct Out{J M,Jh,e,l2,Z;};
static void pieces(I g,I y,bool closed,Out&o){
  J G=gj(g),Y=yj(y); double X=up(y.h+H2); if(H2==0) X=min(y.h,1.0); if(X>1||y.l<0){ERR=true;return;}       // y<=1 always
  J one=cst(I(1)),x1=one+G*Y,p=Y*inv(x1*I(2)); double gl=max(0.0,g.l);
  // |1+g'y'| >= 1+gy-H1|y'|-g H2
  I den=I(1)+I(gl)*I(y.l)-I(H1)*I(X)-I(g.h)*I(H2); if(!(den.l>0)){ERR=true;return;} double P=(I(X)/(I(2)*den)).h;
  o.M=Mf(g,Y,p,X,P); o.Jh=F21({0,-2},{0,-2},{1,0},g,Y,X,TOL/4);
  J q=one-p; o.Z=jlog(x1)*I(2)-jlog(q)-jlog(one+G*Y*I(2));
  if(closed){ o.l2=jlog(jsqrt(q)+jsqrt(Y-p)); }
  else { J den2=cst(I(2))+(G*I(2)-one)*Y; J w=Y*(one+G*Y*I(2))*inv(den2);
    double f=max(mg(I(2)*I(g.l)-I(1)),mg(I(2)*I(g.h)-I(1)));                              // |2g'-1|<=f+2H1 on the polydisc
    I dw=I(2)-(I(f)+I(2)*I(H1))*I(X); if(!(dw.l>0)){ERR=true;return;}
    double W=(I(X)*(I(1)+I(2)*(I(g.h)+I(H1))*I(X))/dw).h;                                  // >= |w'|
    o.e=jexp(G*jlog(q))*F21({0,-1},{0.5,-1},{0.5,0},g,w,W,TOL/4); }
}
static J comb(const J&G,const J&v,const J&e,const Out&o){ return jlog((v+o.Jh*I(3))*I(.25))*I(2)-jlog((e+o.M)*I(.5))*I(3)-G*o.Z;}
static J Gf(I g,I y,bool closed){ Out o;J G=gj(g),Y=yj(y),z; pieces(g,y,closed,o); if(ERR) return z;
  J ly=jlog(cst(I(1))-Y),v=jexp(G*ly*I(2)); J e=closed?(jexp(G*o.l2*I(2))+jexp(G*(ly-o.l2)*I(2)))*I(.5):o.e; return comb(G,v,e,o);}
static void setd(int ni,int nj,double h1,double h2){NI=ni;NJ=nj;H1=ni?h1:0;H2=nj?h2:0;}
struct B4{double a,b,c,d;};                                   // the box [a,b]x[c,d]

// Mean value form for the coefficient (ki,kj) of G, times sign sg:  value at the midpoint - |d/dg| - |d/dy| > need.
// Returns 1 if proved, else 2 (split g) or 3 (split y).   SL>0: need = SL g(1-g) (certifier 'slack'), else need=0.
//   (0,0): G>0.   (1,0): sg dG/dg>0.   (0,2): G_yy/2>need.   (1,2): sg d/dg G_yy>0.
static int mv(B4 x,int ki,int kj,double sg,double h2fix,double SL=0){
  int wide=(x.b-x.a)>(x.d-x.c)?2:3; double gc=mid(x.a,x.b),yc=mid(x.c,x.d); bool cl=x.c>=.12&&h2fix==0;
  double h2=h2fix?h2fix:cl?(1-x.d)/2:.25;                          // any h2>0 is valid if y+h2<=1 (checked in pieces)
  ERR=false; setd(ki,kj,.05,h2); J c=Gf(I(gc),I(yc),cl); if(ERR) return wide; double lo=sg>0?c.c[ki][kj].l:-c.c[ki][kj].h;
  setd(ki+1,kj+1,.05,h2); J D=Gf(I(x.a,x.b),I(x.c,x.d),cl); if(ERR) return wide;
  double dg=mulU(mulU(ki+1,mg(D.c[ki+1][kj])),hw(x.a,x.b)), dy=mulU(mulU(kj+1,mg(D.c[ki][kj+1])),hw(x.c,x.d));
  double need=SL>0?(I(SL)*I(x.b)*(I(1)-I(x.a))).h:0;
  bool ok=subL(subL(lo,dg),dy)>need; if(ERR) return wide;
  return ok?1:dg>dy?2:3;}

// y near 1, jets in g only, y in the interval [x.c,x.d], d<=1 (Gauss tails converge up to y=1).  ki=0: G>0;  ki=1: sg dG/dg>0.
// kind 0: v=(1-y)^{2g} is replaced by (1-yref)^{2g}, yref<=y.  Allowed because G is non-increasing in v (v>=0) when
//         2 rho^{4g}+4M rho^{2g} <= 9J  (checked on the box), rho=sqrt(1-p)+sqrt(y-p).
//         For ki=1 one integrates from g=0 (where v=1, G=0) at fixed y; yref is ONE number for the whole region.
// kind 1: true v.  The g-jet of v has coefficients x^{2g}(2 log x)^k/k!, x=1-y<=x1=1-c; |.| is increasing in x while
//         |log x|>k/(2g), which holds for k<=2, g>=1/2, |log x1|>2.  So they lie between 0 and (+-)x1^{2g}(2|log x1|)^k/k!.
static int top(B4 x,int ki,double sg,int kind,double yref){
  int wide=(x.b-x.a)>(x.d-x.c)?2:3; double gc=mid(x.a,x.b),r0=0,r1=0; I yy(x.c,x.d);
  if(kind==0&&!(yref<=x.c)){fprintf(stderr,"yref\n");exit(1);}
  for(int q=0;q<2;q++){ ERR=false; setd(ki+q,0,.04,0); I g=q?I(x.a,x.b):I(gc); Out o;J v,G=gj(g); pieces(g,yy,true,o); if(ERR) return wide;
    if(kind==0){ if(q){ J r=jexp(G*o.l2*I(2)); I m=(o.Jh*I(9)-r*r*I(2)-o.M*r*I(4)).c[0][0]; if(ERR||!(m.l>0)) return wide; }
      v=jexp(G*(ilog(I(1)-I(yref))*I(2))); }
    else { I lx=ilog(I(1)-I(x.c)); if(ERR||!(lx.h<-2)||!(g.l>=.5)||NI>2){fprintf(stderr,"vjet\n");exit(1);}
      I m=I(iexp(I(2)*I(g.l)*lx).h),L2=I(2)*I(mg(lx)); for(int k=0;k<=NI;k++){ if(k) m=m*L2/I(k); v.c[k][0]=k%2?I(-m.h,0):I(0,m.h);} }
    J e=(v*jexp(G*o.l2*I(-2))+jexp(G*o.l2*I(2)))*I(.5); J R=comb(G,v,e,o); if(ERR) return 3;
    if(q==0) r0=sg>0?R.c[ki][0].l:-R.c[ki][0].h; else r1=mulU(mulU(ki+1,mg(R.c[ki+1][0])),hw(x.a,x.b)); }
  bool ok=subL(r0,r1)>0; if(ERR) return wide; if(ok) return 1;
  return r1>1e-3*(x.b-x.a)&&x.b-x.a>.0008&&r1>.5*max(0.0,r0)?2:3;}                                    // heuristic

// kind of certifier -> what is proved on the box (names as in the logs, same meaning as in the Arb program)
static int certify(const std::string&r,B4 x,double yref){
  if(r=="val")   return mv(x,0,0,1,0);          // G>0
  if(r=="dg+")   return mv(x,1,0,1,0);          // dG/dg>0
  if(r=="dg-")   return mv(x,1,0,-1,0);         // dG/dg<0
  if(r=="yy")    return mv(x,0,2,1,.25);        // G_yy>0
  if(r=="dgyy+") return mv(x,1,2,1,.25);        // d/dg G_yy>0
  if(r=="dgyy-") return mv(x,1,2,-1,.25);       // d/dg G_yy<0
  if(r=="slack") return mv(x,0,2,1,.2,.0800001);// G_yy/2>(8/100)g(1-g)   (.0800001 as a double is >8/100)
  if(r=="topv")  return top(x,0,1,0,x.c);       // G>0, v replaced by its upper bound on the box
  if(r=="topv+") return top(x,1,1,0,yref);      // dG/dg>0 with v frozen at yref
  if(r=="topt")  return top(x,0,1,1,0);         // G>0, true v
  if(r=="topt-") return top(x,1,-1,1,0);        // dG/dg<0, true v
  fprintf(stderr,"unknown kind\n"); exit(2);}

// partA REGION KIND g0 g1 y0 y1 ng ny i n     starting grid ng x ny, boxes number i,i+n,i+2n,...
// partA box g0 g1 y0 y1 ni nj tol h2          (for tests) prints the enclosures of the coefficients of G on the box
int main(int c,char**v){
  if(c==10&&!strcmp(v[1],"box")){ double q[9]; for(int k=2;k<10;k++)q[k-2]=atof(v[k]); TOL=q[6]; setd((int)q[4],(int)q[5],.05,q[7]>0?q[7]:(1-q[3])/2);
    J a=Gf(I(q[0],q[1]),I(q[2],q[3]),q[7]<=0); FOR printf("%d %d %a %a\n",i,j,a.c[i][j].l,a.c[i][j].h); printf("ERR %d\n",ERR); return 0; }
  if(c!=11){fprintf(stderr,"usage\n");return 2;}
  std::string name=v[1],r=v[2]; double g0=atof(v[3]),g1=atof(v[4]),y0=atof(v[5]),y1=atof(v[6]); int ng=atoi(v[7]),ny=atoi(v[8]),si=atoi(v[9]),sn=atoi(v[10]);
  if(ng<1||ny<1||si<0||si>=sn) return 2;
  std::vector<double> gs,ys; for(int i=0;i<=ng;i++)gs.push_back(i==ng?g1:i?g0+(g1-g0)*i/ng:g0); for(int j=0;j<=ny;j++)ys.push_back(j==ny?y1:j?y0+(y1-y0)*j/ny:y0);
  clock_t t0=clock(); long nodes=0,bad=0; int nb=0,id=0;
  for(int j=0;j<ny;j++)for(int i=0;i<ng;i++){ if(id++%sn!=si) continue; B4 b0{gs[i],gs[i+1],ys[j],ys[j+1]};
    std::vector<B4> st{b0}; long acc=0,spl=0,und=0;
    while(!st.empty()){ B4 x=st.back();st.pop_back(); int k=und?0:certify(r,x,y0); if(k==1){acc++;continue;}
      double dg=x.b-x.a,dy=x.d-x.c; if(und||(dg<1e-6&&dy<1e-7)){ if(!und++) printf("UNDECIDED %g %g %g %g\n",x.a,x.b,x.c,x.d); continue; }
      spl++; if((k==2||dy<1e-7)&&dg>=1e-6){double m=mid(x.a,x.b);st.push_back({x.a,m,x.c,x.d});st.push_back({m,x.b,x.c,x.d});}
      else{double m=mid(x.c,x.d);st.push_back({x.a,x.b,x.c,m});st.push_back({x.a,x.b,m,x.d});} }
    nb++; nodes+=acc+spl+und; bad+=und; char ref[40]="none"; if(r=="topv+") snprintf(ref,40,"%a",y0);
    printf("BOX interval %s %s %a %a %a %a %s accepted=%ld splits=%ld undecided=%ld %s\n",name.c_str(),r.c_str(),b0.a,b0.b,b0.c,b0.d,ref,acc,spl,und,und?"FAILED":"OK"); fflush(stdout); }
  bool ok=nb>0&&!bad; printf("END interval %s %d %d boxes=%d nodes=%ld undecided=%ld seconds=%.1f %s\n",name.c_str(),si,sn,nb,nodes,bad,(double)(clock()-t0)/CLOCKS_PER_SEC,ok?"OK":"FAILED"); return ok?0:1;}
