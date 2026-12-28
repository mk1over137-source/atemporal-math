// Second program, part (B):  X := f''/(g(1-g)L^{1-g}) <= bound for 0<=p<=y,  f(p)=L^{1-g}(ehat+M),
//   L=3-(1-4g)y-l p, l=(1-4g)+4g(1-g)y.   Formula (proof text, DETAILS (B)), r=l/L, z=r p, |z|<=1 (by hand):
//   X = -r^2 e_0 + g d_1 r(4+2gz) - g sum_{n>=2} gam_n d_n p^{n-2} br_n,   br_n=n(n-1)-2(1-g)nz-g(1-g)z^2  (>=0 for n>=3),
//   d_n=Fe_n-R_n FM_n, Fe_n=F(n-g,1/2-g;n+1/2;y), FM_n=F(-2g,n-g;n+g+1;y), e_0=Fe_0+FM_0,
//   R_n=|(-g)_n|(3g+1)_n/((g+1)_n(g)_n), gam_n=(1+g)_{n-1}(2-g)_{n-2}/((1/2)_n n!).
// Terms n>=5: dropped by hand (d_n>=0) in the cases 'closed' (g<=1/2,y>=.3) and 'gbig' (g>=1/2, needs R_5<=1/2, certifier R5);
//   bounded by the tail in the case 'small' (g<=1/2,y<=.3).
#include "interval.h"

// F(a,b;c;y), 0<=y<=1: terms m=0..K, and the remainder bounds of partA.cpp (geometric, Gauss) with H1=H2=0.
static I F(I a,I b,I c,I y,int K){ I t(1),s(1); double yh=min(1.0,y.h); y=I(max(0.0,y.l),yh);                  // true y in [0,1]
  for(int m=0;m<K;m++){t=t*(a+I(m))*(b+I(m))/((c+I(m))*I(m+1))*y; s=s+t;}
  double na=a.h,nb=b.h,nc=c.l,T=mg(t),best=1e300,d=dn(K+nc); if(!(dn(a.l+K)>0&&dn(b.l+K)>0&&d>0)){ERR=true;return s;}
  double r=mulU(mulU(max(1.0,divU(up(K+na),d)),max(1.0,divU(up(K+nb),K+1.0))),yh); if(r<1) best=divU(mulU(T,r),subL(1,r));
  double bs=min(na,nb),al=max(na,nb),sp=dn(subL(nc,al)-bs); if(bs<=1&&bs<=nc&&sp>0) best=min(best,divU(mulU(T,up(K+al)),sp));
  return s+pm(best); }                                                                                     // pm sets ERR if best=1e300
// partial sum m=0..K with a,b>=0: all terms >=0, so it is a lower bound of F
static I Fpart(I a,I b,I c,I y,int K){ I t(1),s(1); for(int m=0;m<K;m++){t=t*(a+I(m))*(b+I(m))/((c+I(m))*I(m+1))*y; s=s+t;} return s; }
static I Rn(I g,int n){ I r(1); for(int k=1;k<n;k++) r=r*(I(k)-g)/(I(k)+g); for(int k=1;k<=n;k++) r=r*(I(k)+I(3)*g)/(I(k)+g); return r;}
static I gam(I g,int n){I r(1);for(int k=1;k<n;k++)r=r*(I(k)+g);for(int k=2;k<n;k++)r=r*(I(k)-g);for(int k=0;k<n;k++)r=r/(I(k+.5)*I(k+1));return r;}

enum {SMALL,CLOSED,GBIG};
struct B4{double a,b,c,d;};
// true only if X < bound on the box for all p=s y, s in [0,1]
static bool below(B4 x,int cas,double bound){
  bool hyp = cas==CLOSED ? x.b<=.5&&x.c>=.3 : cas==GBIG ? x.a>=.5 : x.b<=.5&&x.d<=.3;                       // hypotheses of the case
  if(!hyp){fprintf(stderr,"case\n");exit(1);}
  const int K=cas==GBIG?120:80; ERR=false; I g(x.a,x.b),y(x.c,x.d),e0[2],gd1[2],gd[2][3]; int nv=1; double tail=0;
  I M0=F(I(-2)*g,-g,g+I(1),y,K),gRF[5]; for(int n=1;n<5;n++) gRF[n]=g*Rn(g,n)*F(I(-2)*g,I(n)-g,I(n+1)+g,y,K);                 // g R_n FM_n
  if(cas==CLOSED){
    // u=(1+sqrt y)^{2g}, v=(1-sqrt y)^{2g}: Fe_0=(u+v)/2, gFe_1=(u-v)/(4sqrt y), gFe_2=3/(4(1-g^2))[(1+y)(u-v)/(4y sqrt y)-g(u+v)/(2y)].
    // X is affine in v: it is bounded at both ends of [vl,vh].  v decreases in y and in g, so vh=v(a,c), vl=v(b,d).
    nv=2; I s=isqrt(y),u=iexp(I(2)*g*ilog(I(1)+s)); I oh=I(1)-isqrt(I(x.c)),ol=I(1)-isqrt(I(x.d));
    double vh=x.a<=0?1:iexp(I(2)*I(x.a)*ilog(oh)).h, vl=ol.l<=0?0:iexp(I(2)*I(x.b)*ilog(ol)).l;
    // for d_3,d_4 a lower bound is enough: partial sums of Fe_3,Fe_4 (g<=1/2), or, for y>=.8, Fe_4>=Fe_3>=Fe_2 (termwise)
    I b=I(.5)-g; b.l=max(0.,b.l); I s3=Fpart(I(3)-g,b,I(3.5),y,14),s4=Fpart(I(4)-g,b,I(4.5),y,14);
    for(int q=0;q<2;q++){ I v(q?vh:vl); e0[q]=(u+v)*I(.5)+M0; gd1[q]=(u-v)/(I(4)*s)-gRF[1];
      I f2=((I(1)+y)*(u-v)/(I(4)*y*s)-g*(u+v)/(I(2)*y))*I(3)/(I(4)*(I(1)-sq(g))); gd[q][0]=f2-gRF[2];
      gd[q][1]=(x.c>=.8?f2:g*s3)-gRF[3]; gd[q][2]=(x.c>=.8?f2:g*s4)-gRF[4]; } }
  else { I Fe[5]; for(int n=0;n<5;n++)Fe[n]=F(I(n)-g,I(.5)-g,I(n+.5),y,K); e0[0]=Fe[0]+M0; gd1[0]=g*Fe[1]-gRF[1]; for(int n=2;n<5;n++)gd[0][n-2]=g*Fe[n]-gRF[n];
    // case small: d_n>=-2g/n, br_n<=n(n+1), gam_{n+1}<=gam_n, (n+2)/(n+1)<=7/6:  terms n>=5 <= 2g^2 gam_5 6y^3/(1-7y/6)
    if(cas==SMALL){ I gh(x.b),yh(x.d); tail=(I(12)*gh*gh*I(gam(g,5).h)*yh*yh*yh/(I(1)-I(7)*yh/I(6))).h; } }
  if(ERR) return false;
  I G[3]={gam(g,2),gam(g,3),gam(g,4)}; I c1=I(1)-I(4)*g, l=c1+I(4)*g*(I(1)-g)*y;
  const int ns=8; std::vector<std::pair<double,double>> st; for(int i=0;i<ns;i++)st.push_back({i/8.,(i+1)/8.});
  while(!st.empty()){ auto s=st.back();st.pop_back(); I p=I(s.first,s.second)*y; p.l=max(0.,p.l); I L=I(3)-c1*y-l*p,r=l/L,z=r*p;
    z=I(max(-1.,min(1.,z.l)),min(1.,max(-1.,z.h))); bool ok=true;                                                  // |z|<=1
    for(int q=0;q<nv&&ok;q++){ I X=-(sq(r)*e0[q])+gd1[q]*r*(I(4)+I(2)*g*z); I pw(1);
      for(int n=2;n<5;n++){ I br=I(n*(n-1))-I(2*n)*(I(1)-g)*z-g*(I(1)-g)*sq(z); if(n>2){br.l=max(br.l,0.0);br.h=max(br.h,0.0);}      // br_n>=0
        X=X-G[n-2]*gd[q][n-2]*pw*br; pw=pw*p; }
      if(!(up(X.h+tail)<bound)) ok=false; }
    if(ERR) return false;
    if(!ok){ if(s.second-s.first<1.01/32) return false; double m=mid(s.first,s.second); st.push_back({s.first,m});st.push_back({m,s.second}); } }
  return !ERR;}

// R_5<=1/2 on the g-interval, g>=1/2  (R_n decreases in n)
static bool R5(B4 x){ if(!(x.a>=.5)){fprintf(stderr,"R5\n");exit(1);} ERR=false; bool ok=Rn(I(x.a,x.b),5).h<.5; return ok&&!ERR; }
// constants of the last step (.1<=g<=.55, y<=.3): 2.55<=L<=3.72, (1-y)^g>=.82, FM_0>0, (3/8)(1/10)(3.72/2.55)/.82<7/100
static bool fin(B4 x){ ERR=false; I g(x.a,x.b),y(x.c,x.d),p=I(0,1)*y,c1=I(1)-I(4)*g,L=I(3)-c1*y-(c1+I(4)*g*(I(1)-g)*y)*p;
  I c=I(3)/I(80)*(I(372)/I(255))/(I(82)/I(100)); bool ok=L.l>2.5500001&&L.h<3.7199999&&iexp(g*ilog(I(1)-y)).l>.8200001&&c.h<.0699999&&F(I(-2)*g,-g,g+I(1),y,30).l>0; return ok&&!ERR; }

// partB REGION KIND g0 g1 y0 y1 ng ny i n
int main(int c,char**v){
  if(c!=11){fprintf(stderr,"usage\n");return 2;}
  std::string name=v[1],r=v[2]; double g0=atof(v[3]),g1=atof(v[4]),y0=atof(v[5]),y1=atof(v[6]); int ng=atoi(v[7]),ny=atoi(v[8]),si=atoi(v[9]),sn=atoi(v[10]);
  if(ng<1||ny<1||si<0||si>=sn) return 2;
  const double T=.0999999;                                                  // the bound 1/10, on the safe side
  auto cert=[&](B4 x)->bool{
    if(r=="B0small")  return below(x,SMALL,0);
    if(r=="B1small")  return below(x,SMALL,T);
    if(r=="B0gbig")   return below(x,GBIG,0);
    if(r=="B1gbig")   return below(x,GBIG,T);
    if(r=="B0closed") return below(x,CLOSED,0);
    if(r=="R5")       return R5(x);
    if(r=="final")    return fin(x);
    fprintf(stderr,"unknown kind\n"); exit(2); };
  std::vector<double> gs,ys; for(int i=0;i<=ng;i++)gs.push_back(i==ng?g1:i?g0+(g1-g0)*i/ng:g0); for(int j=0;j<=ny;j++)ys.push_back(j==ny?y1:j?y0+(y1-y0)*j/ny:y0);
  clock_t t0=clock(); long nodes=0,bad=0; int nb=0,id=0;
  for(int j=0;j<ny;j++)for(int i=0;i<ng;i++){ if(id++%sn!=si) continue; B4 b0{gs[i],gs[i+1],ys[j],ys[j+1]};
    std::vector<B4> st{b0}; long acc=0,spl=0,und=0;
    while(!st.empty()){ B4 x=st.back();st.pop_back(); if(!und&&cert(x)){acc++;continue;}
      double dg=x.b-x.a,dy=r=="R5"?0:x.d-x.c; if(und||(dg<1e-4&&dy<1e-4)){ if(!und++) printf("UNDECIDED %g %g %g %g\n",x.a,x.b,x.c,x.d); continue; }
      spl++; if(dg>=dy){double m=mid(x.a,x.b);st.push_back({x.a,m,x.c,x.d});st.push_back({m,x.b,x.c,x.d});}
      else{double m=mid(x.c,x.d);st.push_back({x.a,x.b,x.c,m});st.push_back({x.a,x.b,m,x.d});} }
    nb++; nodes+=acc+spl+und; bad+=und;
    printf("BOX interval %s %s %a %a %a %a none accepted=%ld splits=%ld undecided=%ld %s\n",name.c_str(),r.c_str(),b0.a,b0.b,b0.c,b0.d,acc,spl,und,und?"FAILED":"OK"); }
  bool ok=nb>0&&!bad; printf("END interval %s %d %d boxes=%d nodes=%ld undecided=%ld seconds=%.1f %s\n",name.c_str(),si,sn,nb,nodes,bad,(double)(clock()-t0)/CLOCKS_PER_SEC,ok?"OK":"FAILED"); return ok?0:1;}
