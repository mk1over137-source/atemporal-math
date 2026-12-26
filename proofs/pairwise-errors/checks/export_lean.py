"""Write a certificate in JSON as a Lean file.

Usage: export_lean.py certificate.json N root name out.lean, with root = 3 for N = 3 and root = 2 for N = 4.
Needs numpy. The program prints whether the data pass the tests that Lean repeats.
"""
import json,sys,numpy as np
from fractions import Fraction as F
from math import lcm, isqrt
from itertools import combinations
c=json.load(open(sys.argv[1])); n=int(sys.argv[2]); root=int(sys.argv[3]); name=sys.argv[4]; out=sys.argv[5]
sq=isqrt(root*10**80); fl=lambda a,b: a+b*F(sq,10**40)
D=1; bl=[]
for b in c['blocks']:
    qs=[]; sc=[]
    for q in b['q']:
        d=1
        for w,x,y in q: d=lcm(d,F(x).denominator,F(y).denominator)
        qs.append([(tuple(w),int(F(x)*d),int(F(y)*d)) for w,x,y in q]); sc.append(d)
    R=[[(F(x)/(sc[i]*sc[j]),F(y)/(sc[i]*sc[j])) for j,(x,y) in enumerate(row)] for i,row in enumerate(b['R_lower'])]
    for row in R:
        for x,y in row: D=lcm(D,x.denominator,y.denominator)
    bl.append((qs,R))
def mulw(u,v):
    o=list(reversed(u))
    for x in v:
        if o and o[-1]==x: o.pop()
        else: o.append(x)
    return tuple(o)
if D<2**80: D*=2**80
P={}; blocks=[]
for qs,R in bl:
    k=len(qs); Ri=[[(int(x*D),int(y*D)) for x,y in row] for row in R]
    e=lambda i,j: Ri[max(i,j)][min(i,j)]
    Rf=np.array([[float(fl(*R[max(i,j)][min(i,j)])) for j in range(k)] for i in range(k)]); lam=np.linalg.eigvalsh(Rf)
    # scale rows?  plain Cholesky of R - delta
    de=lam[0]/2; Lf=np.linalg.cholesky(Rf-de*np.eye(k)); m=int(np.ceil(np.log2(8*k*k*max(1,abs(Lf).max())/lam[0])))+2
    L=[[int(round(Lf[i,j]*2**m)) for j in range(i+1)] for i in range(k)]; t=D//4**m
    E=lambda i,j: fl(e(i,j)[0]-t*sum(a*b for a,b in zip(L[i],L[j])), e(i,j)[1])
    eps=int(max([abs(E(i,j)) for i in range(k) for j in range(i)]+[0]))+1
    print('block',k,'min eig',lam[0],'bits',m,'ok',all(E(i,i)>=k*eps+1 for i in range(k)), float(min(E(i,i) for i in range(k))/(k*eps)))
    blocks.append((k,qs,Ri,L,t,eps))
    for i in range(k):
        for j in range(k):
            x,y=e(i,j)
            for u,a,b_ in qs[i]:
                for v,a2,b2 in qs[j]:
                    w=mulw(u,v); A=a*a2+root*b_*b2; B=a*b2+b_*a2; p=P.get(w,(0,0)); P[w]=(p[0]+x*A+root*y*B,p[1]+x*B+y*A)
U=dict(P); p=U.get((0,),(0,0)); U[(0,)]=(p[0]-D,p[1]); p=U.get((1,),(0,0)); U[(1,)]=(p[0]+D,p[1])
U={w:c for w,c in U.items() if c!=(0,0)}
rel=lambda s:{tuple(s[x] for x in w):c for w,c in U.items()}
sw=[1,0]+list(range(2,n)); print('swap ok',rel(sw)==U,'words',len(U),'D digits',len(str(D)))
T={}
for i,j in combinations(range(n),2):
    s=[i,j]+[x for x in range(n) if x not in (i,j)]
    for w,(a,b) in rel(s).items(): p=T.get(w,(0,0)); T[w]=(p[0]+a,p[1]+b)
T={w:(F(a,D),F(b,D)) for w,(a,b) in T.items() if (a,b)!=(0,0)}; print({w:tuple(map(str,v)) for w,v in T.items()})
lt='abce'
W=lambda w:'['+','.join('.'+lt[x] for x in w)+']'
Z=lambda z:str(z) if z>=0 else '(%d)'%z
poly=lambda q:'['+', '.join('(%s, %s, %s)'%(W(w),Z(a),Z(b)) for w,a,b in q)+']'
f=open(out,'w')
f.write("""/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude computed the certificate. The program checks/export_lean.py wrote this file.
-/
import PairCertificate

/-!
# Data of the certificate for %s states
-/

namespace PairErrors

"""%{3:'three',4:'four'}[n])
def chunks(typ,nm,doc,items,size):
    """Lists are written in pieces, so that no piece needs a deep recursion."""
    parts=[items[i:i+size] for i in range(0,len(items),size)]
    for j,p in enumerate(parts): f.write('/-- %s, part %d. -/\ndef %sPart%d : %s := [\n  %s]\n\n'%(doc,j+1,nm,j+1,typ,',\n  '.join(p)))
    f.write('/-- %s. -/\ndef %s : %s :=\n  %s\n\n'%(doc,nm,typ,' ++ '.join('%sPart%d'%(nm,j+1) for j in range(len(parts)))))
for bi,(k,qs,Ri,L,t,eps) in enumerate(blocks):
    nb='' if len(blocks)==1 else ' of block %d'%(bi+1)
    chunks('List Poly','%sq%d'%(name,bi+1),'The polynomials'+nb,[poly(q) for q in qs],6)
    chunks('List (List (ℤ × ℤ))','%sR%d'%(name,bi+1),'The matrix `R`'+nb,['['+', '.join('(%s, %s)'%(Z(a),Z(b)) for a,b in row)+']' for row in Ri],6)
    chunks('List (List ℤ)','%sL%d'%(name,bi+1),'The approximate Cholesky factor'+nb,['['+', '.join(map(Z,row))+']' for row in L],9)
    f.write('/-- Block %d. -/\ndef %sB%d : Block where\n  k := %d\n  q := %sq%d\n  R := %sR%d\n  L := %sL%d\n  t := %d\n  ε := %d\n\n'%(bi+1,name,bi+1,k,name,bi+1,name,bi+1,name,bi+1,t,eps))
Ul=sorted(U,key=lambda w:(len(w),w))
chunks('Poly','%sU'%name,'The operator `U`',['(%s, %s, %s)'%(W(w),Z(U[w][0]),Z(U[w][1])) for w in Ul],40)
f.write('/-- The certificate. -/\ndef %s : Cert where\n  D := %d\n  blocks := [%s]\n  U := %sU\n\nend PairErrors\n'%(name,D,', '.join('%sB%d'%(name,b+1) for b in range(len(blocks))),name))
