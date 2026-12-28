"""High precision reference values (mpmath, 30 digits, not rigorous) for the tests."""
import mpmath as mp
mp.mp.dps = 30
half = mp.mpf(1)/2
def ehat(g, y, p):
    a = mp.sqrt(1-p); b = mp.sqrt(y-p); return ((a-b)**(2*g)+(a+b)**(2*g))/2
def M(g, y, p):
    s = mp.mpf(0); t = mp.mpf(1); n = 0
    while True:
        s += t*mp.hyp2f1(-2*g, n-g, n+g+1, y); t *= (n-g)**2*(3*g+1+n)/((n+half)*(g+1+n)*(n+1))*p; n += 1
        if abs(t) < mp.mpf(10)**(-mp.mp.dps-2): return s
def E(g, y, p): return ehat(g, y, p)+M(g, y, p)
def G(g, y):
    p = y/(2*(1+g*y)); J = mp.hyp2f1(-2*g, -2*g, 1, y)
    return 2*mp.log(((1-y)**(2*g)+3*J)/4)-3*mp.log(E(g, y, p)/2)-g*mp.log((1+g*y)**2/((1-p)*(1+2*g*y)))
def Gcoef(g, y, i, j):
    """Taylor coefficient of dg^i dy^j, i,j<=2, by central differences with step 1e-12 in 50 digits (error about 1e-22)"""
    st = {0: ((0, 1),), 1: ((1, half), (-1, -half)), 2: ((1, half), (0, -1), (-1, half))}      # 2 contains the factor 1/2!
    with mp.workdps(50):
        h = mp.mpf(10)**-12; g = mp.mpf(g); y = mp.mpf(y)
        return sum(a*b*G(g+u*h, y+v*h) for u, a in st[i] for v, b in st[j])/h**(i+j)
def X(g, y, p):
    """f''/(g(1-g)L^{1-g}) by a numerical second derivative"""
    f = lambda q: (3-(1-4*g)*y-((1-4*g)+4*g*(1-g)*y)*q)**(1-g)*E(g, y, q)
    L = 3-(1-4*g)*y-((1-4*g)+4*g*(1-g)*y)*p
    with mp.workdps(50):
        h = mp.mpf(10)**-12; d2 = (f(p+h)-2*f(p)+f(p-h))/h**2
    return d2/(g*(1-g)*L**(1-g))
