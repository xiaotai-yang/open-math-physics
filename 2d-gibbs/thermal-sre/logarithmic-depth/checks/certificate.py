"""Exact rational check of the r=2, N=9 comparison.

Arithmetic in Q[s]/(s^2-1/8) with a polynomial variable x in [0,1].
No eigenvector roundoff, quadrature, SciPy or floating-point trigonometry.
"""
from fractions import Fraction as F
from math import comb
def pair(x):
    if isinstance(x,tuple):return x
    return (F(x),F(0))
def add(x,y):
    a,b=pair(x);c,d=pair(y)
    return a+c,b+d
def mul(x,y):
    a,b=pair(x);c,d=pair(y)
    return a*c+F(1,8)*b*d,a*d+b*c
def plus(*a):
    h=[pair(0)]*max(map(len,a))
    for p in a:
        for i,x in enumerate(p):
            h[i]=add(h[i],x)
    return h
def prod(*a):
    v=[1]
    for p in a:
        h=[pair(0)]*(len(p)+len(v)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(v):
                h[i+j]=add(h[i+j],mul(x,y))
        v=h
    return v
def scale(v,t):return prod([t],v)
def powp(v,n):return prod(*(v for i in range(n)))
def det(z):
    return prod(z,plus(powp(z,2),[F(-1,8)]))
def bernstein(p):
    n=len(p)-1
    assert all(b==0 for a,b in p)
    return [sum(p[j][0]*F(comb(k,j),comb(n,j)) for j in range(k+1)) for k in range(n+1)]
def cert():
    # u = Lambda+3. Linear substitution for 9 <= Lambda <= 81/8.
    u=[12,F(9,8)]
    w1,w2=F(7,4),F(9,4)
    terms=[]
    # Differences of the two bridge frequencies in the cross coefficient.
    for sign,m in [(-1,4),(0,-8),(1,4)]:
        z=plus(u,[(F(0),F(sign))])
        num=scale(powp(z,4),m*(w1-w2))
        den=prod(det(plus(u,z)),plus(z,[w1]),plus(z,[w2]))
        terms.append((num,den))
    # Minus the diagonal coefficient.
    for w in [w1,w2]:
        terms.append(([-w**4/2],powp(det(plus(u,[w])),2)))
    ds=[d for n,d in terms]
    den=prod(*ds)
    num=plus(*(prod(k,*ds[:i],*ds[i+1:]) for i,(k,d) in enumerate(terms)))
    marg=plus(num,scale(den,F(-1,10**6)))
    bn=bernstein(marg)
    bd=bernstein(den)
    assert min(bn)>0 and min(bd)>0
    print("r = 2, N = 9, Lambda in [9,81/8]")
    print("degree",len(bn)-1,"positive difference coefficients",len(bn))
    print("minimum difference coefficient",min(bn))
    print("minimum denominator coefficient",min(bd))
    print("Certified (B_infinity-A_infinity)/c_r^2 > 1/1000000")
    # 2<e<3 is enough for the remaining checks.
    # 100(1+beta)exp(-1.5 beta) < (10^-6/2) (8 N)^(-4).
    beta=5000;N=9
    assert F(100*(1+beta),2**(3*beta//2)) < F(1,2*10**6*(8*N)**4)
    assert F(1,2*10**6*(8*N)**4)>F(1,2**(30*N))
    # Remainders divided by exp(-2430N) using exp(2*beta*g)<=3.
    assert 2*beta < 2**(1000*N)
    rem=F(1+4*beta**2,2**((beta-2430)*N))+F(2*4*3*(2*beta)**3,2**((3000-2430)*N))
    assert rem<F(1,2)
    assert 3*2**(2*N+3*2+4) < 2**(70*N)
    print("Verified finite beta bounds with integer comparisons.")
if __name__=="__main__":cert()
