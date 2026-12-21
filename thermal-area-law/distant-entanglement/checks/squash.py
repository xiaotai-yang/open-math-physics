"""Independent numerical checks of the squashing extension and of the entropy reduction.

mpmath is used to avoid cancellation when the squared bias is very small.
The examples in the second test do not prove the proposed entropy inequality.
"""
import mpmath as mp
import numpy as np
from certificate import gammas

def row(n):
    mp.mp.dps=80+18*n
    lam=[mp.sqrt(mp.mpf(1)/16+mp.mpf(j)/(32*n)) for j in range(1,2*n+1)]
    def num(t):
        if t==0: return mp.mpf(1)
        return (1-t*t)**n*((-1)**n)*mp.chebyt(2*n+1,t)/((2*n+1)*t)
    def profile(t):
        return num(t)/mp.fprod(1-x*x*t*t for x in lam)
    d=[num(1/x)*x*x/mp.fprod(1-(y/x)**2 for y in lam if y!=x)
       for x in lam]
    q=mp.mpf('.005')/(1+sum(abs(t)/x for t,x in zip(d,lam)))
    a=[mp.sqrt(abs(q*t/x)) for t,x in zip(d,lam)]
    b=[v*mp.sign(t) for t,v in zip(d,a)]
    size=4*n+2
    V=mp.matrix(size)
    V[0,size-1]=q
    for j in range(len(lam)):
        V[1+2*j,2+2*j]=lam[j]
        V[0,1+2*j]=a[j]
        V[size-1,2+2*j]=b[j]
    V=V-V.T
    h=mp.j*V
    assert max(abs(i) for i in mp.eighe(h,eigvals_only=True))<.75
    for k in range(1,7):
        t=mp.mpf(k)/6
        j=mp.eye(size)+t*h
        subset=[0,size-1]
        ext=mp.matrix([[j[x,y] for y in subset] for x in subset])
        cross=mp.matrix([[j[x,y] for y in range(1,size-1)] for x in subset])
        schur=ext-cross*j[1:size-1,1:size-1]**-1*cross.H
        assert abs(schur[0,1]-mp.j*t*q*profile(t))<mp.mpf('1e-60')*q

    def S(mat):
        eig=mp.eighe(mat,eigvals_only=True)
        return sum(-((1+x)/2)*mp.log((1+x)/2) for x in eig)
    cmi=S(h[:-1,:-1])+S(h[1:,1:])-S(h[1:-1,1:-1])-S(h)
    def cost(t):
        if t==0: return q*q/2
        c=1-sum(t*t*u*u/(1-t*t*x*x) for u,x in zip(a,lam))
        return -mp.log1p(-(q*t*profile(t)/c)**2)/(2*t*t)
    integral=mp.quad(cost,[0,1])
    err=abs((cmi-integral)/integral)
    assert err<mp.mpf('1e-33')
    assert 0<n*cmi/q**2<2
    print(f"n={n}, q={mp.nstr(q,6)}, n times CMI/q^2 = {mp.nstr(n*cmi/q**2,8)}, "
          f"relative difference {mp.nstr(err,4)}")
def entropy_test():
    rng=np.random.default_rng(7753)
    worst=0
    def entropy(A):
        p=np.maximum(np.linalg.eigvalsh(A),1e-14)
        return -np.sum(p*np.log(p))
    for m in [4,6,8]:
        c=gammas(m)
        d=len(c[0])
        P=np.diag([1.-2*(i.bit_count()%2) for i in range(d)])
        for _ in range(60):
            x=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
            rho=x@x.conj().T
            rho=(rho+P@rho@P)/(2*rho.trace())
            def ratio(A):
                h=entropy(A)
                return sum(np.log(2)+h-entropy((A+g@A@g)/2) for g in c)/h
            sampled=ratio(rho)
            assert sampled<2+1e-8
            worst=max(worst,sampled)
        # Independent occupation law attains coefficient two.
        ret=np.array([1.])
        for v in rng.uniform(.15,.8,size=m//2):
            ret=np.kron(ret,[v,1-v])
        assert abs(ratio(np.diag(ret))-2)<1e-11
    print("180 random parity invariant states, maximum sampled ratio",round(worst,7))
    print("Independent occupations attain 2. This test is not a proof for general states.")
if __name__=="__main__":
    for n in range(1,6):
        row(n)
    entropy_test()
