"""Numerical checks of the entropy-current and angular identities.

Enumerates a four-site binary law. Also tests a small non-diagonal
boundary likelihood with a commuting quantum reference. Requires SciPy.
"""
from itertools import product
import numpy as np
from numpy.linalg import eigh,norm
from scipy.linalg import expm
from scipy.special import expit, softmax
from scipy.integrate import quad_vec
from check_sector import kron, P, dag


def reductions(n,rho,sites):
    idx=list(sites)+[i for i in range(n) if i not in sites]
    assert len(idx)==n
    d=2**len(sites)
    a=rho.reshape([2]*(2*n)).transpose(idx+[i+n for i in idx])
    m=2**n//d
    return np.trace(a.reshape(d,m,d,m),axis1=1,axis2=3)


def powmat(r,p=None):
    a,u=eigh(r)
    w=np.log(a) if p is None else a**p
    return (u*w)@dag(u)


def rel(a,b):
    return np.trace(a@(powmat(a)-powmat(b))).real


def petz(n,a,b,size):
    region=list(range(size))
    term=powmat(reductions(n,b,region),-.5)
    f=term@a@term
    return powmat(b,.5)@np.kron(f,np.eye(2**(n-size)))@powmat(b,.5)


def quantum(rng):
    # H is diagonal in an entangled graph-state basis.
    n=6
    Z=P[2]
    X=P[0]
    local=[kron(X if i==j else Z if abs(i-j)==1 else np.eye(2)
                for i in range(n)) for j in range(n)]
    h=sum(rng.normal()*.36*p for p in local)
    rho=expm(-h)
    rho/=np.trace(rho)
    b=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))
    F=np.kron(np.eye(16),b@dag(b))
    F=F/np.trace(rho@F).real
    Y=powmat(rho,.5)
    s=Y@F@Y
    m=5
    A=list(range(m))
    fa=powmat(reductions(n,rho,A),-.5)
    a=reductions(n,s,A)
    F2=fa@a@fa
    left=norm(F2-np.kron(np.eye(4),reductions(m,F2,[2,3,4])/4))
    # Check equality on the innermost unmodified site.
    out=petz(n,a,rho,m)
    err=norm(reductions(n,out,[0])-reductions(n,s,[0]))
    S=[1,2,3,4,5]
    eq=abs(rel(s,rho)-rel(reductions(n,s,S),reductions(n,rho,S)))
    assert max(left,err,eq)<1.e-9
    return max(left,err,eq)


def classical(rng):
    n=4
    z=np.array(list(product([-1.,1.],repeat=n)))
    mu=softmax(z@rng.uniform(-.4,.4,n)+(z[:,:-1]*z[:,1:])@rng.uniform(-.5,.5,n-1))
    a=softmax(rng.normal(size=2**n)*4)
    D=[]
    G=[]
    for mask in range(2**n):
        code=np.arange(2**n)&mask
        da=np.bincount(code,weights=a)[code]
        dm=np.bincount(code,weights=mu)[code]
        H=np.log(da/dm)
        D.append(a@H)
        G.append(H)
    eps=0.
    for i in range(n):
        flip=np.arange(2**n)^(1<<i)
        rate=mu[flip]/(mu+mu[flip])
        I=a@(rate*(G[-1]-G[-1][flip]))
        T=((1<<i)|((1<<i)>>1)|((1<<i)<<1))&((1<<n)-1)
        for mask in range(1<<n):
            L=a@(rate*(G[mask]-G[mask][flip]))
            delta=D[T|mask]-D[mask&~T]
            if mask&T==T:
                assert L<=I+1.e-10
            elif mask&T==0:
                assert abs(L)<1.e-10
            else:
                eps=max(eps,max(0,L-I)/(max(0,delta)*I+1.e-24)**.5)
    return eps


def rotations():
    k=np.pi/2
    w=np.array([0.,.01,.5,2.,8.,12.])
    def p(v):
        return (k/2/np.cosh(k*(v-.25j))**2).real
    f=quad_vec(lambda v:2*p(v)*np.cos(v*w),0,28)[0]
    ref=np.ones(len(w))
    y=np.pi*w[1:]/(2*k)
    ref[1:]=np.cosh(w[1:]/4)*y/np.sinh(y)
    assert max(abs(f-ref))<1.e-10
    return max(abs(f-ref))


if __name__=="__main__":
    rng=np.random.default_rng(45)
    print("maximum commuting reconstruction error",max(quantum(rng) for _ in range(14)))
    print("sampled excess current to square root ratio",max(classical(rng) for _ in range(80)))
    print("angular Fourier error",rotations())
