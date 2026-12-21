"""Finite matrix checks for shell-reset and reflection-path.

Check the entropy derivative at a deficient purification, a pair of
conditional entropies, and the chessboard inequality with distinct
complex Hermitian perturbations. These tests do not certify locality
or any uniform gap.
"""
import numpy as np
from scipy.linalg import expm
from scipy.special import logsumexp
from numpy.linalg import eigvalsh,norm,svd
from check_sector import I,P,kron,dag
from check_transport import reductions


def matrix(rng,n):
    a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return (a+dag(a))/np.sqrt(2*n)


def reflected(rng):
    # Four slabs of two spins with different imaginary entries.
    # Each unperturbed bond is real and reflection positive.
    w=rng.uniform(.06,.4,3)
    field=.19*P[0]+.08*P[2]
    def base(n):
        h=np.zeros((2**n,2**n),complex)
        for i in range(n):
            h+=kron(field if j==i else I for j in range(n))
            for p,t in zip(P,w):
                h-=t*kron(p if j==i else p.conj() if j==(i+1)%n else I
                          for j in range(n))
        return h
    ops=[.42*matrix(rng,4) for _ in range(4)]
    def pressure(h,terms):
        delta=sum(kron(p if i==j else np.eye(4) for j in range(len(terms)))
                  for i,p in enumerate(terms))
        return logsumexp(eigvalsh(delta-h))
    h8=base(8)
    h4=base(4)
    swap=np.eye(4)[[0,2,1,3]]
    mirrored=[[p,swap@p.conj()@swap] for p in ops]
    p0=pressure(h8,ops)
    p1=np.array([pressure(h8,j*2) for j in mirrored])
    p2=np.array([pressure(h4,j) for j in mirrored])
    a,b=p1.mean()-p0,np.min(2*p2-p1)
    assert min(a,b)>-1.e-9
    return a,b


def entropy(a):
    p=eigvalsh(a)
    p=p[p>0]
    return -p@np.log(p)


def partitions(v,n):
    z=v.reshape(2**n,2**n)
    full=z@dag(z)
    # A and B are the first two physical sites. The other leg
    # forms the last n sites of the joint pure state.
    pair=np.outer(v,v.conj())
    hi=entropy(reductions(n,full,[0,1]))-entropy(reductions(n,full,[1]))
    lo=entropy(reductions(2*n,pair,[n,n+1]))-entropy(reductions(2*n,pair,[0,n,n+1]))
    mid=entropy(full)-entropy(reductions(n,full,list(range(1,n))))
    assert lo-1.e-9<=mid<=hi+1.e-9
    return np.array([lo,mid,hi])


def derivative(rng):
    # A thermal pair AB and a decoupled exterior qubit. The
    # conditional entropy bounds coincide. A gate on AA' leaves
    # both conditional bounds tight to first order.
    n=3
    yy=np.kron(expm(-.33*matrix(rng,4)),expm(-.41*matrix(rng,2)))
    v=yy.ravel()/norm(yy)
    G=1j*matrix(rng,4)
    def rotate(t):
        z=v.reshape(2,4,2,4).transpose(0,2,1,3).reshape(4,16)
        return (expm(t*G)@z).reshape(2,2,4,4).transpose(0,2,1,3).ravel()
    t=2.e-5
    l=partitions(v,n)
    slope=(partitions(rotate(t),n)-partitions(rotate(-t),n))/(2*t)
    err=max(np.ptp(l),np.ptp(slope))
    assert err<2.e-7
    # A physically rank-deficient Schmidt matrix, with complex tangent.
    y=rng.normal(size=(8,3))+1j*rng.normal(size=(8,3))
    y=y@dag(y)
    y/=norm(y)
    J=1j*matrix(rng,64)
    V=(J@y.ravel()).reshape(8,8)
    u,s,r=svd(y)
    logy=(u*(2*s*np.log(np.maximum(1.e-300,s))))@r
    predicted=-2*np.vdot(V,logy).real
    def f(t):
        m=(expm(t*J)@y.ravel()).reshape(8,8)
        return entropy(m@dag(m))
    diff=abs(predicted-(f(t)-f(-t))/(2*t))
    assert diff<2.e-7
    return err,diff


if __name__=='__main__':
    rng=np.random.default_rng(121047)
    print("maximum conditional entropy and deficient derivative errors",
          np.max([derivative(rng) for _ in range(30)],axis=0))
    print("minimum chessboard and two-length pressure slacks",
          np.min([reflected(rng) for _ in range(8)],axis=0))
