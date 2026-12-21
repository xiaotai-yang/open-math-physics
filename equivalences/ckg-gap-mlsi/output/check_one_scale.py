"""Test the local reset, first-order correction and circuit cover identities.

The finite unitary examples use one bit per site for simple tensor
arithmetic. No gap or asymptotic circuit conclusion is inferred.
"""
import numpy as np
from scipy.linalg import expm
from numpy.linalg import norm
from check_sector import dag,kron,I
from check_transport import reductions


def skew(rng,d):
    a=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    return (a-dag(a))/np.sqrt(2*d)


def install(n,sites,gate):
    order=sites+[j for j in range(n) if j not in sites]
    perm=list(np.argsort(order))
    m=np.kron(gate,np.eye(2**(n-len(sites))))
    return m.reshape((2,)*(2*n)).transpose(perm+[i+n for i in perm]).reshape(m.shape)


def zero(n):
    return np.eye(2**n)[0].astype(complex)


def density(x):
    return np.outer(x,x.conj())


def reset(rho,n,sites):
    rest=[j for j in range(n) if j not in sites]
    a=reductions(n,rho,rest)
    return install(n,sites,density(zero(len(sites))))@install(n,rest,a)


def patch(rng):
    # A depth-one circuit with propagation one. Use the ring metric. The retained
    # data B are next to the missing center C. A is outside
    # the expanded implementation, and D is a discarded outer spin.
    n=8
    U=install(n,[1,2],expm(skew(rng,4)))@install(n,[3,4],expm(skew(rng,4)))
    U=U@install(n,[5,6],expm(skew(rng,4)))@install(n,[0,7],expm(skew(rng,4)))
    A,B,C,D=[0,7],[2,4],[3],[6]
    bg=sorted(A+B+C)
    def repair(rho):
        sig=U@reset(dag(U)@rho@U,n,[1,2,3,4,5])@dag(U)
        return reductions(n,sig,bg)
    target=density(U@zero(n))
    err=norm(repair(reset(target,n,C+D))-reductions(n,target,bg))
    v=rng.normal(size=2**n)+1j*rng.normal(size=2**n)
    rho=density(v/norm(v))
    err=max(err,norm(repair(rho)-repair(reset(rho,n,C+D))))
    assert err<1.e-10
    return err


def correction(rng):
    # All test sites fit in each patch. The calculation tests
    # the ordered split of failures and the cancellation.
    n=4
    z=zero(n)
    G=skew(rng,2**n)
    R=density(z)
    p=density(zero(1))
    steps=[.03,.015,.0075]
    err=[]
    for t in steps:
        y=expm(t*G)@z
        tau=density(y)
        v=np.eye(len(z))
        tot=np.zeros_like(tau)
        for j in range(n):
            q=kron(p if k<j else I-p if k==j else I for k in range(n))
            tot+=q
            B=q@tau@R-R@tau@q
            v=v@np.linalg.solve(np.eye(len(z))-.5*B,np.eye(len(z))+.5*B)
        assert norm(tot+R-np.eye(len(z)))<1.e-12
        err.append(norm((dag(v)@y)[1:]))
    ratios=np.array(err[:-1])/np.array(err[1:])
    assert np.min(ratios)>3.2
    return min(ratios)


def cover(rng):
    # Two copies of a ring. Each site has left and right wires.
    # The only bonds changed are the two closing pairs.
    gates=[expm(skew(rng,4)) for _ in range(3)]
    def state(copies):
        a=kron([v@zero(2) for _ in range(copies) for v in gates])
        return np.rollaxis(a.reshape((2,)*(6*copies)),-1,0).ravel()
    def reduced(v,n,sites):
        J=sites+[j for j in range(n) if j not in sites]
        u=v.reshape([2]*n).transpose(J).reshape(2**len(sites),-1)
        return u@dag(u)
    a=state(1)
    old=kron([a,a])
    new=state(2)
    obs=[1,2,3,4,7,8]
    err=norm(reduced(old,12,obs)-reduced(new,12,obs))
    err=max(err,norm(reduced(new,12,[11,0,5,6])-reduced(old,12,[5,0,11,6])))
    assert err<1.e-11
    return err


if __name__=='__main__':
    rng=np.random.default_rng(319410)
    print("max patch channel error",max(patch(rng) for _ in range(3)))
    print("min reduction of first-order error on halving the parameter",
          min(correction(rng) for _ in range(18)))
    print("max cover comparison error",max(cover(rng) for _ in range(10)))
