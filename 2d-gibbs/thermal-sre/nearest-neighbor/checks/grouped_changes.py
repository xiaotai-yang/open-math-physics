"""Checks of grouped physical updates and pure-vector tests."""
from itertools import product
from math import prod
import numpy as np

from identities import adj,check,matrix,polar,vector,rng
from scale_identities import positive_power,hermitian


def unitary(a):
    return polar(a)[0]


def grouped_update():
    # Each contraction shares a single ancillary letter. The counter persists.
    # A padding scalar is treated as one additional contraction.
    for k in range(1,6):
        d=4
        eye=np.eye(d)
        gates=[eye+.001*matrix(d) for _ in range(k)]
        scales=[np.linalg.norm(x,2)+.001 for x in gates]
        factors=[v/s for v,s in zip(gates,scales)]+[eye*prod(scales)/1.25]
        mod=len(factors)+1
        def select(a):
            u=np.block([[a,positive_power(eye-a@adj(a),.5)],
                        [positive_power(eye-adj(a)@a,.5),-adj(a)]])
            check(adj(u)@u,np.eye(2*d))
            w=np.kron(np.eye(mod),u)
            plus=np.roll(np.eye(mod),1,axis=0)
            one=np.diag([0.,1.])
            perm=np.kron(np.eye(mod),np.kron(np.eye(2)-one,eye))+np.kron(plus,np.kron(one,eye))
            return perm@w
        v=np.eye(2*d*mod)
        for a in factors:
            v=select(a)@v
        true=eye
        for a in gates:
            true=a@true
        check(v[:d,:d],true/1.25)
        before=np.r_[vector(d),np.zeros(len(v)-d)]
        after=v@before
        c=np.linalg.norm(after[:d])
        if c<.5:
            raise ArithmeticError("Grouped chart norm too small.")
        z=np.exp(1j*np.arccos(1-1/(2*c*c)))
        w=1-1/(1+(z-1)*c*c)
        after[:d]*=z
        b=adj(v)@after
        b+=(w-1)*before*np.vdot(before,b)
        out=v@b
        goal=true@before[:d]
        check(out[:d],(z-1)*goal/1.25)
        check(out[d:],np.zeros(len(v)-d))
    print("Shared counter, grouped change and full work return verified for five lengths.")


def phase_moments():
    # Exhaustive independent real signs with complex eigenvectors.
    for d in range(2,8):
        v=unitary(matrix(d))
        p=rng.uniform(size=d)
        p/=p.sum()
        rho=(v*p)@adj(v)
        pure=np.array([v@(np.sqrt(p)*bits) for bits in product((1.,-1.),repeat=d)])
        cov=pure.T@pure.conj()/len(pure)
        check(cov,rho)
        for rank in range(1,d+1):
            u=unitary(matrix(d))
            m=(u*np.r_[rng.uniform(size=rank),np.zeros(d-rank)])@adj(u)
            x=np.einsum("ki,ij,kj->k",pure.conj(),m,pure).real
            mean=np.trace(rho@m).real
            check(x.mean(),mean)
            for k in range(1,9):
                if np.mean(x**k)>(2*k*mean)**k+1.e-14:
                    raise ArithmeticError("Phase moment too large.")
    print("All random-sign vectors in dimensions 2 through 7 checked through moment eight.")


if __name__=="__main__":
    grouped_update()
    phase_moments()
