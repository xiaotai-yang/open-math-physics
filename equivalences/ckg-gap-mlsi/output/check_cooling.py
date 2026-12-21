"""Numerical local-transition tests on noncommuting CKG parents.

The main checks are the coherent energy integral and the projected
test on narrow windows. No spectral gap conjecture is assumed.
"""
from itertools import product
import numpy as np
from numpy.linalg import norm,eigh
from scipy.integrate import quad
from scipy.linalg import eigvalsh
from check_sector import P,I,kron,dag
from check_dual import system,B,sqrt_mat


def test(n, strength, rng):
    d=2**n
    _,rho,G=system(n,strength,rng)
    from check_dual import ant
    K=ant(B(G,sqrt_mat(rho))) - G
    e,U=eigh(K)
    g=e[1]
    eta=g/13
    diff=e[:,None]-e[None,:]
    v=rng.normal(size=e.size)+1j*rng.normal(size=e.size)
    v/=norm(v)
    # A cubic ramp is sufficient for these finite spectral identities.
    a=np.clip(-diff/eta-1,0,1)
    f=a*a*(3-2*a)
    paulis=[I,*P]
    operators=[]
    for x in range(n):
        for A,C in product(paulis,repeat=2):
            L=kron(A if j==x else I for j in range(n))
            R=kron(C if j==x else I for j in range(n))
            T=np.kron(L,R.T)/4
            operators.append(dag(U)@T@U)
    X=np.asarray(operators)
    Y=X*f
    downward=Y.conj().transpose(0,2,1)@Y
    rate=downward.sum(axis=0)
    assert norm(rate[:,0])<1.e-9
    def val(s):
        z=Y*np.exp(s*np.minimum(diff,0.))
        return np.vdot(z@v,(z*diff)@v).real
    integral=quad(val,0,np.inf,epsabs=2.e-10)[0]
    exact=-.5*np.vdot(v,rate@v).real
    Bmin=np.inf
    for cen in e[1:]:
        outer=e<=cen-3*eta
        inner=abs(e-cen)<=eta
        tests=X[:,outer,:][:,:,inner]
        assert norm(tests-Y[:,outer,:][:,:,inner])<1.e-8
        D=(tests.conj().transpose(0,2,1)@tests).sum(axis=0)
        Bmin=min(Bmin,min(eigvalsh(D,np.diag(e[inner]))))
    assert abs(integral-exact)<1.e-7
    Cmin=min(eigvalsh(rate[1:,1:],np.diag(e[1:])))
    assert Cmin>-1.e-7 and Bmin>-1.e-7
    print(f"n={n}, scale={strength:.3g}, g={g:.4g}, "
          f"error={abs(exact-integral):.2g}, "
          f"fixed twirl ratio={Cmin:.5g}, sampled band ratio={Bmin:.5g}")


if __name__=="__main__":
    rng=np.random.default_rng(91006)
    for n, scale in product([2,3],[.3,1.5,2.8]):
        test(n,scale,rng)
