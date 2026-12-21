"""Check the Gaussian smoothing and accretive square-function calculation.

The tests use a direct symmetric gain matrix, random noncommuting inputs
and numerical integration in the scale variable log r.
"""
import numpy as np
from numpy.linalg import eigh, norm
from scipy.integrate import quad_vec
from check_dual import system, B, sqrt_mat, ant, dag, vec


def test(n, strength, rng):
    _, rho, G = system(n, strength, rng)
    d = len(rho)
    w = np.diag(rho)
    omega = np.log(w[:,None]/w[None,:])
    psi = np.sqrt(rho)
    K = ant(B(G,psi))-G
    E = lambda Z: np.vdot(vec(Z),K@vec(Z)).real
    a = rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    a = a@dag(a)
    a /= np.trace(a)
    S = np.exp(-omega**2)*a
    U = sqrt_mat(S)
    variance = norm(omega*U)**2
    assert variance <= 1/8+1.e-9
    Z = U/np.cosh(.375*omega)
    m = (w[:,None]*w[None,:])**.25
    F = Z/m
    A = F*np.exp(-omega/4)
    assert min(eigh((A+dag(A))/2)[0]) >= -1.e-10
    x,V=eigh(F)
    def integrand(v):
        r=np.exp(v)
        q=(V*(x/(x+r)))@dag(V)
        T=q@q@q
        lifted=T*m
        lA=q*np.exp(-omega/4)
        z=lA@(np.eye(d)-lA)
        return np.r_[r*vec(T), r*r*np.trace(rho@T), r*r*E(lifted), vec(dag(z)@z)]
    res,_=quad_vec(integrand,-55,55,epsabs=1.e-11,epsrel=1.e-11)
    first=norm(res[:d*d]-.5*vec(F))
    second=abs(res[d*d]-.5*np.trace(rho@F@F))
    ratio=res[d*d+1].real/E(Z)
    square=res[d*d+2:].reshape(d,d)
    bound=max(eigh(square)[0])
    assert bound <= .5+1.e-9
    assert ratio <= 4.5+1.e-8 and max(first,second) < 1.e-8
    print(f"n={n}, strength={strength}, modular variance={variance:.5g}, "
          f"max integral residual={max(first,second):.2g}, "
          f"energy ratio={ratio:.5g}, square norm={bound:.4g}")


if __name__=="__main__":
    rng=np.random.default_rng(70022)
    for n in [2,3]:
        for strength in [.3, 1.5, 4.]:
            test(n,strength,rng)
