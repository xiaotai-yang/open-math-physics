"""Independent matrix evaluation of the two strip integrals and the real-line identity.

SciPy and NumPy. Uses analytic frequency integration and adaptive time
quadrature. The thermal state and test state generally do not commute.
"""
from check_sector import P, dag, vec, kron
from numpy.linalg import norm,eigh
import numpy as np
from scipy.special import ndtr
from scipy.integrate import quad_vec


def unitary(rng,d):
    b=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    return np.linalg.qr(b)[0]


def test(n,scale,contrast,rng):
    d=2**n
    e = np.sort(rng.normal(size=d)*scale)
    u = unitary(rng,d)
    pi = np.exp(-e)
    pi /= sum(pi)
    a = dag(u)@kron([P[1]]+[np.eye(2)]*(n-1))@u
    w = np.sqrt(pi)
    z = vec(e[:,None]-e[None,:])
    c = (z[:,None]+z[None,:])/2
    gram = np.exp(-(z[:,None]-z[None,:])**2/8)*(ndtr(-c-.5)+np.exp(-c)*ndtr(c-.5))
    vals,basis = eigh(gram)
    V = ((basis*np.sqrt(np.maximum(0,vals))).T*vec(a)).reshape(-1,d,d)
    def gain(A):
        return np.sum(V.conj().transpose(0,2,1)@A@V,axis=0)
    G = gain(np.eye(d))
    B = G*w[:,None]/(w[:,None]+w[None,:])
    def L(A):
        return gain(A)-dag(B)@A-A@B
    p = np.exp(np.linspace(-contrast,0,d))
    p /= sum(p)
    Q = unitary(rng,d)
    def eta_power(s):
        return (Q*p**s)@dag(Q)
    S = eta_power(1.)
    Y = eta_power(.5)
    H = (Q*np.log(p))@dag(Q)-np.diag(np.log(pi))
    E = -np.trace((Y*(pi**.25)[:,None]*(pi**.25)[None,:])@
                  L(Y/(pi**.25)[:,None]/(pi**.25)[None,:])).real
    I = -np.trace(S@L(H)).real
    def angle(t):
        left=eta_power(1j*t)*pi[None,:]**(-.5j*t)
        U=pi[:,None]**(-.5j*t)*left
        A=(U@V-V@U)@(pi[:,None]**(.5j*t)*Y)
        return (np.vdot(A,A)/2).real
    def q(t):
        M=eta_power(1j*t)*pi[None,:]**(-1j*t)
        return M@V@dag(M)@Y
    err=0
    for t in [-1.72,.025,.38,1.58]:
        T=q(t/2)-q(-t/2)
        err=max(err,abs(angle(t)-np.vdot(T,T).real/2))
    def integrand(t):
        h=np.pi*t
        return angle(t)*np.array([2/np.cosh(h),np.pi*.5*(
            1/np.sinh(h/2)**2+1/np.cosh(h/2)**2)])
    values,_=quad_vec(integrand,0,15,epsabs=1.e-10,epsrel=3.e-11)
    error=max(err,np.max(abs(values-np.array([E,I]))))
    print(f"{n} qubits, E={E:.6g}, I={I:.6g}, I/E={I/E:.5g}, max error={error:.3g}")
    assert error<1.e-7 and I>=np.pi*E-1.e-9


if __name__=="__main__":
    rng=np.random.default_rng(108)
    for n in [2,3]:
        for scale,contrast in [(.25,.2),(2.,4.),(1.,30.),(4.,8.)]:
            test(n,scale,contrast,rng)
