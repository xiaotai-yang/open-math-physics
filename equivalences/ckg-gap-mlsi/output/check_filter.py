"""Check the conditional filter and both strip edges (NumPy, SciPy)."""
import numpy as np
from scipy.integrate import quad_vec
from scipy.linalg import eigh
from check_sector import dag,norm
from check_transport import reductions,powmat,rel


def state(rng,d):
    a=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    b=a@dag(a)+.1*np.eye(d)
    return b/np.trace(b).real


def powers(a):
    p,V=eigh(a)
    return lambda z:(V*np.power(p,z))@dag(V)


def test(rng,n):
    a,rho=state(rng,2**n),state(rng,2**n)
    sub=list(range(n-1))
    a0=reductions(n,a,sub)
    b0=reductions(n,rho,sub)
    gap=rel(a,rho)-rel(a0,b0)
    A,R=powers(a),powers(rho)
    c,d=powers(a0),powers(b0)
    C=lambda z:np.kron(c(z),np.eye(2))
    D=lambda z:np.kron(d(z),np.eye(2))
    def cost(t):
        it=1j*t/2
        Y=A(.5+it)@R(-it)
        Z=C(.5+it)@D(-.5-it)@R(.5)
        X=(D(-it)@R(it)-C(-it)@A(it))@A(.5)
        q=1j*t
        val=np.trace(A(1-q/2)@C(q/2)@D(-q/2)@R(q/2))
        assert abs(norm(Z)**2-1)<1.e-9
        assert abs(norm(X)**2-2+2*val.real)<1.e-9
        return np.pi/4*np.array([norm(X)**2/np.sinh(np.pi*t/2)**2,
                                 norm(Y-Z)**2/np.cosh(np.pi*t/2)**2])
    integral,quaderror=quad_vec(lambda t:cost(t)+cost(-t),0,16,
                                epsrel=2.e-10,epsabs=1.e-10)
    err=abs(sum(integral)-gap)
    assert err<1.e-8
    # Upper/lower boundary multipliers tested on both signs of the frequency.
    w=np.array([-6.,-1.,0.,.01,3.,8.])
    kernels=lambda t: np.exp(1j*t*w)*np.array([[1/np.cosh(np.pi*t)],
                                                [-1j*np.pi/2/np.cosh(np.pi*t)**2]])
    K,_=quad_vec(kernels,-13,13,epsrel=1.e-11)
    edge=max(np.max(abs(K[0]*np.cosh(w/2)-1)),np.max(abs(K[1]*(-2*np.sinh(w/2))-1j*w)))
    assert edge<1.e-9
    print("n=%d divergence drop %.6g, two-edge error %.3g, kernel error %.3g"
          %(n,gap,err,edge))


if __name__=="__main__":
    rng=np.random.default_rng(20261220)
    for n in [2,3,4,5]:
        test(rng,n)
