"""Check the first three pressure coefficients in fixed-fields.tex.

Here all sites are kept. This tests the differential cancellations
with the exact Gaussian integrals in a finite noncommuting system.
"""
import numpy as np
from numpy.linalg import eigh,norm
from scipy.linalg import expm
from scipy.special import softmax,logsumexp
from check_sector import kron,I,P,vec,dag
from check_encoding import parent


def thermal_generator(H,ops):
    e,U=eigh(H)
    p=softmax(-e)
    rho=(U*p)@dag(U)
    L=parent(e,[dag(U)@O@U for O in ops])
    w=vec((p[:,None]*p[None,:])**.25)
    L=-L*w[None,:]/w[:,None]
    freq=vec(e[:,None]-e[None,:])
    d=freq[:,None]-freq[None,:]
    L=L*np.exp(-d*d/4)/np.cosh(d/4)
    A=np.kron(U,U.conj())
    L=A@L@dag(A)
    assert norm(L@vec(I if len(e)==2 else np.eye(len(e))))<1.e-9
    assert norm(dag(L)@vec(rho))<1.e-9
    return rho,L


def test(n,rng,time):
    ops=[kron(p if j==i else I for j in range(n)) for i in range(n) for p in P]
    d=2**n
    def random():
        h=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        h=h+dag(h)
        return h/norm(h,2)
    D=1.7*random()
    A=random()
    rho,L=thermal_generator(D,ops)
    # Integrate exp(tL) using a block triangular exponential.
    zero=np.zeros_like(L)
    width=d*d
    R=expm(time*np.block([[L,np.eye(width)],[zero,zero]]))
    T=R[:width,:width]
    G=R[:width,width:]
    def apply(Q,H):
        v=(Q@vec(H)).reshape(d,d)
        assert norm(v-dag(v))<1.e-6
        return (v+dag(v))/2
    def expect(M):
        return np.trace(rho@M).real
    def press(M):
        return logsumexp(-np.linalg.eigvalsh(M))
    def first(B):
        h=1.5e-5
        return (thermal_generator(D+h*B,ops)[1]-thermal_generator(D-h*B,ops)[1])/(2*h)
    def second(B):
        h=3.2e-4
        return (thermal_generator(D+h*B,ops)[1]+thermal_generator(D-h*B,ops)[1]-2*L)/h**2
    B=apply(T,A)
    delta=B-A
    M=apply(G,A)
    err=norm(apply(L,M)-delta)
    f1=first(A)
    f2=first(delta)
    # A2(z) = -dL[A z + (B-A) z^2/2] G A.
    C2=-apply(f1+f2/2,M)
    coef3=-apply(first(-apply(f1/2+f2/6,M)),M)
    for z in (.5-1/np.sqrt(12),.5+1/np.sqrt(12)):
        coef3+=.25*apply(second(A+z*delta),M)
    # The second stage also changes the third coefficient.
    C3=coef3-apply(first(B),apply(G,C2))
    B2=apply(T,C2)
    B3=apply(T,C3)
    assert norm(C2-dag(C2))<1.e-8
    assert abs(expect(B)-expect(A))<1.e-8
    def difference(t):
        return press(D-t*A)-press(D-t*B-t*t*B2-t**3*B3)
    # Symmetric differences remove the odd terms from the quadratic test.
    t=.006
    def second_c(t):
        return (difference(t)+difference(-t))/(2*t*t)
    def third_c(t):
        return (difference(t)-difference(-t))/(2*t**3)
    err2=abs(4*second_c(t/2)-second_c(t))/3
    err3=abs(4*third_c(t/2)-third_c(t))/3
    assert max(err,err2,err3)<3.e-6,(err,err2,err3)
    return err,err2,err3


if __name__=='__main__':
    rng=np.random.default_rng(481624)
    rows=[test(n,rng,t) for n in (2,3) for t in (.14,.5,2.1)]
    print('max integrated generator, quadratic and cubic coefficient errors',
          np.max(rows,axis=0))
