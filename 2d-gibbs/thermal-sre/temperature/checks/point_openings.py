"""Exact finite identities and numerical checks for the point openings.
The tests do not verify locality or the asymptotic claims.
"""
from fractions import Fraction as F
from itertools import product
from math import prod, pi
import numpy as np
from scipy.linalg import expm, norm
from scipy.integrate import quad
from numpy.polynomial.legendre import leggauss

rng = np.random.default_rng(202612)
I = np.eye(2)
X = np.array([[0.,1],[1,0]])
Y = np.array([[0.,-1j],[1j,0]])
Z = np.diag([1.,-1])


def kron(*args):
    a=np.eye(1)
    for x in args:
        a=np.kron(a,x)
    return a


def exact_list():
    count=0
    for m in range(2,7):
        p=F(1,21)
        for gam in (F(1,4), F(1,71), F(1,901)):
            s=1-p*gam
            for values in product((F(1,4), F(2,5), F(1)),repeat=m):
                v,*arr=values
                ds=[(x-p)/s for x in arr]
                ns=[x-p for x in arr]
                assert all(0<n<=d<=x for n,d,x in zip(ns,ds,arr))
                w=(v-p)*(prod(arr)-prod(ns))+p*(prod(arr)-prod(ds))+(p+s**(m-1)*(v-p))*prod(ds)
                assert w==prod(values)
                for smaller in (ns,ds):
                    assert prod(arr)-prod(smaller)==sum(prod(smaller[:j])*(x-smaller[j])*prod(arr[j+1:])
                                                         for j,x in enumerate(arr))
                count+=1
    print(f"List identities with positive telescope tested on {count} rational spectra.")


def herm(n,amp=1.):
    a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    a=a+a.conj().T
    return amp*a/norm(a,2)


def kernel():
    u,w=leggauss(240)
    t=u*7
    wt=w*7
    c=1/np.sum(wt*np.exp(-np.cosh(t)))
    mu=c*np.exp(-np.cosh(t))
    c0=pi*c*np.exp(-1)
    ker=c*np.exp(-np.cosh(t-.5j))/(.5+1j*t)
    z=np.linspace(-12,12,73)
    val=1+np.sum(wt*mu*np.expm1(1j*z[:,None]*t)/(1j*t),axis=1)/c0
    shifted=np.sum(wt*ker*np.exp(1j*z[:,None]*t),axis=1)/c0
    err=max(np.max(abs(val+val[::-1]-2)), np.max(abs(shifted-val*np.exp(-z/2))))
    assert err<5e-11
    print(f"Two real-time multiplier identities, maximum residual {err:.3g}")
    for b in (0,1,3,10,100,1000):
        delta=1/(10*(1+b))
        a=lambda t:np.exp(-delta*np.cosh(t))/np.cosh(pi*t/(1+delta))
        mu_inverse=2*quad(a,0,18,epsabs=1e-12)[0]
        amp=2*quad(lambda t:t*abs(a(t+.5j)),0,18,epsabs=1e-12,points=[delta,10*delta,.5])[0]/mu_inverse
        limit=(1+delta)**2/(2*mu_inverse)
        assert amp<=limit+1e-11 and limit<=.5+5*delta
        print(f"b={b:4d}  shifted first absolute moment={amp:.9f}  upper bound={limit:.9f}")
    def maps(K,T):
        vals,U=np.linalg.eigh(K)
        z=(vals[:,None]-vals[None,:]).reshape(-1,1)
        p=1+np.sum(wt*mu*np.expm1(1j*z*t)/(1j*t),axis=1)/c0
        h=np.sum(wt*ker*np.exp(1j*z*t),axis=1)/c0
        tw=U.conj().T@T@U
        return tuple(U@(weight.reshape(T.shape)*tw)@U.conj().T for weight in (p,h))
    return maps


def balance(maps):
    maximum=0.
    min_eig=1.
    for _ in range(12):
        K=herm(8,4)
        W=herm(8,.025)
        S=expm(-K/2)
        O=np.eye(8)
        answer=S@(O+W)@S
        running=np.zeros_like(S)
        for k in range(6):
            P,B=maps(K,W)
            physical=(O+B)@S
            copy=S@(O+P)
            maximum=max(maximum,norm(P+P.conj().T-2*W),norm(physical-copy))
            running+=2**(-k-1)*physical@physical.conj().T
            W=-P@P.conj().T
            min_eig=min(min_eig,np.linalg.eigvalsh(O+W)[0])
            maximum=max(maximum,norm(running+2**(-k-1)*S@(O+W)@S-answer))
    assert maximum<1e-10 and min_eig>.95
    print(f"Physical transport and six-step positive splitting residual {maximum:.3g}, minimum residual eigenvalue {min_eig:.6f}")


def center_split():
    maxerr=0.
    for d in (2,3,5,12):
        for _ in range(20):
            W=herm(2*d,.0001)
            total=np.zeros_like(W)
            for h in (I,X,Y,Z):
                w=np.einsum('ij,jkiv->kv',h,W.reshape(2,d,2,d))/2
                alpha=.01
                for s in (1,-1):
                    A=I+s*alpha*h
                    B=np.eye(d)+s*4*w/alpha
                    assert np.linalg.eigvalsh(A)[0]>.9
                    assert np.linalg.eigvalsh(B)[0]>.9
                    total+=kron(A,B)/8
            maxerr=max(maxerr,norm(total-np.eye(2*d)-W))
    assert maxerr<1e-12
    print(f"80 single-spin product expansions with nontrivial exterior, residual {maxerr:.3g}")


def ordered_lists():
    # Product of disjoint right operations before conditional positive expansion.
    # The background amplitude need not factor across candidate balls.
    maxerr=0
    for m in (2,3,4):
        for _ in range(15):
            V=[expm(herm(2,.23))@expm(1j*herm(2,.45)) for i in range(m)]
            S=expm(herm(2**m,1.2))
            p=.06
            M=[v@v.conj().T for v in V]
            exact=S@kron(*M)@S
            accum=np.zeros_like(exact)
            for successes in product((True,False),repeat=m):
                chosen=[I if success else v for success,v in zip(successes,V)]
                Q=[p*I if success else I-p*np.linalg.inv(v.conj().T@v)
                   for success,v in zip(successes,V)]
                left=S@kron(*chosen)
                accum += left@kron(*Q)@left.conj().T
            maxerr=max(maxerr,norm(exact-accum))
    assert maxerr<1e-10
    print(f"Joint positive products on 45 entangled backgrounds, residual {maxerr:.3g}")


if __name__=="__main__":
    exact_list()
    maps=kernel()
    balance(maps)
    center_split()
    ordered_lists()
    print("All finite point-opening identities passed.")
