"""Checks of the point-selection mixture and its return to the data."""
from itertools import combinations
from math import pi
import numpy as np
from identities import adj,check,matrix,polar,vector
from scale_identities import positive_power,tensor,hermitian


def congruence(a,r):
    return a@r@adj(a)


def same_discrete_mixture():
    # The success term contains a small residual when many trials are used.
    # Check the interpolation algebra at moderate length with a non-small residual.
    for n in range(2,6):
        p=.14
        I=np.eye(2)
        orig=[I+.17*hermitian(matrix(2)) for _ in range(n)]
        fail=[a-p*I for a in orig]
        out=np.zeros_like(tensor(orig))
        for i in range(n):
            fac=fail.copy()
            fac[i]=p*I+fail[i]/n
            out+=tensor(fac)
        for count in range(2,n+1):
            for inds in combinations(range(n),count):
                out+=tensor(p*I if j in inds else fail[j] for j in range(n))
        check(out,tensor(orig))
    print("Positive regrouping of all-failure and singleton terms checked for four list lengths.")


def split():
    basis=[np.eye(2),np.diag([1.,-1.]),np.array([[0.,1.],[1.,0.]]),
           np.array([[0.,-1j],[1j,0.]])]
    n=4
    x=[.001*hermitian(matrix(n)) for _ in basis]
    alpha=.125
    target=np.eye(2*n)+sum(np.kron(a,b) for a,b in zip(basis,x))
    out=0.
    for i,h in enumerate(basis):
        for s in (1,-1):
            a=np.eye(2)+s*alpha*h
            b=np.eye(n)+s*4*x[i]/alpha
            if min(np.linalg.eigvalsh(b))<0:
                raise ArithmeticError("Nonpositive conditional factor.")
            out+=np.kron(a,b)/8
    check(out,target)
    print("Separation of one center factor via eight positive products checked.")


def rapid():
    # Quadrature is used only in this small matrix test.
    t,w=np.polynomial.legendre.leggauss(240)
    t=t*6; w=w*6
    mu0=np.exp(-1.)
    p=lambda y: 1+np.sum(w*np.exp(-np.cosh(t))*np.expm1(1j*t*y)/(1j*t))/(pi*mu0)
    h=lambda y: np.sum(w*np.exp(-np.cosh(t-.5j))*np.exp(1j*t*y)/(.5+1j*t))/(pi*mu0)
    n=5
    vals=np.array([-2.,-.3,.1,1.1,2.2])
    root=np.diag(np.exp(-vals/2))
    P=np.array([[p(a-b) for b in vals] for a in vals])
    H=np.array([[h(a-b) for b in vals] for a in vals])
    check(P+adj(P),2*np.ones((n,n)))
    check(H,np.exp((-vals[:,None]+vals[None,:])/2)*P,1.e-9)
    v=.043*hermitian(matrix(n))
    old=congruence(root,np.eye(n)+v)
    out=0.
    for j in range(5):
        x=P*v
        y=H*v
        check(root@x,y@root,1e-10)
        check(x+adj(x),2*v)
        v=-x@adj(x)
        out+=congruence(np.eye(n)+y,root@root)/2**(j+1)
    last=root@positive_power(np.eye(n)+v,.5)@np.linalg.inv(root)
    out+=congruence(last,root@root)/2**5
    check(out,old,1.e-10)
    print("Shifted multiplier and five exact quadratic positive splittings checked.")


def interpolation():
    for d in (2,5,16,64):
        l=4*d+1
        r=d/1.4
        t=2*pi*np.arange(l)/l
        v=pi/2+1j*np.arcsinh(1./r)
        def f(a):
            e=np.outer(np.arange(a),1j*(v-t))
            return np.exp(e).sum(axis=0)*np.exp(-e).sum(axis=0)/a
        z=(2*f(2*d)-f(d))/l
        for a in range(-d,d+1):
            check(z@np.exp(1j*a*t),np.exp(1j*a*v))
        if np.abs(z).sum()>3*np.exp(4*d/r):
            raise ArithmeticError("Filtered interpolation exceeds scale.")
    print("Precision-independent filtered interpolation checked through degree 64.")


def omitted_output():
    # An entangled cone followed by a gate that misses the selected center.
    n=4
    v=vector(2*n)
    later=polar(matrix(n))[0]+.043*matrix(n)
    left=np.kron(np.eye(2),later)@v
    y=left.reshape(2,n)
    target=y.T@y.conj()
    w=v.reshape(2,n)
    _,u=np.linalg.eigh(w@adj(w))
    b=u@np.array([[1.,1.],[1.,-1.]])/np.sqrt(2)
    outputs=[]
    for k in range(2):
        v0=adj(b[:,k])@w
        check(np.linalg.norm(v0),1./np.sqrt(2))
        outputs.append(later@v0)
    check(sum(np.outer(a,a.conj()) for a in outputs),target)
    print("Deleting a selected output on the input side of the later gates checked.")


if __name__=="__main__":
    for f in (same_discrete_mixture,split,rapid,interpolation,omitted_output):
        f()
