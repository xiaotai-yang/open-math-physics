"""Small tests of the kernels and identities in entropy-flow.tex.

Finite floating-point consistency tests, with no claim on the asymptotic
row estimates. The dot over a symbol in the note is d/d log(beta).
"""
import numpy as np
from numpy.linalg import norm,eigh
from scipy.integrate import quad
from numpy.polynomial.hermite import hermgauss
from check_sector import dag,vec,kron

rng=np.random.default_rng(8701)
def mat(n):
    return rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))


def phi(x):
    return 1. if abs(x)<1e-13 else x/(-np.expm1(-x))


def theta(a,c,x,y):
    u=a+c
    w=1 if abs(u)<1e-12 else u/(2*np.sinh(u/2))
    if x*y==0:
        return 2*w*np.sign(abs(x)-abs(y))
    def der(z):
        if x*y>0:
            if abs(z)<1e-4:
                return z/3-z**3/90
            return 1/np.tanh(z/2)-z/(2*np.sinh(z/2)**2)
        return np.tanh(z/2)+z/(2*np.cosh(z/2)**2)
    return 2*w*quad(lambda t:der(np.log(abs(x/y))-a+t*u),0,1,
                    epsabs=1e-11,epsrel=1e-11)[0]


def sc(a,c,x,y):
    k=4*x*y*np.log(abs(x/y)) if x*y!=0 else 0.
    return k-2*(a-c)*x*y-2*phi(a+c)*(np.exp(-a)*x*x-np.exp(-c)*y*y)


def scalars():
    largest=0.
    for k in range(420):
        a,c,x,y = rng.normal(size=4)
        if k%3==1: x=0.
        if k%5==0: c=-a
        if k%31==0: y=0.
        exact=sc(a,c,x,y)
        pred=theta(a,c,x,y)*(np.exp(a/2)*y-np.exp(-a/2)*x)*(np.exp(c/2)*x-np.exp(-c/2)*y)
        largest=max(largest,abs(pred-exact))
        assert abs(pred-exact)<1.e-8
    return largest


def test(n):
    e=np.sort(rng.normal(size=n))
    psi=np.exp(-e/2)
    psi/=norm(psi)
    w=np.diag(psi)
    l=np.diag(2*np.log(psi))
    nu=e[:,None]-e[None,:]
    def rotate(v,X):
        return np.exp(-1j*nu*v)*X
    th=lambda A: np.exp(nu/2)*A
    probe=mat(n)
    Y=(probe+dag(probe))/2
    Y/=norm(Y)
    x,Q=eigh(Y)
    logY=(Q*(2*np.log(abs(x))))@dag(Q)
    def row(A):
        return A@Y-Y@th(A)
    M,N=mat(n),mat(n)
    delta=.01
    b=.71
    g=lambda A: np.exp(-delta*nu**2)*rotate(b,A)
    direct=row(g(dag(M)@N))
    ts,qs=hermgauss(92)
    approx=np.zeros_like(direct)
    for t,q in zip(ts,qs):
        v=b+2*np.sqrt(delta)*t
        shift=np.exp(1/(16*delta)+1j*(v-b)/(4*delta))
        term=dag(rotate(v,M))@row(rotate(v,N))
        term+=shift*row(rotate(v,dag(th(M))))@rotate(v,N)
        approx+=q*term/np.sqrt(np.pi)
    contour_err=norm(approx-direct)
    def dlog(A):
        r=np.log(psi)
        mask=~np.eye(n,dtype=bool)
        c=np.diag(1/psi)
        c[mask]=((r[:,None]-r[None,:])[mask]/
                  (psi[:,None]-psi[None,:])[mask])
        return A*c
    # Check the entropy derivative of a pair at random frequencies.
    err=0.
    for _ in range(13):
        i,j,k,r=rng.integers(n,size=4)
        nu1,nu2=nu[i,j],nu[k,r]
        V,W=np.zeros_like(Y),np.zeros_like(Y)
        V[i,j]=M[i,j]
        W[k,r]=N[k,r]
        B=th(V)
        C=dag(W)
        pair=lambda U:B@U@C-C@U@B
        lhs=np.trace(2*pair(Y)@Y@logY-pair(Y)@(Y@l+l@Y)-2*Y@Y@dlog(pair(w)))
        u=dag(Q)@row(V)@Q
        v=dag(Q)@row(W)@Q
        rhs=-np.exp((nu1-nu2)/4)*sum(
            theta(-nu1/2,nu2/2,x[a],x[d])*u[a,d]*v[a,d].conjugate()
            for a in range(n) for d in range(n))
        err=max(err,abs(lhs-rhs))
    return contour_err,err


if __name__=="__main__":
    print("Scalar kernel residual",scalars())
    e1,e2=np.max([test(n) for n in [2,3,4]*3],axis=0)
    print("Shifted column error",e1,"paired entropy error",e2)
    assert e1<1.e-8 and e2<1.e-8
