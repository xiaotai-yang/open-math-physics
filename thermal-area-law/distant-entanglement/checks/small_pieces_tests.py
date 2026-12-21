"""Tests for the two-sided comparison and the transposition accounting."""
import numpy as np
from collections import defaultdict

rng=np.random.default_rng(11328)
errors=defaultdict(list)
def record(name,diff,tol=2.e-10):
    err=float(np.max(np.abs(diff)))
    assert err<tol,(name,err)
    errors[name].append(err)

def rand(n,k=None):
    return rng.normal(size=(n,k or n))+1j*rng.normal(size=(n,k or n))
def herm(n):
    H=rand(n)
    H+=H.conj().T
    return H/np.linalg.norm(H,2)
def power(X,e):
    a,u=np.linalg.eigh(X)
    return (u*(a**e))@u.conj().T
def unitary(n):return np.linalg.qr(rand(n))[0]
def kernel():
    t,w=np.polynomial.legendre.leggauss(240)
    t=6*t
    w=w*np.exp(-np.cosh(t))
    w/=sum(w)
    for dim in (4,8,12):
        H=herm(dim)
        P=herm(dim)
        e,U=np.linalg.eigh(H)
        y=e[:,None]-e[None,:]
        ft=sum(a*np.cos(x*y) for x,a in zip(t,w))
        diag=np.eye(dim,dtype=bool)
        dy=np.where(diag,1.,y)
        a=np.where(diag,0.,(1.-ft)/dy)
        b=np.where(diag,-.5,(1.-np.exp(y*.5)*ft)/dy)
        V=U.conj().T@P@U
        for j,m in enumerate((a,b)):
            I=np.zeros_like(H)
            for x,ww in zip(t,w):
                z=np.where(diag,x,np.expm1(1j*x*y)/(1j*dy))
                I+=-1j*ww*np.exp(np.cosh(x)-np.cosh(x+.5j*j))*z
            record("shifted Fourier kernel",I-m)
        G=U@(a*V)@U.conj().T
        F=U@(b*V)@U.conj().T
        root=lambda x:(lambda q,u:(u*np.exp(-q/2))@u.conj().T)(*np.linalg.eigh(H+x*P))
        S=root(0)
        d=.001
        deriv=(root(-2*d)-8*root(-d)+8*root(d)-root(2*d))/(12*d)
        record("Gibbs root derivative",deriv+G@S-S@F)
        LC=-np.kron(G,np.eye(dim))+np.kron(np.eye(dim),F.T)
        record("right transpose ordering",deriv.ravel()-LC@S.ravel())
        record("anti-Hermitian generator",G+G.conj().T)

def mirror():
    for d,r in [(4,2),(4,3),(8,3)]:
        S=herm(d)+2*np.eye(d)
        S/=np.linalg.norm(S)
        B=rand(r,r+2)
        B/=np.linalg.norm(B)
        V=herm(d*(r+2))+2*np.eye(d*(r+2))
        out=np.kron(S,B)@V
        chi=np.kron(S@S,B@B.conj().T)
        z=power(B@B.conj().T,-.5)@B
        W0=np.kron(np.eye(d),z)@V
        N=W0@W0.conj().T
        om=out@out.conj().T
        record("coisometric input",z@z.conj().T-np.eye(r))
        record("mirror input contraction",om-power(chi,.5)@N@power(chi,.5))
        R=power(om,-.5)@power(chi,.5)@power(N,.5)
        O=unitary(d*r)
        for t in (-.8,0.,1.3):
            for sign in (-1,1):
                x=t+.5j*sign
                L=power(om,-1j*x)@power(chi,1j*x)
                T=power(om,-1j*t)@R@power(N,.5*sign)@power(chi,1j*t)
                record("mirror polar edge",L@O@np.linalg.inv(L)-T@O@np.linalg.inv(T))

def words():
    # First qubit is the untouched output of a non-TP measure-prepare map.
    # Second is the touched output, last two are retained by the reference.
    def pt(X,sites):
        perm=np.arange(8)
        for i in sites:perm[i],perm[i+4]=perm[i+4],perm[i]
        return X.reshape([2]*8).transpose(perm).reshape(16,16)
    for _ in range(10):
        v=rand(16,1)
        Y=v@v.conj().T
        U=unitary(2)
        X=np.zeros_like(Y)
        for j in range(2):
            K=np.kron(np.outer(unitary(2)[:,0],U[j])*rng.random(),np.eye(8))
            X+=K@Y@K.conj().T
        X/=np.trace(X)
        A=pt(X,[0])
        assert np.linalg.eigvalsh(A)[0]>-1.e-12
        record('untouched trace norm',np.linalg.norm(A,'nuc')-1)
        cost=1
        for k in range(4):
            Z=np.kron(np.eye(2),rand(8)/10)
            X=Z@X+X@Z.conj().T
            A=Z@A+A@Z.conj().T
            cost*=2*np.linalg.norm(Z,2)
            record("commuting the untouched transpose",A-pt(X,[0]))
            assert np.linalg.norm(pt(X,[0,1]),'nuc')<=2*cost+1.e-13

if __name__=='__main__':
    kernel()
    mirror()
    words()
    for k,v in errors.items():
        print(k,len(v),"max error",format(max(v),".3g"))
