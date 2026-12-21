"""Thermal commutator integrals and matching probabilities for finite matrices."""
import numpy as np
from math import pi

rng=np.random.default_rng(119382)
def unit(d):
    return np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
def tensor(*m):
    c=np.eye(1)
    for q in m: c=np.kron(c,q)
    return c

def test():
    grid,weights=np.polynomial.legendre.leggauss(260)
    grid=(grid+1)*6.
    weights*=6.
    t=np.concatenate((-grid,grid))
    wt=np.concatenate((weights,weights))
    err=[0.,0.,0.]
    for it in range(18):
        n=12
        u=unit(n)
        a=unit(2); c=unit(2)
        X=u.conj().T@tensor(a@np.diag([1.,-1.])@a.conj().T,np.eye(6))@u
        Y=u.conj().T@tensor(np.eye(6),c@np.diag([1.,-1.])@c.conj().T)@u
        p=np.exp(rng.uniform(-8.,0.,n)); p/=p.sum()
        delta=np.log(p)[:,None]-np.log(p)
        K=(p[:,None]-p)*X*Y.T
        def comm(t):
            return np.exp(1j*t[:,None]*delta.reshape(1,-1))@K.ravel()
        wy=.5*np.sum((np.sqrt(p)[:,None]-np.sqrt(p))**2*X*Y.T)
        integral=((comm(grid)-comm(-grid))@(weights/np.sinh(2*pi*grid)))/1j
        err[0]=max(err[0],abs(integral-wy))
        y=rng.uniform(-2.,2.)
        v=np.exp(1j*delta*y)
        dJ=1j*np.sum(delta*v*X*Y.T*np.sqrt(p[:,None]*p))
        integral=1j*pi/2*(comm(t+y)@(wt/np.cosh(pi*t)**2))
        err[1]=max(err[1],abs(integral-dJ))
        def skew(Z):
            return .5*np.sum((np.sqrt(p)[:,None]-np.sqrt(p))**2*abs(Z)**2)
        assert max(abs(comm(t))/(1+abs(t)))<=10*np.sqrt(skew(X)*skew(Y))+1e-11
        # The two rotated probabilities have the original marginals.
        P=[(np.eye(n)+s*X)/2 for s in (1,-1)]
        Q=[(np.eye(n)+s*Y)/2 for s in (1,-1)]
        R=np.array([[np.sum(v*P[i]*Q[j].T*np.sqrt(p[:,None]*p))
                     for j in range(2)] for i in range(2)])
        F=np.array([[np.sum(p[:,None]*P[i]*Q[j].T)
                     for j in range(2)] for i in range(2)])
        assert R.real.min()>-1e-10 and F.real.min()>-1e-10
        err[2]=max(err[2],abs(R.sum(axis=0)-F.sum(axis=0)).max(),
                   abs(R.sum(axis=1)-F.sum(axis=1)).max())
    assert max(err)<1.e-9
    print("18 thermal spectral and matched label tests")
    print(f"  Wigner-Yanase integral discrepancy {err[0]:.3g}")
    print(f"  shifted mirror derivative discrepancy {err[1]:.3g}")
    print(f"  marginal discrepancy {err[2]:.3g}")
if __name__=='__main__':
    test()
