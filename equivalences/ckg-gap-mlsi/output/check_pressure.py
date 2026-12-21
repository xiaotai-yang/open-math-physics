"""Small full-enumeration checks for the pressure and field comparisons.

A slice variable takes values in {-1,1}. The number of time slices is
small enough to enumerate all paths without any random sampling.
"""
import numpy as np
from scipy.special import softmax
from itertools import product


def allsigns(k):
    return 2.*((np.arange(1<<k)[:,None]>>np.arange(k))%2)-1


def chain_checks():
    r=allsigns(18).reshape(-1,6,3)
    av=r.mean(2)
    J=np.array([1.2,.49,1.1,.63,.88])
    K=np.array([.65,1.31,.75,.5,.9,1.1])
    h=np.array([0.,.2,.37,0.,.17,.28])
    static=((r*np.roll(r,-1,2)).sum(2)@K+(r[:,1:]*r[:,:-1]).mean(2)@J)
    outer=.9*av[:,0]+1.12*av[:,-1]
    field=av@h
    U=r[:,1:5].reshape(-1,12)
    code=(((U+1)/2)@(2.**np.arange(12))).astype(int)
    shift=av[:,2:4]@h[2:4]
    s=.53
    p=lambda sign,t: softmax(static+sign*outer+s*field+(t-s)*shift)
    restrict=lambda x: np.bincount(code,weights=x,minlength=4096)
    def full(sign,t):
        return softmax(static+sign*outer+t*field)
    R=np.log(restrict(p(1,s))/restrict(p(-1,s)))
    Rtab=R.reshape(8,64,8)
    osc=np.ptp(Rtab,axis=1).max()
    assert osc<1.e-10
    def D(t):
        a=restrict(p(1,t))
        b=restrict(p(-1,t))
        return a@np.log(a/b)
    dt=1.e-5
    max_error=0.
    for t in [.6,.72,.86,.98]:
        a,b=p(1,t),p(-1,t)
        cov=(a*(R[code]-a@R[code]))@shift
        derivative=cov-(a-b)@shift
        numeric=(D(t+dt)-D(t-dt))/(2*dt)
        max_error=max(max_error,abs(derivative-numeric))
        assert np.min((full(-1,t)-b)@av)>-1.e-10
        assert np.min((full(1,t)-a)@av)>-1.e-10
        assert np.min((a-b)@av)>-1.e-10
    assert max_error < 2.e-8
    print("boundary leverage variation %.3g, pressure derivative error %.3g"%(osc,max_error))


def column_checks():
    rng=np.random.default_rng(198)
    err=0.
    for n in [4,7,10]:
        z=allsigns(n)
        for b in [.12,1.,5.]:
            fields=rng.uniform(-1.,1.,n)*4/n
            step=np.array([[np.cosh(b/n),np.sinh(b/n)],
                           [np.sinh(b/n),np.cosh(b/n)]])
            matrices=[np.diag(np.exp(f*np.array([-1.,1.])))@step for f in fields]
            def arc(seq):
                A=np.eye(2)
                for m in seq:
                    A=A@m
                return A
            p=softmax(z@fields+.5*np.log(1/np.tanh(b/n))*(z*np.roll(z,-1,1)).sum(1))
            for k in range(n):
                A=arc(matrices[:k])*arc(matrices[k:]).T
                assert np.linalg.det(A)>1-1.e-8
                c=p@(z[:,0]*z[:,k])-(p@z[:,0])*(p@z[:,k])
                err=max(err,abs(c-4*np.linalg.det(A)/np.sum(A)**2))
    assert err<1.e-10
    print("two-arc covariance identity error %.3g"%err)


if __name__=="__main__":
    chain_checks()
    column_checks()
