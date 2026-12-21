"""Binary witness and inner-effect tests. All positive weights may be unnormalized."""
from thermal import kron,norm,adj,rand_h
from ports import unit,rand_u,hermfun
from collections import defaultdict
import numpy as np
from scipy.linalg import expm

def checks(seed=5297):
    rng=np.random.default_rng(seed)
    out=defaultdict(list)
    def test(tag,x,tol=1.e-9):
        err=float(np.max(np.abs(x)))
        out[tag].append(err); assert err<tol,(tag,err)
    for _ in range(32):
        T=(rng.standard_normal((4,12))+1j*rng.standard_normal((4,12)))/7
        W=T@adj(T)
        S=sum(kron(np.outer(a,a.conj()),np.outer(b,b.conj()))
              for a,b in [(rand_u(2,rng)[:,0],rand_u(2,rng)[:,0]) for _ in range(12)])
        d=hermfun(W,-.5)
        s=d@S@d
        s/=norm(s)
        S=hermfun(W,.5)@s@hermfun(W,.5)
        p=np.linalg.eigvalsh(s)[0]
        J=adj(T)@d
        F=J@s@adj(J)+np.eye(12)-J@adj(J)
        test("paired effect after contraction",T@F@adj(T)-S)
        test("isometry on the interface",adj(J)@J-np.eye(4))
        test("inner order bounds",max(np.max(np.linalg.eigvalsh(F))-1,p-np.min(np.linalg.eigvalsh(F)),0))
        # The observed outside effect is a transpose in the vectorization convention.
        A=expm(rand_h(4,rng))
        f0=kron(A,F.T)
        test("coefficient transpose",np.vdot(T.ravel(),f0@T.ravel())-np.trace(A@S))
    # Isotropic blocks for the full-rank flagged example in the manuscript.
    rare=[]
    for d in [2,3,4]:
        e=np.eye(d*d,dtype=complex)
        v=np.eye(d).ravel()/np.sqrt(d)
        proj=np.outer(v,v.conj())
        # Twirling |x> |bar x> gives the boundary of the separable isotropic cone.
        for mu in [1.e-1,1.e-3,1.e-5,1.e-7]:
            w0=1-mu+mu/d**2;w1=mu/d**2
            W=w0*proj+w1*(e-proj)
            pos=e-proj; neg=(d-1)*proj
            s=w1*((d+1)*proj+(e-proj))
            p=(d+1)*w1/w0
            test("separable-side check",np.trace(s@(pos-neg)))
            test("witness optimal ratio",np.trace(W@pos)/np.trace(W@neg)-p)
            test("isotropic sandwich",max(0,-np.linalg.eigvalsh(s-p*W)[0],-np.linalg.eigvalsh(W-s)[0]))
            err=(1-p)/(1+p)
            test("normalized binary gap",np.trace(W@(neg-pos))/np.trace(W@(neg+pos))-err)
            rare.append((d,mu,p,err))
    # The detector formula for a binary success test at each recorded outcome.
    for _ in range(512):
        n=8
        q=10.**(-rng.uniform(.1,5.))
        p=10**(-rng.uniform(4.,8.))
        pp=rng.uniform(.2,1,n)
        pm=np.clip(rng.uniform(.02,.99,n)*pp*q,p,1.)
        h1=rng.uniform(.1,1,n);h1/=sum(h1)
        h0=unit(np.sqrt(h1*pm/pp))**2
        ratio=max(h1*pm/(h0*pp))
        z=h0*ratio/(1+ratio);b=h1/(1+ratio)
        test("all inserted signs",max(0,np.max(b*pm-z*pp)))
        avg=z+b
        t=(z*pp+b*pm)/avg
        def rel(x,y):
            return x*np.log(x/y)+(1-x)*np.log((1-x)/(1-y))
        info=np.sum(z*rel(pp,t)+b*rel(pm,t))
        test("conditional information test",max(0,sum(b)-sum(z)-np.sqrt(2*max(info,0.)/p)))
        defect=sum(2*h0*h1/(h0+h1)*abs(pp-pm))
        test("two-prior test",max(0,p/(16*(p+defect))-min(1,ratio)))
    return out,rare

if __name__=="__main__":
    a,b=checks()
    for key,vals in a.items(): print(f"{key:<38s} n={len(vals):4d} max={max(vals):.3g}")
    print("Total",sum(len(v) for v in a.values()))
    print("Dimension, noise, optimal sandwich factor, distance")
    for d,x,p,c in b[::3]: print(f"{d}  {x:.0e}  {p:.7g}  {c:.9f}")
