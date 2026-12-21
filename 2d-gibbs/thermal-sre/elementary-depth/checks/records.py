"""Finite tests for the record and factorization arguments.

Uses small artificial matrices. The finite LP check is a minimax identity over
a chosen finite list of laws, not a separability test for quantum states.
"""
import itertools
import numpy as np
from collections import defaultdict
from scipy.linalg import expm
from scipy.optimize import linprog
from thermal import norm,adj,kron,rand_h
from ports import rand_u,hermfun

def envelope(p,laws,B):
    # Maximize a sum of overlaps over the convex hull.
    # Variables are the mixing probabilities and sub-probabilities on B.
    p=p[B]
    laws=laws[:,B]
    k,d=laws.shape
    A=np.block([[np.zeros((d,k)),np.eye(d)],[-laws.T,np.eye(d)]])
    upper=linprog(np.r_[np.zeros(k),-np.ones(d)],A_ub=A,b_ub=np.r_[p,np.zeros(d)],
                  A_eq=np.r_[np.ones(k),np.zeros(d)][None,:],b_eq=[1.],method="highs")
    # Dual: minimize p*u+t, with laws*(1-u) <= t.
    lower=linprog(np.r_[p,1.],A_ub=np.c_[-laws,-np.ones(k)],b_ub=-laws.sum(axis=1),
                  bounds=[(0.,1.)]*d+[(0.,None)],method="highs")
    assert upper.success and lower.success
    keep=lower.x[:-1]<=.5
    return -upper.fun,lower.fun,max(p[~keep].sum(),np.max(laws[:,keep].sum(axis=1)))

def check(seed=91):
    rng=np.random.default_rng(seed)
    res=defaultdict(list)
    def test(k,x,tol=4e-9):
        z=float(np.max(np.abs(x)))
        assert z<=tol,(k,z)
        res[k].append(z)
    def rho(d):
        m=expm(rand_h(d,rng))
        return m/np.trace(m)
    def project(v):return np.outer(v,v.conj())
    def product():return kron(expm(rand_h(2,rng)),expm(rand_h(2,rng)))
    def cost(D,Q,U,V):
        return sum(norm(hermfun(adj(u)@D@u,.5))*
                   np.sqrt(np.trace(v@Q@adj(v)).real) for u,v in zip(U,V))/np.sqrt(np.trace(D@Q).real)
    for trial in range(24):
        p=rng.dirichlet(np.ones(21))
        laws=rng.dirichlet(np.ones(21),11)
        B=np.flatnonzero(rng.random(21)<.63)
        assert len(B)
        u,v,r=envelope(p,laws,B)
        test("overlap minimax",u-v)
        test("rounded event bound",max(0.,r-2*v))
        # Binary formula, independent priors then balanced inner variable.
        p,q=rng.dirichlet(np.ones(9),2)
        joint=np.array([p,q])[:,:,None]*rng.dirichlet([.6,.7],(2,9))*.5
        defect=0;formula=0;over=0
        for i in range(9):
            M=joint[:,i,:]
            defect+=abs(M-np.outer(M.sum(axis=1),M.sum(axis=0))/M.sum()).sum()
            a,b=(M/M.sum(axis=1,keepdims=True))@np.array([1.,-1.])
            formula+=p[i]*q[i]/(p[i]+q[i])*abs(a-b)
            over+=min(p[i],q[i])*abs(a-b)
        test("binary conditional defect formula",defect-formula)
        test("overlap estimate",max(0.,over-2*defect))
        # A pair of positive tests with a block-positive difference.
        P=project(np.array([1.,0.,0.,1.])/np.sqrt(2))
        Zplus=np.eye(4)
        Zminus=2*P
        Z=Zplus+Zminus
        K=[kron(rand_u(2,rng)@rho(2),rand_u(2,rng)@rho(2)) for _ in range(5)]
        Q=rho(4)
        D=sum(adj(k)@Z@k for k in K)
        T=sum(adj(k)@Z@k for k in K[:2])
        X=product()
        for k in K:
            w=np.trace(X@adj(k)@(Zplus-Zminus)@k)
            test("positivity for each product output",max(0.,-w.real))
        test("record probability",
            np.trace(T@Q)/np.trace(D@Q)-
            sum(np.trace(Z@k@Q@adj(k)) for k in K[:2])/sum(np.trace(Z@k@Q@adj(k)) for k in K))
        # Move a physical operation through the unfiltered amplitude. F is singular.
        L=rand_u(4,rng)@expm(rand_h(4,rng))
        F=project(rand_u(4,rng)[:,0])
        A=rand_h(4,rng)
        B=rand_h(4,rng)
        test("physical to copy, singular first record",
             (kron(A,B)@(L@F).ravel()).reshape(4,4)-L@np.linalg.solve(L,A@L)@F@B.T)
        # A filter on the output of a product of Choi maps.
        C=[rho(4),rho(4)]
        def apply(X):
            return np.einsum("aibj,ckdl,ikjl->acbd",*[c.reshape((2,)*4) for c in C],
                             X.reshape((2,)*4)).reshape(4,4)
        jointmap=kron(*C).reshape((2,)*8).transpose(0,2,1,3,4,6,5,7).reshape(16,16)
        exact=np.trace((kron(np.eye(4),Q.T)@jointmap).reshape((4,)*4),axis1=1,axis2=3)
        test("separate Choi contractions",apply(Q)-exact)
        # Explicit four sectors. No significant-figure loss from taking
        # an eigenvalue square root at the zero eigenvalues.
        d=np.exp(rng.uniform(-4,4,4))
        D=np.diag(d)
        s=np.eye(4)
        U=[project(v)/np.sqrt(x) for v,x in zip(s,d)]
        V=[project(v)*np.sqrt(x) for v,x in zip(s,d)]
        base=np.sqrt(d*Q.diagonal().real).sum()/np.sqrt(np.trace(D@Q).real)
        test("identity resolution",sum(u@v for u,v in zip(U,V))-s)
        test("sector upper bound",max(0.,base**2-4))
        P=product()
        Pi=np.linalg.inv(P)
        d2,q2=adj(P)@D@P,Pi@Q@adj(Pi)
        # Compute spectral norms without a fractional matrix power for singular entries.
        actual=sum(np.sqrt(norm(adj(Pi@u)@d2@(Pi@u))*np.trace(v@P@q2@adj(v@P)).real)
                   for u,v in zip(U,V))/np.sqrt(np.trace(d2@q2).real)
        test("congruence of both factors",actual-base)
        D=product()
        test("one product factor",cost(D,Q,[hermfun(D,-.5)],[hermfun(D,.5)])-1.)
        # Positive T <= D with a product smallness certificate via a Bell projector.
        # Take Q to be a faithful convex combination of product states.
        W=hermfun(D,.5)
        T=W@project(np.array([1.,0.,0.,1.])/np.sqrt(2))@W
        R=sum(product() for _ in range(3))
        test("product bound on positive event",max(0.,np.trace(T@R).real/np.trace(D@R).real-.5))
    # A single product upper bound has exponentially larger cost for these four sectors.
    x=2.**-24
    Q=np.diag([1,x,x,1])
    D=np.diag([x,1,1,x])
    bad=np.trace(Q)/np.trace(D@Q)
    good=np.sqrt(np.diag(Q)*np.diag(D)).sum()**2/np.trace(D@Q)
    assert bad>1/(2*x) and good==4
    return res,bad,good

if __name__=="__main__":
    r,b,g=check()
    for k,v in r.items():print(f"{k:<41s} n={len(v):4d} max={max(v):.4g}")
    print("Total",sum(len(v) for v in r.values()))
    print("Identity squared cost",b)
    print("Four sectors squared cost",g)
