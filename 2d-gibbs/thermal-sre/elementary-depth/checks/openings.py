"""Local algebra of a disk replacement and reinsertion of the discarded input.

The large-dimensional concentration in the draft is independent of this test.
"""
from collections import defaultdict
from itertools import product
import numpy as np
from scipy.linalg import expm
from thermal import rand_h,kron,adj,norm
from ports import rand_u,unit,hermfun

def tests(seed=7472):
    rng=np.random.default_rng(seed)
    results=defaultdict(list)
    def test(tag,x,tol=2.e-9):
        err=float(np.max(abs(x)))
        results[tag].append(err)
        assert err<tol,(tag,err)
    for _ in range(24):
        exterior=expm(rand_h(4,rng)*.41)
        interior=expm(rand_h(2,rng)*.8)
        G=expm(.31*rand_h(8,rng))@rand_u(8,rng)
        normalized=interior/np.linalg.norm(interior)
        full=kron(exterior,normalized)
        Q=np.trace((kron(np.eye(4),adj(normalized)@normalized)@G@adj(G)).reshape(
            4,2,4,2),axis1=1,axis2=3)
        exact=full@G
        test("temporary disk trace",exterior@Q@adj(exterior)-
             np.trace((exact@adj(exact)).reshape(4,2,4,2),axis1=1,axis2=3))
        S=kron(hermfun(Q,.5),np.eye(2))
        D=rand_u(8,rng)@expm(.003*rand_h(8,rng))
        T=full@G@D@np.linalg.inv(full@S)
        sigma=S@np.linalg.inv(D)@adj(np.linalg.inv(D))@S
        test("copy-corrected full state",T@full@sigma@adj(full)@adj(T)-exact@adj(exact))
        dist=norm(adj(D)@D-np.eye(8))
        test("relative correction near identity",
             max(0,norm(np.linalg.inv(S)@sigma@np.linalg.inv(S)-np.eye(8))-dist/(1-dist)))
        # Input dimension 2, discard dimension 2, output dimension 12, environment dimension 6.
        # Product the discard with an entangled reference to test *all* coherences.
        j,d,m,t=2,2,12,6
        V=rand_u(m*t,rng)[:,:j].reshape(m,t,j)
        kraus=[kron(V[:,i,:],np.eye(d)[l:l+1]) for i,l in product(range(t),range(d))]
        rho=unit(rand_u(2*j*d,rng)[:,0])
        rho=np.outer(rho,rho.conj())
        ref=np.trace(rho.reshape(2*j,d,2*j,d),axis1=1,axis2=3)
        joint=sum(kron(np.eye(2),V[:,i,:])@ref@adj(kron(np.eye(2),V[:,i,:])) for i in range(t))
        choi=sum(np.outer(k.ravel(),k.ravel().conj()) for k in kraus)/(j*d)
        test("input marginal of Choi",np.trace(choi.reshape(m,j*d,m,j*d),axis1=0,axis2=2)-np.eye(j*d)/(j*d))
        u=rand_u(len(kraus),rng)
        mixed=[sum(w*k for w,k in zip(row,kraus)) for row in u]
        test("Kraus mixing",sum(adj(k)@k for k in mixed)-np.eye(j*d))
        pred=sum(kron(np.eye(2),k)@rho@adj(kron(np.eye(2),k)) for k in mixed)
        test("pocket plus discarded disk",pred-joint)
        for k in mixed:
            a=hermfun(adj(k)@k,.5)
            b=k@np.linalg.inv(a)
            test("polar column",b@a-k)
            test("output isometry",adj(b)@b-np.eye(j*d))
        # A simple classical subexperiment with conditional reset factors.
        # Each outcome has a designated distribution plus a small prior-dependent change.
        p=1e-3; delta=1e-7
        F=np.array([p,.23,.51,1.])
        nu=rng.dirichlet(np.ones(4),6)
        q=rng.dirichlet(np.ones(6),4)
        noise=rng.dirichlet(np.ones(4),(4,6))
        obs=q*np.sum(((1-delta)*nu[None]+delta*noise)*F,axis=-1)
        approx=obs@(1/(nu@F))
        test("common reweighting bound",max(0,norm(approx-1)-4*delta/p))
    return results

def count_check():
    # Exact orders of growth in a sample range. This is separate from the analytic proof.
    n=0; mx=0
    for b in [3,4,5,6,8,12,20,32,48,64,96,128]:
        for alpha in [10,13,17]:
            # The radix two here is for testing ratios without huge floating-point exponents.
            k=2**b;w=2*b
            r=b**3*k
            m=2**(alpha*b)
            u=b**4*2**((alpha-2)*b)
            N=b**5*k
            # Record only scales where the asymptotic separations have begun.
            if 1000*N*u<m and r//k>100*w:
                n+=1
                assert m//k>1000*u
                assert k*k>2**b
                mx=max(mx,b)
    return n,mx

if __name__=="__main__":
    r=tests()
    for key,v in r.items():print(f"{key:<38s} n={len(v):4d} max={max(v):.3g}")
    print("Total",sum(len(v) for v in r.values()))
    print("Toy scales with both clearances, largest exponent",count_check())
