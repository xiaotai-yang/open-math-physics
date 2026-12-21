"""Balanced insertion, reflected orientation and transfer through protected cuts."""
import numpy as np
from scipy.linalg import expm
from collections import defaultdict
from ports import unit, rand_u, embed
from thermal import kron, adj, norm, rand_h

def mark_checks(seed=311):
    rng=np.random.default_rng(seed)
    results=defaultdict(list)
    def check(k,e,tol=3e-9):
        z=float(np.max(np.abs(e)))
        results[k].append(z)
        assert z<tol,(k,z)
    for j in range(10):
        matrices=[expm(rand_h(4,rng)*.6)@rand_u(4,rng) for i in range(2)]
        v=kron(*matrices)
        n=len(v)
        I=np.eye(n)
        W=v@adj(v)
        eig,Q=np.linalg.eigh(W)
        A=(Q*np.sqrt(eig))@adj(Q)
        y=np.linalg.solve(A,v)
        check("polar of node product",y@adj(y)-I)
        u=rand_u(n,rng)
        x=y@(u+adj(u))@adj(y)*.5
        h=np.log(eig)
        t=.007
        diff=h[:,None]-h[None,:]
        d=Q@((1/np.cosh(diff/2))*(adj(Q)@x@Q))@adj(Q)
        p=Q@((1-np.tanh(diff/2))*(adj(Q)@x@Q))@adj(Q)
        check("logistic similarity",A@p-d@A)
        check("Hermitian part of P",p+adj(p)-2*x)
        E0=.5*(I+t*p)@adj(I+t*p)
        E1=.5*(I-t*t*p@adj(p))
        check("residual identity",E0+E1-I-t*x)
        assert np.linalg.eigvalsh(E1)[0]>.49
        f=embed(expm(rand_h(4,rng)*.5)@rand_u(4,rng),(1,2),4)
        d0=I+t*f@d@np.linalg.inv(f)
        sum2=.5*d0@f@W@adj(f)@adj(d0)+f@A@E1@A@adj(f)
        direct=f@v@(I+t*(u+adj(u))*.5)@adj(v)@adj(f)
        check("post-link positive decomposition",sum2-direct)
        # Swapping the left and right Gram factors should generally fail.
        wrong=.5*d0@f@W@adj(f)@adj(d0)+f@A@(.5*(I-t*t*adj(p)@p))@A@adj(f)
        assert norm(wrong-direct)>1e-7
        s=np.linspace(-14,14,701)
        kernel=1/np.cosh(np.pi*s)
        mat=adj(Q)@x@Q
        z=np.einsum("s,sij->ij",.04*kernel,np.exp(1j*s[:,None,None]*diff[None,:,:]))*mat
        check("Fourier unitary conjugation",d-Q@z@adj(Q))

        # A protected link on nodes 0,1 and a disjoint unprotected one on 2,3.
        g,h=expm(rand_h(4,rng)*.4),expm(rand_h(4,rng)*.4)
        sel=rand_u(4,rng)
        z=np.eye(4)+.08*(sel+adj(sel))
        source=v@kron(g,h)
        endpoint=source@kron(z,np.eye(4))@adj(source)
        phi=.06
        root,axis=np.linalg.eigh(h@adj(h)-phi*np.eye(4))
        b0=(axis*np.sqrt(root))@adj(axis)
        expanded=np.zeros_like(endpoint)
        for q in [b0,np.sqrt(phi)*np.eye(4)]:
            c=v@kron(g,q)@np.linalg.inv(v)
            expanded+=c@v@kron(z,np.eye(4))@adj(v)@adj(c)
        check("protected split",expanded-endpoint)
    return results

if __name__=='__main__':
    results=mark_checks()
    for k,v in results.items():
        print(f"{k:<40s} n={len(v):2d} max={max(v):.3g}")
    print("Total:",sum(len(v) for v in results.values()))
