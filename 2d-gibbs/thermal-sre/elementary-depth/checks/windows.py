"""Checks of the window gap, work projection, and Gibbs probabilities."""
import numpy as np
from scipy.linalg import eigvalsh, expm
from itertools import product
from collections import defaultdict
from thermal import kron, adj, norm, rand_h, propagate, rapid
from ports import rand_u, embed, unit

def gap(X,tol=1e-9):
    vals=eigvalsh((X+adj(X))/2)
    assert vals.min()>-tol
    return vals[vals>tol][0]

def checks(seed=5186):
    rng=np.random.default_rng(seed)
    out=defaultdict(list)
    def check(k,e,tol=2e-9):
        z=float(np.max(abs(e)))
        out[k].append(z)
        assert z<tol,(k,z)
    # The implementation is deliberately unrelated on the dirty-work space.
    wrong=[]
    for _ in range(5):
        d=4
        U=rand_u(d,rng)
        other=rand_u(d,rng)
        P=np.diag([1.,0.])
        B=np.eye(2)-P
        ip=np.diag([1.,1.,0.,0.])
        ideal=kron(U,np.eye(2))
        physical=kron(U,P)+kron(other,B)
        Q=kron(ip,P)
        a=physical@Q@adj(physical)
        b=ideal@Q@adj(ideal)
        check("projector includes borrowed sites",a-b)
        V=rand_u(8,rng)
        x=V[:,0]
        z=np.exp(1j*rng.normal())
        w=V@(np.eye(8)+(z-1)*a)@adj(V)
        check("phase on arbitrary input",w@x-V@(np.eye(8)+(z-1)*b)@adj(V)@x)
        bad=kron(ip,np.eye(2))
        wrong.append(norm(physical@bad@adj(physical)-ideal@bad@adj(ideal)))
        assert wrong[-1]>.01
    # Common local null spaces remain the same size under a filtered similarity.
    for _ in range(5):
        n=4
        I=np.eye(16)
        G=embed(expm(rand_h(4,rng)*.36),(1,2),n)@kron(expm(rand_h(4,rng)*.27),expm(rand_h(4,rng)*.23))
        T=embed(expm(rand_h(4,rng)*.43),(2,3),n)
        Pj=[]
        for j in range(n):
            v=rand_u(2,rng)[:,0]
            Pj.append(I-embed(np.outer(v,v.conj()),(j,),n))
        def local(B,A):
            q=[B@Pj[k]@np.linalg.inv(B) for k in A]
            return sum(adj(x)@x for x in q)
        for sub in ([0],[0,1],[1,2,3],[0,1,2,3]):
            h=local(G,sub)
            hp=local(T@G,sub)
            check("kernel under similarity",np.count_nonzero(eigvalsh(hp)<1e-10)-2**(n-len(sub)))
            assert gap(hp)>=gap(h)/np.linalg.cond(T)**2-1e-10
        # Right Gram against the full transformed input, not the stale law.
        h0=kron(rand_h(2,rng),np.eye(4))+kron(np.eye(2),rand_h(2,rng),np.eye(2))
        w0=kron(rand_h(4,rng)*.54,np.eye(2))
        w1=kron(np.eye(2),rand_h(4,rng)*.45)
        _,v0=propagate(h0,w0,rapid)
        _,v1=propagate(h0+w0,w1,rapid)
        full=expm(-h0-w0-w1)
        check("right Gram after release",adj(v1)@adj(v0)@expm(-h0)@v0@v1-full)
        d,q=np.linalg.eigh(h0)
        vec=adj(v1)@adj(v0)@q
        norms=np.linalg.norm(vec,axis=0)
        weights=np.exp(-d)*norms**2
        normalized=vec/norms
        check("correct final law",(normalized*(weights/weights.sum()))@adj(normalized)-full/np.trace(full))
    # Dynamic comparison, two overlapping colors on three spins.
    for _ in range(5):
        h1=kron(rand_h(4,rng),np.eye(2))
        h2=kron(np.eye(2),rand_h(4,rng))
        x=expm(-.24j*h1)
        y=expm(-.24j*h2)
        k=h1+x@h2@adj(x)
        B=x@y
        dt=1e-5
        def u(t): return expm(-1j*t*h1)@expm(-1j*t*h2)
        diff=(u(.24+dt)-u(.24-dt))/(2*dt)
        check("left generator of product",1j*diff@adj(B)-k)
        def z(t): return adj(u(t))@expm(-1j*t*(h1+h2))
        zp=(z(.24+dt)-z(.24-dt))/(2*dt)
        check("remaining evolution",1j*zp-adj(B)@(h1+h2-k)@B@z(.24))
    return out,min(wrong)

def tiny_ising():
    # A simple 2x2 plaquette, single-site labels. Unit norm oblique terms.
    I=np.eye(16)
    bits=np.asarray(list(product([1,-1],repeat=4)))
    edges=[(0,1),(2,3),(0,2),(1,3)]
    energy=sum(bits[:,i]*bits[:,j] for i,j in edges)
    rows=[]
    for k in (0.,.4,.8,1.2,1.6,2.):
        g=np.diag(np.exp(.5*k*energy))
        values=[]
        for b in [np.array([1.,0.]),np.ones(2)/np.sqrt(2)]:
            h=np.zeros((16,16))
            for j in range(4):
                q=g@(I-embed(np.outer(b,b),(j,),4))@np.linalg.inv(g)
                h+=q.T@q
            values.append(gap(h,1e-10))
        rows.append((k,*values))
    return rows
if __name__=="__main__":
    r,z=checks()
    print("Minimum discrepancy without workspace in projector",z)
    for k,v in r.items():
        print(f"{k:<39s} n={len(v):2d} max={max(v):.3g}")
    print("Total",sum(len(v) for v in r.values()))
    print("2 x 2 Ising test, unscaled auxiliary gap in Z and X bases")
    for d,a,b in tiny_ising(): print(f"{d:.1f} {a:.6g} {b:.6g}")
