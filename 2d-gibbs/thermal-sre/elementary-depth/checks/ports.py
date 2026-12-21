"""Finite tests of the link, gap, mark and workspace estimates."""
import numpy as np
from scipy.linalg import expm
from itertools import product
from functools import reduce
from collections import defaultdict
from thermal import kron, norm, adj, rand_h

def rand_u(d,rng):
    return np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
def unit(v):
    return v/np.linalg.norm(v)

def hermfun(H, power):
    d,q=np.linalg.eigh(H)
    assert d.min()>0
    return (q*d**power)@adj(q)

def gramchain(gs,xs):
    # contraction of link Gram tensors. The outputs are ordered left, right.
    t=gs[0].reshape(2,2,2,2)
    for g,x in zip(gs[1:],xs):
        x=x.reshape(2,2)
        t=np.einsum('abcd,bf,dh,fghj->agcj',t,x.conj(),x,g.reshape(2,2,2,2),optimize=True)
    return t.reshape(4,4)

def terminal(W):
    x=W[::2,::2]
    y=W[:2,:2]/W[0,0]
    d=kron(hermfun(x,.5),hermfun(y,.5))
    b=hermfun(np.linalg.inv(d)@W@np.linalg.inv(d),.5)
    return d,b

def embed(mat,loc,n):
    # qubit permutation into the chosen data coordinates
    loc=list(loc)
    order=np.argsort(loc+[x for x in range(n) if x not in loc])
    return kron(mat,np.eye(2**(n-len(loc)))).reshape((2,)*(2*n)).transpose(list(order)+list(order+n)).reshape(2**n,2**n)

def grid_parent(rng,eps):
    # Triangle of 3 vertices. Two independent ports per vertex.
    n=6
    psi=[rand_u(4,rng)[:,0] for _ in range(3)]
    q=[embed(np.eye(4)-np.outer(x,x.conj()),(2*i,2*i+1),n) for i,x in enumerate(psi)]
    c=[embed(eps*rand_h(4,rng),(2*i+1,(2*i+2)%6),n) for i in range(3)]
    I=np.eye(2**n)
    def calc(t):
        B=reduce(np.matmul,[I+t*x for x in c])
        Z=[B@p@np.linalg.inv(B) for p in q]
        H=sum(adj(x)@x for x in Z)
        return unit(B@kron(*psi)),H
    t=.4
    psi0,H=calc(t)
    p=np.outer(psi0,psi0.conj())
    w,v=np.linalg.eigh(H)
    assert w[1]>.5
    dt=1e-5
    psi1,h1=calc(t+dt)
    psi2,h2=calc(t-dt)
    dh=(h1-h2)/(2*dt)
    dpsi=(I-p)@(psi1-psi2)/(2*dt)
    x=w[:,None]-w[None,:]
    y=np.where(abs(x)<1e-12,1,x)
    g=-(v@((1-np.exp(-(18*x)**2))/y*(adj(v)@dh@v))@adj(v))
    return norm(H@psi0),norm(g@psi0-dpsi),w[1]

def checks(seed=2617):
    rng=np.random.default_rng(seed)
    results=defaultdict(list)
    def check(k,e,tol=1e-9):
        z=float(np.max(abs(e)))
        results[k].append(z)
        assert z<tol,(k,z)
    gaps=[]
    for i in range(8):
        n=4
        link=[rand_u(4,rng)@np.diag([1,.87,.74,.6])@rand_u(4,rng) for i in range(n)]
        gs=[adj(u)@u for u in link]
        xs=[rand_u(4,rng)[:,0] for j in range(n-1)]
        W=gramchain(gs,xs)
        P=kron(np.eye(2),kron(*xs)[:,None],np.eye(2))
        T=kron(*link)@P
        check("Gram with complex vertex amplitudes",W-adj(T)@T)
        d,b=terminal(W)
        j=T@np.linalg.inv(d)@np.linalg.inv(b)
        check("isometry",adj(j)@j-np.eye(4))
        check("factorization",T-j@b@d)
        gs[1]=kron(np.eye(2)+.1*rand_h(2,rng),np.eye(2)-.3*rand_h(2,rng))
        _,split=terminal(gramchain(gs,xs))
        check("one exactly split link",split-np.eye(4))
        h,t,g=grid_parent(rng,.025)
        check("common parent null vector",h)
        check("generator tangent",t)
        gaps.append(g)
    # biased classical transfer with aligned interior vectors retains a signal
    lam=.17
    g=np.diag([1,lam,lam,1]).astype(complex)
    x=unit(np.array([1,0,0,1],complex))
    profile=[]
    for m in (1,2,4,8,16,32,64):
        W=gramchain([g]*m,[x]*(m-1))
        W=W/W[0,0]
        z=((1-lam)/(1+lam))**m
        check("classical ratio",W[1,1]-(1-z)/(1+z))
        d,b=terminal(W)
        profile.append(norm(b-np.eye(4)))
    assert np.all(np.diff(profile)<0)
    for _ in range(8):
        # A 3-box noncommuting product, local weak unitary marks and left shift.
        V0=expm(rand_h(8,rng)*.7)@rand_u(8,rng)
        X=rand_u(8,rng)
        c=.003
        t=c/(1+np.sqrt(1-c*c))
        A=np.eye(8)+t*V0@X@np.linalg.inv(V0)
        target=V0@(np.eye(8)+c*(X+adj(X))/2)@adj(V0)
        check("mark congruence",A@V0@adj(V0)@adj(A)/(1+t*t)-target)
        # Transverse ratios. Include inverse-adjoint order.
        F=rand_u(4,rng)@np.diag([.72,.83,.95,1])@rand_u(4,rng)
        p=.0625
        d=F@hermfun(np.eye(4)-p*np.linalg.inv(F)@adj(np.linalg.inv(F)),.5)
        check("modified link Gram",d@adj(d)-F@adj(F)+p*np.eye(4))
        # Boundary switches: distinct mixed differences, vs derivative at zero.
        Vd=kron(expm(rand_h(2,rng)),expm(rand_h(2,rng)))
        check("right/left gate",Vd@d@np.linalg.inv(Vd)@Vd-Vd@d)
        # A blockwise relative column check after a strongly conditioned filter.
        m=V0@X
        pert=m+1e-6*rand_h(8,rng)
        S=expm(4*rand_h(8,rng))
        a=m@adj(m)
        def rel(A,B):
            r=hermfun(A,-.5)
            return np.linalg.eigvalsh(r@B@r)
        check("order after filters",rel(S@a@adj(S),S@pert@adj(pert)@adj(S))-rel(a,pert@adj(pert)),2e-7)
    return results,gaps,profile

if __name__=="__main__":
    r,g,p=checks()
    print("Chain errors for 1,2,4,8,16,32,64 links:",' '.join('%.4g'%t for t in p))
    print("Smallest gap for weak filters",min(g))
    for k,v in r.items(): print(f"{k:<37s} n={len(v):2d} max={max(v):.3g}")
    print("Total:",sum(len(v) for v in r.values()))
