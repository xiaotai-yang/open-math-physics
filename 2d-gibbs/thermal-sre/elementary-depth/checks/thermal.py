"""Small finite checks. No scaling claim is certified by these calculations."""
import numpy as np
from scipy.linalg import expm
from scipy.integrate import solve_ivp
from itertools import product
from functools import reduce
from collections import defaultdict

def kron(*ops):
    return reduce(np.kron,ops)
def adj(a):
    return a.conj().T
def norm(a):
    return np.linalg.norm(a,ord=2)
def rand_h(n,rng):
    z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    z=z+adj(z)
    return z/norm(z)

def propagate(k0,w,gauge):
    n=len(k0)
    def rhs(t,y):
        u,v=y.reshape(2,n,n)
        s,b=np.linalg.eigh(k0+t*w)
        a,f=gauge(s[:,None]-s[None,:])
        x=adj(b)@w@b
        return np.stack((u@b@(a*x)@adj(b),v@b@(f*x)@adj(b))).ravel()
    y0=np.tile(np.eye(n,dtype=complex),(2,1,1)).ravel()
    sol=solve_ivp(rhs,(0,1),y0,method="DOP853",rtol=3e-12,atol=5e-14)
    assert sol.success
    return sol.y[:,-1].reshape(2,n,n)

def herm(x):
    r=np.where(x==0,1,x)
    return (1-1/np.cosh(x/2))/r, np.where(x==0,-.5,-np.tanh(x/2)/r)
def rapid(x):
    # Integral quadrature independent of the shifted formula.
    u=np.linspace(-5,5,401)
    a=np.exp(-np.cosh(u))
    p=np.cos(x[...,None]*u)@(a/a.sum())
    r=np.where(x==0,1,x)
    return np.where(x==0,0,(1-p)/r),np.where(x==0,-.5,(1-np.exp(x/2)*p)/r)

def small_checks(seed=391):
    rng=np.random.default_rng(seed)
    results=defaultdict(list)
    def check(k,e,tol=5e-10):
        z=float(np.max(np.abs(e)))
        results[k].append(z)
        assert z<tol,(k,z)
    for _ in range(5):
        k0=kron(rand_h(2,rng),np.eye(4))+kron(np.eye(2),rand_h(4,rng))
        w=kron(rand_h(4,rng),np.eye(2))
        true=expm(-k0-w)
        for gauge in (herm,rapid):
            u,v=propagate(k0,w,gauge)
            check(gauge.__name__+" root",u@expm(-(k0+w)/2)-expm(-k0/2)@v)
            check(gauge.__name__+" left unitary",adj(u)@u-np.eye(8))
            check(gauge.__name__+" rotated Gram",u@true@adj(u)-expm(-k0/2)@v@adj(v)@expm(-k0/2))
            if gauge==herm:
                b=adj(v)
                check("physical congruence",b@expm(-k0)@adj(b)-true)
                vals,vecs=np.linalg.eigh(k0)
                probs=np.exp(-vals)
                col=b@vecs
                norms=np.linalg.norm(col,axis=0)
                probs*=norms**2
                normalized=col/norms
                check("classical reweighting",(normalized*(probs/probs.sum()))@adj(normalized)-true/np.trace(true))
                unweighted=np.exp(-vals)
                unweighted/=unweighted.sum()
                assert norm((normalized*unweighted)@adj(normalized)-true/np.trace(true))>1e-3
    # Three noncommuting pieces in exact chronological order, positive A.
    for _ in range(3):
        pieces=[(np.eye(3)+rand_h(3,rng))/2 for j in range(3)]
        terms=[np.linalg.eigh(h) for h in pieces]
        def series(z):
            u=np.eye(3,dtype=complex)
            for d,Q in terms:
                u=(Q*np.exp(-z*d))@adj(Q)@u
            return u
        # Infinite-line trapezoidal rule for h(z) analytic on the right half-plane.
        t=np.arange(-20000,20001,dtype=float)*.05
        weights=np.exp(np.sqrt(2)-np.sqrt(1+1j*t))/(np.pi*(1+t*t))
        u=np.broadcast_to(np.eye(3),(len(t),3,3))
        for d,Q in terms:
            u=(Q*np.exp(-1j*t[:,None,None]*d))@adj(Q)@u
        check("damped integral",np.einsum("t,tij->ij",.05*weights,u)-series(1))
        # Unit-circle summands are exact to rounding.
        check("imaginary-axis unitary",adj(series(1.75j))@series(1.75j)-np.eye(3))
    for _ in range(10):
        items=[]
        for j in range(4):
            h=rand_h(2,rng)
            t=np.eye(2)+.37*h
            items.append(t/norm(t))
        p=.061
        lam=1-p/2
        t0=items[0]
        d=[x-p*np.eye(2) for x in items]
        pos=[x/lam for x in d]
        for j,v in enumerate(pos):
            assert np.linalg.eigvalsh(items[j]-v)[0]>0
        a=kron(d[0],kron(*items[1:])-kron(*d[1:]))
        b=kron(p*np.eye(2),kron(*items[1:])-kron(*pos[1:]))
        c=kron(p*np.eye(2)+lam**3*d[0],*pos[1:])
        check("list identity",a+b+c-kron(*items))
        for x in (a,b,c):
            assert np.linalg.eigvalsh(x)[0]>-1e-11
        u=[rand_h(2,rng) for i in range(4)]
        lam=-.054
        mix=np.zeros((16,16),complex)
        for signs in product((-1,1),repeat=4):
            weight=(1+16*lam*np.prod(signs))/16
            assert weight>=0
            mix+=weight*kron(*[np.eye(2)+s*v/2 for s,v in zip(signs,u)])
        check("sign identity",mix-(np.eye(16)+lam*kron(*u)))
    # Rooted commutator iteration with a time-dependent homogeneous term.
    for _ in range(10):
        h1=kron(rand_h(4,rng),np.eye(2))
        h2=kron(np.eye(2),rand_h(4,rng))
        h=h1+h2
        p=kron(rand_h(2,rng),np.eye(4))
        q=kron(np.eye(4),rand_h(2,rng))
        t=rng.normal()
        comm=lambda u,v:u@v-v@u
        qt=expm(-1j*t*h)@q@expm(1j*t*h)
        check("rotated commutator derivative",comm(p,comm(h,qt))-comm(h2,comm(p,qt))-comm(p,comm(h1,qt)))
    # A negative control for the normalization cost on independent classical bonds.
    # H_0=0, B=exp(k*sum ZZ/2), input plus states. Scale exactly by ||B||.
    k=.92
    for m in (1,2,4,8,16,32,64,128):
        a=(np.exp(k)+np.exp(-k))/(2*np.exp(k))
        logp=m*np.log(a)
        check("bond attenuation",logp-m*(np.log(np.cosh(k))-k))
        if m==128:
            print(f"128 independent crossing bonds, naive joint success probability {np.exp(logp):.5g}")
    return results

if __name__=="__main__":
    r=small_checks()
    for key,v in r.items():
        print(f"{key:<37s} n={len(v):2d} max={max(v):.3g}")
    print("Total:",sum(len(v) for v in r.values()))
