"""Check the mixed and deterministic finite-schedule inequalities.

Nonmonotone interactions and unequal single-site kernels are allowed.
The random orders are a stress test, not used as evidence for asymptotics.
"""
import numpy as np
from scipy.special import softmax,xlogy

rng=np.random.default_rng(200)
n=7
m=2**n
bit=np.arange(m)
z=1-2*((bit[:,None]>>np.arange(n))&1)
mu=softmax(z@rng.normal(size=n)*.32 +
           (z[:,:-1]*z[:,1:])@rng.normal(size=n-1)*.53)
r=rng.uniform(.48,.95,n)
flip=np.stack([bit^(1<<k) for k in range(n)])
p=r[:,None]*mu[flip]/(mu[None,:]+mu[flip])


def step(f,i):
    return f+p[i]*(f[flip[i]]-f)


def ent(f):
    return mu@xlogy(f,f)


def move(f,z):
    a=f.copy()
    losses=[]
    for i in z:
        b=step(a,i)
        losses.append(ent(a)-ent(b))
        a=b
    return a,np.array(losses)


def prefix(z,tile):
    blocked=set(tile)
    ix=[]
    for k in range(len(z)-1,-1,-1):
        i=z[k]
        if any(abs(i-j)<=1 for j in blocked):
            ix.append(k)
            blocked.add(i)
    ix.reverse()
    return ix,[k for k in range(len(z)) if k not in ix]


ratios=[]
for rep in range(128):
    f=softmax(rng.normal(size=m)*rng.uniform(0,7))/mu
    a=np.sqrt(f)
    w=rng.integers(0,n,size=rng.integers(1,40)).tolist()
    g,l=move(f,w)
    pref,suf=prefix(w,{2,3,4})
    ordered=[w[k] for k in pref+suf]
    h,L=move(f,ordered)
    assert np.max(abs(g-h))<1e-8
    assert np.min(L[:len(pref)]-l[pref],initial=0.)>=-1.e-10
    weights=rng.dirichlet(np.ones(3))
    words=[w,rng.permutation(n).tolist(),[]]
    out=sum(t*move(a,x)[0] for t,x in zip(weights,words))
    E=np.array([(mu*a)@(a-step(a,i)) for i in range(n)])
    rhs=4*sum(t*sum(E[i] for i in x) for t,x in zip(weights,words))
    ratios.append((1-mu@(out*out))/rhs)
    assert ratios[-1]<1+1.e-8
print("128 prefix reorderings and mixtures passed; largest mixed variance loss/bound %.6g"%max(ratios))
