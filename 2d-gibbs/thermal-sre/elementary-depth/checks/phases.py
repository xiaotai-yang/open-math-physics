"""Finite vector checks for the physical phase addition lemma."""
import math
from collections import Counter
import numpy as np
inner=np.vdot
norm=np.linalg.norm
def unit(a):
    return a/norm(a)
def rayerr(a,b):
    r=inner(b,a)
    return norm(a-(r/abs(r))*b)
def phase(a,z,v):
    return v+((z-1)*inner(a,v))*a
def two(f,g):
    # Simultaneous maximum-of-coefficients lower bounds at two closed semicircles.
    def center(fn):
        h=fn(1)
        j=fn(-1)
        a,b=(h+j)/2,(h-j)/2
        return np.angle(np.conj(b)*a),max(abs(a),abs(b))
    a,u=center(f)
    b,v=center(g)
    z=np.exp(1j*(a+.5*np.angle(np.exp(1j*(b-a)))))
    assert abs(f(z))>=u-1e-12 and abs(g(z))>=v-1e-12
    return z
def pair_bridge(a,u,b,x,y):
    # x between a and u, y between u and b
    for i,j in [(a,x),(u,x),(u,y),(b,y)]: assert abs(inner(i,j))>=.5-1e-12
    def z0(z): return phase(u,z,y)
    z=two(lambda z:inner(x,z0(z)),lambda z:inner(b,z0(z)))
    v=z0(z)
    def z1(z): return phase(x,z,v)
    z=two(lambda z:inner(a,z1(z)),lambda z:inner(b,z1(z)))
    h=z1(z)
    assert abs(inner(a,h))>=.125-1e-12 and abs(inner(b,h))>=.125-1e-12
    return h
def tilt(a,b,h):
    # choose better of b and its reflection in h
    z=max((-1,1),key=lambda z:abs(inner(a,phase(h,z,b))))
    v=phase(h,z,b)
    assert abs(inner(a,v))>=abs(inner(a,h)*inner(h,b))-1e-12
    return [(1,v),((1-z)*inner(h,b),h)]
def combine(s,psi,terms):
    """Input complex coefficients c_i such that Σ c_i b_i−ψ is parallel to s."""
    p=abs(inner(s,psi))
    assert p>1e-10
    z=np.exp(2j*math.asin(p/16))
    seq=[]
    for c,b in terms:
        if abs(c)<1e-15: continue
        h=c/((z-1)*inner(b,s))
        seq.append((h,phase(b,z,s)))
    N=max(1,math.ceil(8*sum(abs(h) for h,u in seq)/p))
    v=psi.copy()
    angles=[]
    for _ in range(N):
        for r,u in reversed(seq):
            h=r/N
            alpha=inner(s,v)
            assert abs(alpha)>.89*p
            beta=inner(u,s)*alpha
            off=inner(u,v)-beta
            t=(abs(h)/2-(off*np.conj(h)/abs(h)).real)/abs(beta)
            assert abs(t)<1
            z0=np.exp(1j*(np.arccos(t)-np.angle(beta*np.conj(h))))
            v=phase(s,z0,v)
            lam=inner(u,v)
            z1=1-h/lam
            assert abs(abs(z1)-1)<1e-11
            v=phase(u,z1,v)
            angles.append((u,z0,z1))
    err=rayerr(s,v)
    v=s.copy()
    for u,z0,z1 in reversed(angles):
        v=phase(u,np.conj(z1),v)
        v=phase(s,np.conj(z0),v)
    return v,max(err,rayerr(v,psi)),len(angles)
def link(a,b):
    return unit(a+np.exp(-1j*np.angle(inner(a,b)))*b)
def bridge(a,b,rng):
    u=unit(rng.normal(size=len(a))+1j*rng.normal(size=len(a)))
    h=pair_bridge(a,u,b,link(a,u),link(u,b))
    t=link(a,b)
    q=inner(b,t) # recompute using actual expansion to handle non-orthogonality
    z=np.exp(-1j*np.angle(inner(a,b)))
    q=z/norm(a+z*b)
    w,e,k=combine(a,t,[(q*c,v) for c,v in tilt(a,b,h)])
    assert min(abs(inner(a,w)),abs(inner(b,w)))>.7
    return w,e,k
def main(seed=8173):
    rng=np.random.default_rng(seed)
    counters=Counter()
    worst=0
    for n in (4,8,31):
        basis=np.eye(n,dtype=complex)
        def rand(): return unit(rng.normal(size=n)+1j*rng.normal(size=n))
        for a,b in [(basis[0],basis[1]),(basis[0],-basis[0]),(rand(),rand())]:
            w,e,k=bridge(a,b,rng)
            worst=max(worst,e)
            counters["bridge"]+=1
            counters["subtractions"]+=k
        for case in ("cancel","random","orthogonal"):
            vs=([basis[i] for i in range(3)] if case=="orthogonal"
                else [rand() for i in range(3)])
            cs=rng.normal(size=3)+1j*rng.normal(size=3)
            if case=="cancel":
                vs[1]=unit(vs[0]+.45*vs[1])
                cs=np.array([1,-1,.3j])
            target=sum(c*b for c,b in zip(cs,vs))
            cs=cs/norm(target)
            target=unit(target)
            s=max(vs,key=lambda a:abs(inner(a,target)))
            terms=[]
            for c,b in zip(cs,vs):
                w=link(s,b) # any bridge is sufficient
                terms.extend((c*d,v) for d,v in tilt(s,b,w))
            v,e,k=combine(s,target,terms)
            worst=max(worst,e)
            counters[case]+=1
            counters["subtractions"]+=k
    assert worst<1e-9
    print("Seed",seed)
    print(dict(counters))
    print("Largest Euclidean error up to phase",worst)
if __name__=="__main__":
    main()
