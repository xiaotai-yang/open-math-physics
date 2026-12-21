"""Finite checks for Section 8 of stability.tex.

The graph and matrix checks have separate inputs. The graph check exercises a
local pairing rule without a perfect matching. The matrix check evolves
Majoranas directly and tests the lifted subspace identities, including
unused coordinates and partially occupied components.
"""
from collections import defaultdict
from itertools import product
import numpy as np
from scipy.linalg import expm
from scipy.integrate import solve_ivp
from majorana import majoranas
from thermal import adj,norm

def tree_pairs(parent):
    """Return pairs with a directed path witness and possibly a leftover root."""
    children=[[] for _ in parent]
    available=set(range(len(parent)))
    paths=[]
    for i,x in enumerate(parent[1:],1):
        assert 0<=x<i
        children[x].append(i)
    for x in range(len(parent)-1,-1,-1):
        todo=[a for a in children[x] if a in available]
        while len(todo)>=2:
            a,b=todo.pop(),todo.pop()
            paths.append((a,x,b))
            available.difference_update((a,b))
        if todo:
            a=todo.pop()
            paths.append((a,x))
            available.difference_update((a,x))
    return paths,available

def pairing_checks(rng):
    tested=0
    for n in range(1,35):
        for _ in range(14):
            par=[-1]+[int(rng.integers(i)) for i in range(1,n)]
            edges={tuple(sorted((a,i))) for i,a in enumerate(par) if i}
            paths,left=tree_pairs(par)
            assert left==({0} if n%2 else set())
            assert len(paths)==n//2
            ends=[]
            for p in paths:
                assert len(p) in (2,3)
                assert all(tuple(sorted(e)) in edges for e in zip(p,p[1:]))
                ends.extend([p[0],p[-1]])
            assert sorted(ends+list(left))==list(range(n))
            tested+=1
    return tested

def check(seed=217):
    rng=np.random.default_rng(seed)
    r=defaultdict(list)
    trees=pairing_checks(rng)
    def test(tag,x,tol=6e-9):
        z=float(np.max(np.abs(x)))
        assert z<tol,(tag,z)
        r[tag].append(z)
    n=8
    cs=majoranas(n//2)
    c2=np.array([[a@b for b in cs] for a in cs])
    # Matrix coefficients of the spin representation on the entire Fock space.
    def spin(d):return np.tensordot(d,c2,axes=2)/4
    e=np.eye(2**(n//2),dtype=complex)
    one=np.eye(n,dtype=complex)
    def comm(a,b):return a@b-b@a
    def pack(*xs):return np.concatenate([np.atleast_1d(x).ravel() for x in xs])
    def unpack(y):
        starts=np.cumsum([len(e)**2]*4+[n*n]*3)
        return [x.reshape(e.shape if j<4 else one.shape if j<7 else ())
                for j,x in enumerate(np.split(y,starts))]
    omit=[];wrong=[];diffrel=[]
    # A single odd component plus an unused mode, two odd components,
    # an even component with many free modes, the complete and empty cases.
    cases=[((7,1),[(0,1),(2,3)],[(4,5)]),
           ((3,5),[(0,1),(3,4)],[(5,6)]),
           ((8,),[(0,7)],[(1,3),(2,4,6)]),
           ((8,),[(0,1),(2,3),(5,4),(6,7)],[]),
           ((7,1),[],[(0,3,4),(1,2)])]
    for parts,pairs,local in cases:
        mask=np.zeros((n,n))
        at=0
        for w in parts:
            mask[at:at+w,at:at+w]=1
            at+=w
        localmask=np.zeros((n,n))
        for g in local:localmask[np.ix_(g,g)]=1
        layers=[]
        A=e.copy()
        for layer in range(2):
            raw=.115*(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
            B=(raw-raw.T)*mask
            layers.append(B)
            A=expm(spin(B))@A
        ensemble=np.zeros_like(A)
        resolution=np.zeros_like(A)
        for sig in product((-1,1),repeat=len(pairs)):
            p=e.copy()
            q=one*0
            for (a,b),s in zip(pairs,sig):
                p=p@((e+1j*s*c2[a,b])*.5)
                q[a,a]=q[b,b]=.5
                q[a,b]=-.5j*s
                q[b,a]=.5j*s
            resolution+=p
            free=one-q-q.conj()
            test("initial rank",np.trace(p)-2**(np.trace(free).real/2))
            T=one.copy()
            y=pack(e,e,e,e,one,one,one,0j)
            for B in layers:
                def geometry(t):
                    tt=expm(t*B.conj())@T
                    W=one-q+q@adj(tt)@tt@q
                    Q=tt@q@np.linalg.inv(W)@q@adj(tt)
                    dq=(one-Q)@B.conj()@Q-Q@B@(one-Q)
                    N=one-Q-Q.conj()
                    dn=-dq-dq.conj()
                    old=comm(dq,Q)
                    om=.5*(old+old.conj()+comm(dn,N))
                    return tt,Q,dq,om,old
                def generators(om,O,OJ,OL):
                    bj=free@O.T@(B-om)@O@free
                    bl=localmask*bj
                    D=OJ@OL.T
                    kf=bj-D@bl@D.T
                    return bj,bl,kf
                def rhs(t,y):
                    U,H,HL,R,O,OJ,OL,z=unpack(y)
                    tt,Q,dq,om,old=geometry(t)
                    bj,bl,kf=generators(om,O,OJ,OL)
                    return pack(spin(om)@U,spin(bj)@H,spin(bl)@HL,spin(kf)@R,
                                om@O,bj@OJ,bl@OL,-.5*np.trace((B-om)@Q))
                sol=solve_ivp(rhs,(0.,1.),y,method="DOP853",rtol=8e-12,atol=9e-14)
                assert sol.success
                y=sol.y[:,-1]
                U,H,HL,R,O,OJ,OL,z=unpack(y)
                T,Q,dq,om,old=geometry(1.)
                test("three transported projections",np.array([
                     Q-O@q@O.T,Q.conj()-O@q.conj()@O.T,one-Q-Q.conj()-O@free@O.T]))
                test("transport equation",comm(om,Q)-dq)
                test("orthogonal isotropic subspaces",Q@Q.conj())
                test("real skew generator",np.array([om.imag,om+om.T]))
                test("spin unitarity",adj(U)@U-e)
                test("orthogonality, free and total",np.array([v@v.T-one for v in [O,OJ,OL]]))
                test("commutation with imposed pairs",np.array([comm(v,p) for v in (H,HL,R)]))
                test("free relative propagator",R-H@np.linalg.inv(HL))
                D=OJ@OL.T
                test("free inverse conjugation",np.linalg.inv(R)@np.array(cs)@R-
                     np.tensordot(D,cs,axes=1))
                if 0<len(pairs)<4:
                    wrong.append(norm(old.imag))
                    diffrel.append(norm(R-e))
            test("subspace amplitude",A@p-np.exp(z)*U@H@p)
            gram=np.exp(2*z.real)*U@R@HL@p@adj(HL)@adj(R)@adj(U)
            test("partial Gram with local comparison",gram-A@p@adj(A))
            ensemble+=gram
            if 0<len(pairs)<4:
                omit.append(norm(A@p@adj(A)-np.exp(2*z.real)*U@p@adj(U)))
        test("dimer resolution",resolution-e)
        test("full Gram",ensemble-A@adj(A))
    assert min(omit)>1e-3 and min(wrong)>1e-3 and min(diffrel)>1e-3
    return trees,r,min(omit),min(wrong),min(diffrel)

if __name__=="__main__":
    trees,r,a,b,d=check()
    print("Random tree pairings",trees)
    for k,v in r.items():print(f"{k:<39s} n={len(v):4d} max={max(v):.4g}")
    print("Total matrix checks",sum(len(v) for v in r.values()))
    print("Minimum Gram discrepancy omitting free evolution",a)
    print("Minimum imaginary part using single commutator",b)
    print("Minimum free relative deviation from identity",d)
