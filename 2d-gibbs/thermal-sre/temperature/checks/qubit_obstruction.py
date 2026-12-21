"""Finite verification of qubit-obstruction.tex.
All combinatorial and Pauli checks use exact arithmetic. The real polar
decomposition and singular-value tests are floating-point comparisons.
"""
from itertools import combinations, product
from fractions import Fraction as F
from math import comb, prod
import numpy as np

lam = F(1,5)


def choose(x,k):
    return prod((x-j)/(j+1) for j in range(k))


def walk(d):
    # Check by literal enumeration of words for d<=10.
    loss, neg, faces, count = F(0),0,F(0),0
    n=d//2
    for xnum in range(n+1):
        for px in combinations(range(d),xnum):
            rest = sorted(set(range(d))-set(px))
            for mx in combinations(rest,xnum):
                last = sorted(set(rest)-set(mx))
                for py in combinations(last,n-xnum):
                    plus = set(px) | set(py)
                    t = sum(j not in plus and ((j+1)%d) in plus for j in range(d))
                    count += 1
                    # Edges of the mod-2 filling from a horizontal ray.
                    X=Y=0
                    chain = set()
                    for step in range(d):
                        if step in px:
                            X+=1
                        elif step in mx:
                            X-=1
                        else:
                            yp = Y + (1 if step in py else -1)
                            for i in range(-n,X):
                                cell = (i,min(Y,yp))
                                if cell in chain:
                                    chain.remove(cell)
                                else:
                                    chain.add(cell)
                            Y = yp
                    assert X==Y==0 and len(chain)<=n*n//4
                    c = WEIGHTS[d,t]
                    if c<0:
                        loss -= c*len(chain)
                        neg += 1
                    if len(chain)==1:
                        faces += c
    assert count==comb(2*n,n)**2
    if d==4:
        assert faces==F(1,16)
    if d==6:
        assert neg==240 and loss<=F(15,32)
    print(f"d={d:2d}  closed={count} negative-coefficient words={neg}"
          f"  area-weighted negative part={loss} single-face coefficient={faces}")


def constants():
    getA = lambda n:F(n,16)*comb(2*n,n)**2*abs(choose(F(3,2),2*n-1))
    A4,A5=getA(4),getA(5)
    assert A4==F(11025,2048) and A5==F(2837835,65536)
    for n in range(4,42):
        ratio = (F(4*(2*n+1)**2,n*(n+1))*F((4*n-5)*(4*n-3),4*2*n*(2*n+1)))
        assert getA(n+1)/getA(n)==ratio<=16
    coeff=F(1,16)-F(15,32)*lam**2-A4*lam**4-A5*lam**6/(1-16*lam**2)
    assert coeff>F(1,40)
    assert 2*lam**4/(40*(1+2*lam))==F(1,17500)
    print(f"Exact flux coefficient after losses {coeff} = {float(coeff):.10f} > 1/40")
    for d in range(2,44,2):
        for t in range(1,d//2+1):
            c = choose(F(t)-F(1,2),d-1)/(2*d)
            WEIGHTS[d,t] = c
            assert (c>0)==(t%2==1)
            raw=lambda s:sum(comb(s,h)*choose(F(1,2),d-h) for h in range(s+1))
            assert F(d-t,d)*raw(t)+F(t,d)*raw(t-1)==c
            if t>=2 and d>=8:
                assert abs(c)<=abs(choose(F(3,2),d-1))/(2*d)
    print("Exact cyclic averaging checked for all feasible t through d=42.")


def pauli(*items):
    # (phase mod 4, X mask, Z mask) represents i^phase X^mask Z^mask.
    a=x=z=0
    for b,y,w in items:
        a=(a+b+2*(z&y).bit_count())%4
        x^=y
        z^=w
    return a,x,z


def one(letter,j):
    return int(letter=='Y'), (letter!='Z')<<j,(letter!='X')<<j


def pair(letter,i,j):
    return pauli(one(letter,i),one(letter,j))


def rank(rows):
    basis={}
    for w in rows:
        while w:
            k=w.bit_length()
            if k in basis:
                w^=basis[k]
            else:
                basis[k]=w
                break
    return len(basis)


def geometry(L):
    cells = [(x,y) for x,y in product(range(L),repeat=2) if (x+y)%2==0]
    N = len(cells)
    trans = lambda r,v:((r[0]+v[0])%L,(r[1]+v[1])%L)
    A = lambda r:r[1]*L+r[0]
    B = lambda r:A(trans(r,(1,0)))
    x,y = (-1,1),(-1,-1)
    Fs,Ds=[],[]
    for r in cells:
        rx,ry=trans(r,x),trans(r,y)
        rxy=trans(rx,y)
        assert B(rx)==A(trans(r,(0,1))) and B(ry)==A(trans(r,(0,-1)))
        D=pair('Z',A(r),B(r))
        Ds.append(D)
        dx=pair('Z',A(rx),B(rx))
        dy=pair('Z',A(ry),B(ry))
        dxy=pair('Z',A(rxy),B(rxy))
        face=pauli(pair('X',A(r),B(rx)),dx,pair('Y',A(rx),B(rxy)),
                   pair('X',A(ry),B(rxy)),dy,pair('Y',A(r),B(ry)))
        assert face==pauli(one('Z',A(r)),one('X',A(rx)),one('Y',B(rx)),
                           one('Z',B(rxy)),one('Y',A(ry)),one('X',B(ry)))
        Yenc=lambda s:pauli(one('Y',A(s)),one('X',B(s)))
        assert face==pauli(dx,dxy,one('Z',A(r)),Yenc(rx),Yenc(ry),one('Z',A(rxy)))
        Fs.append(face)
    for a,b in combinations(Ds+Fs,2):
        assert pauli(a,b)==pauli(b,a)
    checks=rank(x+(z<<(2*N)) for _,x,z in Fs+Ds)
    assert checks==2*N-2
    print(f"Periodic side {L:2d}  exact spin checks={2*N}  independent={checks}")


def spectrum(side,reps,rng):
    # For the open array compare the actual trace and all elementary fluxes.
    N=side*side
    ids=np.arange(N).reshape(side,side)
    bonds = [(ids[x,y],ids[x+1,y]) for x in range(side-1) for y in range(side)]
    bonds += [(ids[x,y],ids[x,y+1]) for x in range(side) for y in range(side-1)]
    flat=None
    minimum=1e100
    for run in range(reps):
        if side<=3:
            signs=[1-2*((run>>k)&1) for k in range(len(bonds))]
        else:
            signs=[1]*len(bonds) if run==0 else rng.choice([-1,1],len(bonds))
        T=np.zeros((N,N))
        for (i,j),s in zip(bonds,signs):
            T[i,j]=s
        M=np.eye(N)+float(lam)*T
        l,s,r=np.linalg.svd(M)
        O=l@r
        P=O.T@M
        assert np.linalg.norm(P-r.T@(s[:,None]*r))<1e-11
        assert s.min()>=1-2*float(lam)-1e-12
        assert s.max()<=1+2*float(lam)+1e-12
        loss=0
        for u,v in product(range(side-1),repeat=2):
            i,j,k,p=ids[u,v],ids[u+1,v],ids[u+1,v+1],ids[u,v+1]
            loss+=1-T[i,j]*T[j,k]*T[p,k]*T[i,p]
        if flat is None:
            flat=sum(s)
        if loss==0:
            assert abs(flat-sum(s))<1e-10
        else:
            ratio=(flat-sum(s))/(loss*float(lam)**4)
            assert ratio>=1/40-1e-9
            minimum=min(minimum,ratio)
    print(f"Open cells {side} x {side}, sign choices={reps}, min flux ratio={minimum:.8f}")


if __name__=="__main__":
    WEIGHTS={}
    constants()
    for d in range(2,11,2):
        walk(d)
    for L in (6,8,10,12,16):
        geometry(L)
    rng=np.random.default_rng(620)
    for n,repeats in ((2,16),(3,4096),(4,400),(7,120),(10,45)):
        spectrum(n,repeats,rng)
    print("All finite qubit checks passed.")
