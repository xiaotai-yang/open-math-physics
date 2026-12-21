"""Fixed-scale criterion checks on finite data. These are consistency tests only."""
import numpy as np
from itertools import product
from math import sqrt
from collections import defaultdict
from thermal import rand_h,kron,norm,adj
from ports import rand_u,unit,hermfun,embed
from scipy.linalg import expm
def proj(x):
    a=np.linalg.svd(x,full_matrices=False)[0]
    return a@adj(a)
def support_columns(n,s):
    out=[]
    k=2**len(s)
    for i,j in product(range(k),repeat=2):
        b=np.zeros((k,k),dtype=complex)
        b[i,j]=1
        out.append(embed(b,s,n))
    return out
def angle_checks(seed=687431):
    rng=np.random.default_rng(seed)
    out=defaultdict(list)
    def check(k,e,tol=2e-9):
        val=float(np.max(abs(e)))
        out[k].append(val);assert val<tol,(k,val)
    n=4
    algebras={x:support_columns(n,x) for x in [(0,3),(2,3),(3,)]}
    for _ in range(4):
        local=[expm(rand_h(2,rng)*.5)@rand_u(2,rng) for j in range(4)]
        S=kron(*local)
        G=kron(expm(rand_h(4,rng)*.3),expm(rand_h(4,rng)*.4))@embed(expm(rand_h(4,rng)*.6),(1,2),4)
        L=G@S
        w=adj(L)@L
        # Calculate weighted angles after tracing the overlap B=1.
        red=np.trace(w.reshape(2,2,4,2,2,4),axis1=1,axis2=4).reshape(8,8)
        redroot=hermfun(red,.5)
        weighted=[]
        for i in [(0,2),(1,2),(2,)]:
            cols=np.stack([(redroot@x).reshape(-1) for x in support_columns(3,i)],axis=1)
            weighted.append(proj(cols))
        alpha=norm(weighted[0]@weighted[1]-weighted[2])
        full=[]
        for slots in algebras:
            cols=np.stack([(L@x).reshape(-1) for x in algebras[slots]],axis=1)
            full.append(proj(cols))
        # Direct construction by the append-and-conjugate definition.
        pairproj=[]
        P=kron(G,np.eye(2**n))
        for slots in algebras:
            rows=[np.eye(4) if i in slots else unit(local[i].reshape(-1))[:,None] for i in range(4)]
            T=kron(*rows)
            T=T.reshape(*([2]*(2*n)),T.shape[1])
            T=T.transpose(0,2,4,6,1,3,5,7,8).reshape(2**(2*n),-1)
            pairproj.append(proj(P@T))
        for a,b in zip(full,pairproj):
            check("Gram range",np.linalg.norm(a-b))
        check("weighted angle after partial trace",alpha-norm(pairproj[0]@pairproj[1]-pairproj[2]))
    return out

def repair_checks(seed=9876):
    # The past-dependent law is tested by exact summation. Rare labels in
    # neighboring pairs are forbidden only when both would be chosen.
    rng=np.random.default_rng(seed)
    n=4
    vectors=[[unit(rng.normal(size=2)+1j*rng.normal(size=2)) for j in range(3)] for i in range(n)]
    # r=.02, d=2. Adjacent rare pairs have mass .01^2, below r^2.
    probs=np.array([.56,.43,.01])
    states=[sum(p*np.outer(w,w.conj()) for p,w in zip(probs,row)) for row in vectors]
    gamma=kron(*states)
    got=np.zeros_like(gamma)
    records=[]
    worst=0
    def walk(past,seq,pr):
        nonlocal worst
        i=len(seq)
        if i==n:
            assert all((s,t)!=(2,2) for s,t in zip(past,past[1:]))
            v=kron(*seq)
            got[:]+=pr*np.outer(v,v.conj())
            records.append((past,pr))
        elif not past or past[-1]!=2:
            for j,(p,v) in enumerate(zip(probs,vectors[i])):
                walk(past+[j],seq+[v],pr*p)
        else:
            p=probs[2]
            w=vectors[i][2]
            for j in range(2):
                v=vectors[i][j]
                for sign in [-1,1]:
                    a=sqrt(1-p)*v+sign*sqrt(p)*w
                    worst=max(worst,norm(unit(a)-v))
                    wt=probs[j]/(1-p)*norm(a)**2/2
                    walk(past+[j],seq+[unit(a)],pr*wt)
    walk([],[],1.)
    assert abs(sum(v for x,v in records)-1)<1e-12
    assert norm(got-gamma)<1e-12
    assert worst<=4*sqrt(.04)
    return len(records),norm(got-gamma),worst

def cones(sides,seed=868):
    # Count the longest potentially overlapping chain for every fine scale.
    # Grid boxes have the given integer branching ratios in each direction.
    # Each vertex touches four lines; assign it to every possible stage.
    levels=[1]
    for q in sides: levels.append(levels[-1]*q)
    count=0; bound=0
    N=levels[-1]
    for j in range(len(levels)-1):
        m=N//levels[j]
        x=np.arange(m)
        y=np.arange(m)
        key=np.zeros((m,m),np.int64)
        for b in levels[:j-1 if j else None:-1] if j else levels[::-1]:
            r=b//levels[j]
            i=x//r
            nc=m//r
            z=np.where((i==nc-1)&(nc%2!=0),2,i%2)
            color=z[:,None]*3+z[None,:]
            key=9*key+color
        ages=np.zeros((m,m),int)
        coords=np.indices((m,m))
        for n in range(j,len(levels)):
            scale=levels[n]//levels[j]
            ix=x%scale
            T=(ix==0)|(ix==scale-1)
            if n+1<len(levels):
                new=levels[n+1]//levels[j]
                T=((ix==0)&(x%new!=0))|((ix==scale-1)&(x%new!=new-1))
            present=T[:,None]|T[None,:]
            which=np.flatnonzero(present)
            sortedidx=which[np.argsort(key.ravel()[which])]
            for idx in sortedidx:
                i,k=divmod(int(idx),m)
                best=max(ages[(i+a)%m,(k+b)%m] for a,b in product((-1,0,1),repeat=2))
                ages[i,k]=best+1
                count+=1
        bound=max(bound,int(ages.max()))
    # One first stage and at most two later stages, each with <=4*9 steps.
    assert bound<=108
    return count,bound
if __name__=="__main__":
    for k,v in angle_checks().items(): print(k,len(v),"max",max(v))
    print("Repair, number of leaves, density error, largest vector change:",repair_checks())
    for s in [(12,15),(9,9,7),(11,11,7),(24,24)]:
        print("Branching",s,"nodes and longest path:",cones(s))
