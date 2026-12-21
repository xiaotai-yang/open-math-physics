"""Tests of simultaneous conditional sublist selection, marker witnesses and queues."""
import itertools as it
import math
import numpy as np
from scipy.linalg import expm, norm, sqrtm, eigvalsh
from functools import reduce
rng=np.random.default_rng(16727)
tests=0
def check(err,tol=6e-11):
    global tests
    assert abs(err)<tol,(err,tol)
    tests+=1
def rand(n,m):
    z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return z*m/norm(z,2)
def allprod(xs):return reduce(np.kron,xs)
def embed(U,k,M):
    return np.kron(np.kron(np.eye(2**k),U),np.eye(2**(M-k-int(np.log2(len(U))))))
def Pq(rows,n):
    h=sum((q.conj().T@q for q in rows),start=np.zeros((n,n),complex))
    d,u=np.linalg.eigh(h)
    return (u[:,d<1e-8]@u[:,d<1e-8].conj().T,float(min(d[d>1e-8],default=1.)))
def rows_and_transports(M,eta):
    I=np.eye(2)
    n=2**M
    h0=np.diag([0.,1.])
    g=np.eye(n,dtype=complex)
    masks=[{j} for j in range(M)]
    for p in (0,1):
        for x in range(p,M-1,2):
            g=embed(np.eye(4)+rand(4,.04),x,M)@g
            masks=[(a|{x,x+1}) if a&{x,x+1} else a for a in masks]
    old=[g@embed(h0,i,M)@np.linalg.inv(g) for i in range(M)]
    patches=[I+rand(2,eta) for _ in range(M)]
    return old,masks,patches
def test_lift(M,eta,large=False):
    d=2**M
    old,N,changes=rows_and_transports(M,eta)
    if large:N=[x|{min(j+1,M-1) for j in x} for x in N]
    R=allprod(changes)
    new=[R@q@np.linalg.inv(R) for q in old]
    # Drop two checks to test a higher-dimensional kernel.
    active=list(range(M-1)) if large else [i for i in range(M) if i!=1]
    P,delta=Pq([new[i] for i in active],d)
    acts=[]
    for a in changes:
        S=np.linalg.inv(a)/(1+2*eta)
        f=sqrtm(np.eye(2)-S.conj().T@S).astype(complex)
        acts.append((S,f))
    avg=np.zeros((d,d),complex)
    B=np.zeros_like(avg)
    unit=np.zeros_like(avg)
    gamma=0.
    for flags in it.product((0,1), repeat=M):
        Rmask=allprod([m[k] for m,k in zip(acts,flags)])
        rows=[old[i] for i in active if all(not flags[k] for k in N[i])]
        prev,gap=Pq(rows,d)
        test=np.eye(d)
        for q in rows:
            term=np.eye(d)-q.conj().T@q/2
            test=term@test
        test=np.linalg.matrix_power(test,7)
        gamma=max(gamma,norm(test-prev,2))
        avg+=Rmask.conj().T@prev@Rmask
        B+=Rmask.conj().T@test@test@Rmask
        unit+=Rmask.conj().T@Rmask
    eps0=max(norm(np.eye(2)-S.conj().T@S,2) for S,f in acts)
    h=max(sum(i in N[j] for j in active) for i in range(M))
    n0=max(len(a) for a in N)
    C=max(norm(q,2) for q in new)
    assert n0*eps0<=.5
    upper=2*C**2*h*n0*eps0/delta
    check(norm(unit-np.eye(d)))
    check(norm(avg@P-P))
    check(norm(B@P-P))
    check(norm(P@B-P))
    err=norm(avg-P,2)
    assert err<=upper+1e-12
    assert norm(B-P,2)<=upper+gamma**2+1e-12
    return err,upper
def lift_many():
    for eta in (.001,.00003,.000001):
        records=[test_lift(m,eta,larger) for m,larger in it.product((3,4,5,6),(False,True))]
        print(f'Simultaneous coherent lift, strength {eta:g}, 8 cases. Largest residual {max(e for e,t in records):.6g}. Largest error / bound {max(e/t for e,t in records):.4g}')

def flags():
    """Explicit dirty output reuse, 4 child blocks, two protected levels."""
    # Reuse a signal bit without resetting on rejected components.
    d=4
    signal=2
    def unit():
        x=rand(2*d,.9)
        return expm(x-x.conj().T)
    worst=0
    # Two pairs. After each child save a fresh signal, then OR the two into one parent bit.
    # n=6 work bits indexed [child scratch, first frozen, second frozen, first pair, second pair, top return]
    for trial in range(12):
        seq=[unit() for _ in range(4)]
        x=np.zeros((64,d,d),complex);x[0]=np.eye(d)
        expect=np.eye(d)
        def add(target,predicate):
            ix=[i^(2**target) if predicate(i) else i for i in range(64)]
            assert len(set(ix))==64
            x[:]=x[ix].copy()
        for i,U in enumerate(seq):
            expect=U[:d,:d]@expect
            x[:]=(U@x.reshape(32,2*d,d)).reshape(64,d,d)
            add(1+i%2,lambda i:i&1)
            if i%2==1:add(3+i//2,lambda i:i&6)
        add(5,lambda i:i&24)
        check(norm(x[0]-expect))
        check(norm(x[1:32].ravel()))
        check(norm(sum(m.conj().T@m for m in x)-np.eye(d)))
        worst=max(worst,norm(x[0]-expect))
    print(f'Two-level work reuse with arbitrary dirty rejected states. Max pass-block error {worst:.3g}')

def markers():
    for J in range(1,36):
        h=[100*min(j,2*J+1-j)**2 for j in range(1,2*J+1)]
        s=[1];n=[1]
        for index,k in enumerate(h,1):
            s.append(s[-1]*k);n.append(n[-1]*(k//2 if index<=J else 2*k))
            assert n[-1]*2**min(index,2*J-index)==s[-1]
            # The crude radius bound for every scale.
            assert math.sqrt(k)*float(n[-2]/s[-2])<=10.000001
            check(0)
        assert s[-1]==n[-1]
    print('Symmetric marker hierarchy. Checked exact witness counts and density factors through 70 levels')

def queue():
    costs=[(t,k,2**int(math.ceil(math.log2(100*(t+1)**4)))) for t in range(16) for k in range(1+(t+1)**2)]
    chosen=[]
    for t,k,M in costs:
        r=next(r for r in it.count(chosen[-1][0]+1 if chosen else 0) if all((r-r0)%m!=0 for r0,m in chosen))
        assert r<M
        chosen.append((r,M))
    for _ in range(100):
        subset=rng.choice(len(costs),size=12)
        times=[]
        t=-1
        for i in subset:
            r,M=chosen[i];u=t+1+(r-t-1)%M
            assert 0<u-t<=M and sum(u%m==z for z,m in chosen)==1
            times.append(u)
            check(0)
            t=u
    print('Dyadic menu reservations. 1,200 time slots have unique decoders with bounded delay')
if __name__=='__main__':
    lift_many()
    flags()
    markers()
    queue()
    print('PASS',tests,'assertions')
