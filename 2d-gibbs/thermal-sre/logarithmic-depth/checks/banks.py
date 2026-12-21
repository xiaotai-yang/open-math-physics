"""Matrix and permutation checks for two mobile work regions. No measurement is simulated."""
import numpy as np
from scipy.linalg import expm,norm,eigh
from itertools import product
from functools import reduce
from collections import Counter
rng=np.random.default_rng(2917)
tests=0
def check(b):
    global tests
    assert b
    tests+=1
def perm_test():
    for q in (2,3,4,5):
        def line(pred,pad):
            if len(pred)<3:return int(all(pred))%q
            a=[int(z) for z in pad]
            def it(start):
                keep=a.copy()
                if start:a[0]=(a[0]+pred[0]*pred[1])%q
                for i in range(1,len(a)):a[i]=(a[i]+pred[i+1]*a[i-1])%q
                out=a[-1]*pred[-1]%q
                for i in range(len(a)-1,0,-1):a[i]=(a[i]-pred[i+1]*a[i-1])%q
                if start:a[0]=(a[0]-pred[0]*pred[1])%q
                assert keep==a
                return out
            return (it(True)-it(False))%q
        for _ in range(450):
            s=int(rng.integers(3,10));w=int(rng.integers(4,15))
            data=rng.integers(0,q,(s,w))
            if rng.random()<.6:data[:,0]=0
            if rng.random()<.3:data[:,1:]=0
            init=data.copy()
            pad=lambda l:rng.integers(0,q,l-2)
            d=int(rng.integers(0,q))
            first=line((data[:,0]==0).astype(int),pad(s))
            def gate(d):
                inc=[line((r[1:]==0).astype(int),pad(w-1)) for r in data]
                data[:,0]=(data[:,0]+inc)%q
                v=d*line((data[:,0]==1).astype(int),pad(s))%q
                data[:,0]=(data[:,0]-inc)%q
                return v
            check((gate((d+first)%q)-gate(d))%q==int(not init.any()))
            check(np.array_equal(init,data))
    print('1,800 rectangular all-zero controls with arbitrary temporary letters, q in {2,3,4,5}')
def guards():
    for q in (2,3,4):
        m=2
        xs=list(product(range(q),repeat=m))
        add=lambda x,v:tuple((a+b)%q for a,b in zip(x,v))
        bound=q**(-m)+1/q
        worst=0.
        for x,y in product(xs,xs):
            if not any(x) and not any(y):continue
            count=0
            for r,s in product(xs,xs):
                y1=add(y,r) if any(x) else y
                x1=add(x,s) if any(y1) else x
                if not x1[-1]:count+=1
            prob=count/q**(2*m)
            worst=max(worst,prob)
            check(prob<=bound+1e-13)
        print(f'Guard transfer q={q}. Worst bad-word acceptance {worst:.6f}, upper estimate {bound:.6f}')
def overlap():
    def rand(d):
        x=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        return x/norm(x,2)
    def embed(U,i,n):return np.kron(np.kron(np.eye(2**i),U),np.eye(2**(n-i-int(np.log2(len(U))))))
    n=6
    d=2**n
    I=np.eye(d)
    W=I
    for p in (0,1):
        for j in range(p,n-1,2):
            W=embed(np.eye(4)+.15*rand(4),j,n)@W
    Winv=np.linalg.inv(W)
    terms=[W@embed(np.diag([0.,1.]),i,n)@Winv for i in range(n)]
    terms=[v.conj().T@v for v in terms]
    PA=sum(terms[:-1]);PB=sum(terms[1:]);H0=sum(terms[1:-1]);H=sum(terms)
    def kernel(h):
        w,u=eigh(h)
        z=u[:,w<1e-9]
        return z@z.conj().T
    A=kernel(PA);B=kernel(PB);P=kernel(H)
    for t in (.1,.44,1.2,3.7):
        V=expm(1j*t*PB)@expm(-1j*t*H0)@expm(1j*t*PA)
        check(norm(B@V@A-B@A,2)<1e-11)
    check(norm(A@P-P)<1e-11 and norm(B@P-P)<1e-11)
    values=[norm(np.linalg.matrix_power(B@A,i)-P,2) for i in (1,2,3,5)]
    check(values[0]<1 and values[-1]<values[0])
    print('Overlapping sublist projector errors, 1/2/3/5 pairs',','.join('%.3g'%x for x in values))
def mobile():
    # Local coordinates at a boundary between applications. Include an entangled reference.
    m=4;n=3
    u=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    u=expm(.4j*(u+u.conj().T))
    x=rng.normal(size=(n,m,2))+1j*rng.normal(size=(n,m,2))
    x/=norm(x.ravel())
    # Both physical banks blank. Nonblank tape in first bank interchanged with second.
    phys=np.zeros((n,m,m,2),complex)
    phys[:,:,0,:]=x
    moved=phys.swapaxes(1,2).copy()
    moved=np.einsum('ij,jklp->iklp',u,moved)
    expect=np.zeros_like(moved)
    expect[:,0,:,:]=np.einsum('ij,jkp->ikp',u,x)
    check(norm((moved-expect).ravel())<1e-14)
    print('Physical program swap with entangled data and external reference checked')
def words():
    # Two-sided insertions, split into consecutive subsequences of dressed operations.
    for t in range(25):
        n=8
        def unit():
            a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
            return expm(.2*(a-a.conj().T))
        events=[(int(rng.integers(3)),unit()) for _ in range(17)]
        def word(kept):
            mat=np.eye(n)
            for j,(k,U) in enumerate(events):
                if k==0:mat=U@mat@U.conj().T
                elif j in kept:mat=U@mat if k==1 else mat@U
            return mat
        order=[j for j,(k,U) in enumerate(events) if k==1][::-1]+[j for j,(k,U) in enumerate(events) if k==2]
        full=word(set(order))
        pieces=reduce(lambda a,b:a@b,(word(set(order[k:k+3])) for k in range(0,len(order),3)))
        check(norm(full-pieces,2)<1e-11)
        x=np.eye(n,dtype=complex)
        prev=set()
        for b in range(3):
            nxt=prev|set(order[b::3])
            x=word(nxt)@word(prev).conj().T@x
            prev=nxt
        check(norm(x-full,2)<1e-11)
    print('25 noncommuting two-sided words, splitting and incremental ratios checked')
if __name__=='__main__':
    perm_test()
    guards()
    overlap()
    mobile()
    words()
    print('PASS',tests,'assertions')
