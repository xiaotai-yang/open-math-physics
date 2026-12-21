"""Finite checks of the sparse-word code and the exact count-preserving split."""
import numpy as np
from itertools import product
from functools import reduce
from scipy.linalg import norm
from collections import Counter
import math
rng=np.random.default_rng(1381)
checks=0
def check(value):
    global checks
    assert value
    checks+=1
def word(q,m,x):
    digits=[]
    for _ in range(m):
        x,u=divmod(x,q)
        digits.append(u)
    return tuple(digits[::-1])
def num(q,v):
    out=0
    for d in v:out=out*q+d
    return out
def histogram(q,tup):
    return tuple(tup.count(i) for i in range(q))
def histograms(q,m):
    # Reorder each suffix length only by permuting its contiguous subintervals.
    v=[[x] for x in range(q)]
    sequences=[list(range(q))]
    for l in range(2,m+1):
        pieces=[]
        for lead in range(q):
            for g in v: pieces.append([lead*q**(l-1)+x for x in g])
        order=sorted(range(len(pieces)),key=lambda i:(-max(histogram(q,word(q,l,pieces[i][0]))),histogram(q,word(q,l,pieces[i][0]))))
        # Verify the adjacent-swap decomposition via the stated three reversals.
        idx=list(range(len(pieces)))
        arr=sum(pieces,[])
        for i,g in enumerate(order):
            j=idx.index(g)
            while j>i:
                a=sum(len(pieces[f]) for f in idx[:j-1])
                b=a+len(pieces[idx[j-1]])
                c=b+len(pieces[idx[j]])
                for start,end in ((a,b),(b,c),(a,c)):arr[start:end]=arr[start:end][::-1]
                idx[j-1],idx[j]=idx[j],idx[j-1]
                j-=1
        assert arr==sum([pieces[i] for i in order],[])
        v=[]
        for i in order:
            if v and histogram(q,word(q,l,pieces[i][0]))==histogram(q,word(q,l,v[-1][0])):v[-1]+=pieces[i]
            else:v.append(pieces[i])
        assert len(v)==math.comb(q+l-1,l)
        assert sorted(arr)==list(range(q**l))
        sequences.append(arr)
    return {x:i for i,x in enumerate(sequences[-1])}
def exhaustive():
    for q,m in ((2,14),(3,9),(4,7)):
        seq=histograms(q,m-1)
        count=0;allout=set()
        for x in product(range(q),repeat=m):
            y=tuple((v-x[0])%q for v in x[1:])
            h=histogram(q,y)
            maj=h.index(max(h)) if max(h)>(m-1)/2 else 0
            op=(x[0]+maj)%q
            key=op,seq[num(q,y)]
            assert key not in allout
            allout.add(key)
            if sum(v!=0 for v in x)<=1:
                check(op==0 and key[1]<q**(m-m//3))
                count+=1
        # Reservation of the first letter supplies the interval comparisons on the promised sector.
        print(f'Histogram movement, q={q}, length {m}. Verified {count} promised images and {len(allout)} injective images of the abstract histogram permutation')
def charge():
    for h in (2,3,4,7,19):
        x=np.arange(4*h)
        z=(-1.)**(x//h)
        p=np.diag((1+z)*.5)
        eye=np.eye(len(x))
        q=eye-p
        X=rng.normal(size=eye.shape)+1j*rng.normal(size=eye.shape)
        X[np.abs(x[:,None]-x)>=h]=0
        X*=.09/norm(X,2)
        a=p@X@p+q@X@q
        b=p@X@q
        c=q@X@p
        check(norm(X-a-b-c)<1e-12)
        check(norm(b@b)+norm(c@c)<1e-12)
        prod=(eye+a)@(eye+b)@(eye+c)
        check(norm(prod-eye-X-a@b-a@c-b@c-a@b@c)<1e-12)
        inv=np.linalg.inv(prod)
        check(norm(inv-(eye-c)@(eye-b)@np.linalg.inv(eye+a))<1e-11)
        for v in (a,b,c):
            d=np.linalg.inv(eye+v)
            check(np.max(np.abs(d[np.abs(x[:,None]-x)>=h]))<1e-13)
        f=np.fft.fft(z[:2*h])/(2*h)
        rec=np.exp(1j*np.pi*np.outer(x,np.arange(2*h))/h)@f
        check(norm(z-rec)<1e-11)
        print('Band width',h,'complete split error',format(norm(prod-eye-X),'0.3g'), 'single inverse tails exactly zero to tolerance')
def timing():
    for m in (2,4,16,128,1024):
        for case in range(12):
            mods=2**rng.integers(0,int(math.log2(m))+1,size=128)
            r=[int(rng.integers(n)) for n in mods]
            a=np.arange(2*max(mods)+1,dtype=np.int64)
            for modulus,residue in zip(mods,r):
                a=a+(residue-a)%modulus+1
            M=max(mods)
            check((np.diff(a[:M+1])!=0).sum()==1)
            check(np.array_equal(a[:M+1]+M,a[M:]))
    print('One-jump time composition checked on 60 sequences of 128 reservations')
if __name__=='__main__':
    exhaustive()
    charge()
    timing()
    print('PASS',checks,'specified checks, plus exhaustive sorting and permutation assertions')
