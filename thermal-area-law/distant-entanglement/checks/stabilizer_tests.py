"""Small binary-code and Clifford checks for the distillation obstruction.

The tests enumerate finite-dimensional identities, not arbitrary-size protocols.
numpy is the only dependency.
"""
from collections import Counter
from itertools import combinations, product
from math import sqrt
import numpy as np

q_star = sqrt(2)-1
rng = np.random.default_rng(88402)

def parity(i):
    return int(i).bit_count() & 1

def dot(i,j):
    return parity(i & j)

def span(rows):
    out=[0]
    for j in rows:
        if j in out:
            continue
        out+= [j^a for a in out]
    return out

def commutes(x,rows):
    return all(not dot(x,j) for j in rows)

def extend(C,x,y,m):
    """Return a maximal self-orthogonal space in the orthogonal complement of x,y."""
    assert m%2==0 and dot(x,y)==1 and not parity(x) and not parity(y)
    W=list(C)
    while len(W)<1<<(m//2-1):
        a=next(i for i in range(1,1<<m) if not parity(i) and i not in W
               and commutes(i,W+[x,y]))
        W += [a^j for j in W]
    return W

def rref_subspaces(m,dim):
    """Binary column indices go from the least significant to the most significant."""
    for piv in combinations(range(m),dim):
        free=[(r,k) for r,p in enumerate(piv) for k in range(p+1,m) if k not in piv]
        for bits in product([0,1],repeat=len(free)):
            row=[1<<p for p in piv]
            for (r,k),b in zip(free,bits):
                row[r] |= b<<k
            if all(commutes(j,row) for j in row):
                yield row

def summed(v,cols,q):
    return sum(q**(i^v).bit_count() for i in cols)

def likelihoods(C,m,logs,q):
    numer=np.zeros((1<<m,4))
    for col,x in enumerate(logs):
        for y in C:
            numer[x^y,col]=q**(x^y).bit_count()
    n=1
    while n < 1<<m:
        d=numer.reshape(-1,2,n,4)
        plus=d[:,0]+d[:,1]
        d[:,1]=d[:,0]-d[:,1]
        d[:,0]=plus
        n*=2
    assert numer[:,0].min()>0
    return np.abs(numer[:,1:]/numer[:,0,None])

def maximal_tests():
    for m in [4,6,8]:
        k=m//2-1
        count=0
        examples=Counter()
        worst=0.
        for row in rref_subspaces(m,k):
            C=span(row)
            if (1<<m)-1 not in C:
                continue
            choices=[i for i in range(1,1<<m) if i not in C and commutes(i,row)]
            x=choices[0]
            y=next(j for j in choices if dot(j,x))
            logs=(0,x,y,x^y)
            assert len(set(u^c for c in C for u in logs))==1<<(k+2)
            for q in (0.1,0.3,q_star):
                ratios=likelihoods(C,m,logs,q)
                assert (ratios-ratios[0]).max()<1e-10
                assert ratios.sum(axis=1).max()<=1+1e-10
                if q==q_star:
                    worst=max(worst, abs(ratios[0].sum()-1.))
                    examples[round(ratios[0,0],5)] += 1
            count+=1
        print(f"length {m}, {count} maximal codes with the all-ones vector, "
              f"all sign masks at three parameters, critical residual {worst:.3g}")

def random_tests():
    worst=0
    for _ in range(350):
        m=2*int(rng.integers(2,8))
        def pick(pred):
            return next(int(i) for i in rng.permutation(1<<m) if pred(int(i)))
        x=pick(lambda i: 0<i<(1<<m)-1 and not parity(i))
        y=pick(lambda i: not parity(i) and dot(i,x))
        C=[0]
        for _ in range(rng.integers(0,m//2)):
            z=pick(lambda i: not parity(i) and i not in C and commutes(i,C+[x,y]))
            C += [z^i for i in C]
        D=extend(C,x,y,m)
        assert (1<<m)-1 in D
        # Independently chosen site strengths and signs.
        z=rng.uniform(-q_star,q_star,size=m)
        vals=np.array([1.])
        for t in z:
            vals=np.concatenate((vals,t*vals))
        h=[x,y,x^y]
        obs=[abs(sum(vals[i^j] for i in C)/sum(vals[C])) for j in h]
        upp=[summed(j,D,q_star)/summed(0,D,q_star) for j in h]
        assert max(a-b for a,b in zip(obs,upp))<1e-11
        assert abs(sum(upp)-1)<1e-10
        worst=max(worst,sum(obs))
    print(f"350 irregular code and sign tests, largest observed three-coefficient sum {worst:.8f}")

def threshold():
    # Project the two laboratories onto equal fermion parity for four raw modes.
    # On the three logical Paulis every correlation is 2 q^2/(1+q^4).
    for q in [0.3,q_star,0.43,0.7]:
        s=6*q*q/(1+q**4)
        assert (q>q_star)==(s>1+1e-10)
        print(f"four rows at q={q:.8f}, Bell fraction {(1+s)/4:.8f}")

def spectrum():
    # Uniform independent signs on raw rows, with the zeroth sign shared.
    # The joint K_i statistics include all powers, not just the second moment.
    m=12
    p=.32
    weights=np.array([p**(i.bit_count()+parity(i)) for i in range(1<<m)])
    phases=np.array([(-1)**(i.bit_count()*(i.bit_count()-1)//2) for i in range(1<<m)])
    def fwht(v):
        x=v.copy()
        for j in range(m):
            w=x.reshape(-1,2,1<<j)
            s=w[:,0]+w[:,1]
            w[:,1]=w[:,0]-w[:,1]
            w[:,0]=s
        return x/len(x)
    diag=fwht(weights)
    trans=fwht(weights*phases)
    assert diag.min()>0 and trans.min()<0
    print(f"m={m} at q={p}, log negativity {np.log(np.abs(trans).sum()):.8g}, "
          f"lowest PT eigenvalue {trans.min():.8g}")

if __name__=='__main__':
    maximal_tests()
    random_tests()
    threshold()
    spectrum()
