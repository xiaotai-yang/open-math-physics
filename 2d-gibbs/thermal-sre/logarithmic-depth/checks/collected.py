"""Exact integer coefficient test of the connected inverse-layer construction.

A matrix is a sum in the real Pauli basis X^a Z^b; the signs include the
commutators. Integer coefficients therefore give exact comparisons.
"""
from collections import Counter,defaultdict
import itertools as it
import random
from dataclasses import dataclass
from functools import reduce

rng=random.Random(6975)
zero=(0,0)
def multiply(x,y):
    # X^a Z^b X^c Z^d = (-1)^(b dot c) X^(a+c) Z^(b+d)
    return ((x[0]^y[0],x[1]^y[1]),-1 if (x[1]&y[0]).bit_count()%2 else 1)

@dataclass(frozen=True)
class Word:
    d:int
    squares:frozenset
    op:tuple
    c:int
    def anchor(self):
        return tuple(min(p[i] for p in self.squares) for i in (0,1))
    def box(self,t):
        return tuple((x//t)*t+t-1 for x in self.anchor())
    def with_corner(self,t,sign):
        return Word(self.d,self.squares|{self.box(t)},self.op,sign*self.c)
    def folded(self):
        return (self.d,self.squares,self.op)
    def span(self):
        return max(1+max(p[i] for p in self.squares)-min(p[i] for p in self.squares) for i in (0,1))

def multblock(words):
    op=zero;s=1;f=frozenset();d=0
    for w in words:
        d+=w.d;f=f|w.squares
        op,z=multiply(op,w.op);s*=w.c*z
    return Word(d,f,op,s)
def collapse(words):
    collect=Counter()
    for w in words:collect[w.folded()]+=w.c
    return [Word(*key,c) for key,c in collect.items() if c!=0]
def compatible(words,cap,occupied=frozenset(),start=0):
    yield ()
    for i in range(start,len(words)):
        w=words[i]
        if w.d<=cap and not(w.squares & occupied):
            for rec in compatible(words,cap-w.d,occupied|w.squares,i+1):
                yield (w,)+rec
def grouped(lists,cap):
    if len(lists)==0:
        yield ()
        return
    yield from grouped(lists[1:],cap)
    for w in lists[0]:
        if w.d<=cap:
            for rec in grouped(lists[1:],cap-w.d):
                yield (w,)+rec

def poly(xs):
    temp=Counter()
    for terms in xs:
        w=multblock(terms)
        temp[w.d,w.op]+=w.c
    return {k:v for k,v in temp.items() if v}
def mul(P,Q,cap):
    result=Counter()
    for (d,a),x in P.items():
        for (p,b),y in Q.items():
            if d+p<=cap:
                c,s=multiply(a,b)
                result[d+p,c]+=s*x*y
    return {k:v for k,v in result.items() if v}
def connected(words):
    if not words:return False
    covered=set(words[0].squares)
    for _ in range(len(words)-1):
        for w in words:
            if covered&w.squares: covered.update(w.squares)
    return all(w.squares<=covered for w in words)
def degree(xs):return sum(w.d for w in xs)

def step(t,old,gates,cap):
    boxes=defaultdict(list)
    for w in old:
        assert w.d>=t
        if w.d<2*t:boxes[w.box(t)].append(w.with_corner(t,-1))
    K=[boxes[q] for q in sorted(boxes)]
    expected=mul(mul(poly(grouped(gates,cap)),poly(compatible(old,cap)),cap),poly(grouped(K,cap)),cap)
    candidates=[]
    cornercontacts=0
    for r in grouped(gates,cap):
        for b in compatible(old,cap-degree(r)):
            b1=tuple(w.with_corner(t,1) if w.d<2*t else w for w in b)
            if any(x.squares&y.squares for x,y in it.combinations(b1,2)):cornercontacts+=1
            for a in grouped(K,cap-degree(r)-degree(b)):
                selected=r+b1+a
                if connected(selected):
                    word=multblock(selected)
                    assert word.span()<=3*word.d
                    candidates.append(word)
    new=collapse(candidates)
    assert all(w.d>=2*t for w in new)
    assert poly(compatible(new,cap))==expected
    return new,cornercontacts,len(expected)

def trial(cap):
    original=[[(0,0)], [(1,0)], [(2,0),(2,1)],[(2,1),(3,1)]]
    def data(points,at):
        mask=sum(1<<(x+6*y) for x,y in points)
        def one(n):
            a,b=[rng.randrange(1,2**12)&mask for _ in range(2)]
            if not a|b:b=mask
            return Word(n,frozenset(points),(a,b),rng.choice([-2,-1,1,2]))
        return [one(at),one(at+rng.randint(1,3))]
    old=[];checks=[]
    for t in [1,2,4,8]:
        if t==1:gs=[data(q,2) for q in original]
        elif t==2:gs=[data([(1,0),(2,0)],4),data([(0,0),(0,1)],4)]
        elif t==4:gs=[data([(2,0),(3,0)],8)]
        else:gs=[]
        old,contacts,n=step(t,old,gs,cap)
        checks.append((len(old),contacts,n))
    return checks
if __name__=='__main__':
    for cap,reps in ((12,16),(16,8),(20,3)):
        result=[trial(cap) for _ in range(reps)]
        hits=sum(sum(c for n,c,q in row) for row in result)
        assert hits>0
        print('Degree cap',cap,', trials',reps,', max labels',max(n for row in result for n,c,q in row),', old-component contacts caused by marks',hits)
    print('PASS. All truncated products agree exactly over integer Pauli coefficients. All surviving components meet the new degree bound.')
