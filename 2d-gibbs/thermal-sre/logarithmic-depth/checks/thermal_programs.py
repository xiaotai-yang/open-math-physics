"""Finite checks of the series and instruction rules used by near.tex.
No result here establishes a uniform bound or its dependence on size.
"""
import itertools as it
import math
from fractions import Fraction as F
from collections import Counter
from functools import reduce
import numpy as np
from scipy.linalg import eigh, expm

rng=np.random.default_rng(113159)
checks=0
def check(err, threshold=2e-11):
    global checks
    assert abs(err)<threshold, (err,threshold)
    checks+=1

def random_h(d, scale=.25):
    x=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    y=x+x.conj().T
    return y*(scale/np.linalg.norm(y,2))

def kron(*m):return reduce(np.kron,m)
def comm(x,y): return x@y-y@x
def propagator(h):
    eig,u=eigh(h)
    diff=eig[:,None]-eig[None,:]
    def flow(t,x):
        return u@(np.exp(1j*t*diff)*(u.conj().T@x@u))@u.conj().T
    return flow
def rule(n):
    x,w=np.polynomial.legendre.leggauss(n)
    return list(zip((1+x)/2,w/2))

def shell_check():
    """Full four-spin noncommuting matrices with a two-step path."""
    eye=np.eye(2)
    P=kron(random_h(2),eye,eye,eye)
    Q=kron(eye,eye,random_h(4))
    terms=[({j,j+1},kron(np.eye(2**j),random_h(4),np.eye(2**(2-j)))) for j in range(2)]
    terms.extend([({j},kron(np.eye(2**j),random_h(2),np.eye(2**(3-j)))) for j in (1,2,3)])
    D=sum(v for supp,v in terms)
    flow=propagator(D)
    fp=propagator(D+Q)
    panels=rule(7)
    flows={}
    def path(sigma,x,X,p,k):
        if k==0:return comm(p,flow(-sigma*x,Q))
        check(np.linalg.norm(comm(p,Q)))
        hits=[(s,h) for s,h in terms if s&X]
        if tuple(sorted(X)) not in flows:
            flows[tuple(sorted(X))]=propagator(D-sum(h for _,h in hits))
        red=flows[tuple(sorted(X))]
        return -1j*sigma*x*sum(w*red(sigma*(x*u-x),
                    comm(p,sum(path(sigma,x*u,s,h,k-1) for s,h in hits))) for u,w in panels)
    largest=0
    for t,sgn in it.product((.54,1.13),(-1,1)):
        direct=fp(sgn*t,P)-flow(sgn*t,P)
        assert np.linalg.norm(direct)>1e-8
        for k in range(3):
            value=-1j*sgn*t*sum(w*fp(sgn*t*(1-u),
                  flow(sgn*t*u,path(sgn,t*u,{0},P,k))) for u,w in panels)
            err=np.linalg.norm(direct-value,2)
            largest=max(err,largest)
            check(err)
    print(f'Duhamel and nested insertion identities, both time orientations and 0 to 2 steps. Max error {largest:.3g}')

def tied_check():
    """Exact rational comparison of labelled time slots and stable-sort probabilities."""
    candidates=tuple(it.product(range(3),range(2)))
    r=[0,0,1]
    key=lambda e:(r[e[0]],e[1])
    cases=0
    for m in range(6):
        counts=Counter(tuple(sorted(inp,key=key)) for inp in it.product(candidates,repeat=m))
        for out,count in counts.items():
            prob=F(count,len(candidates)**m)
            expected=F(math.factorial(m),len(candidates)**m)
            ratio=F(3**m,math.factorial(m))
            integral=F(1,2**m)
            for _,group in it.groupby(out,key=key):
                group=list(group)
                expected/=math.factorial(len(group))
                power=0
                for i,(anchor,cell) in enumerate(group,1):
                    power+= (anchor+1+cell)%3
                    integral/=i+power
                    ratio*=F(i,i+power)
            check(int(prob!=expected))
            check(int(integral!=prob*ratio))
            cases+=1
    print(f'Tied time bins and cumulative moments. {cases} exact rational cases, including repeated identical terms')

def residual_check():
    """Check matrix Taylor coefficients of the actual residual, without finite differences."""
    hs=[random_h(8,.6) for _ in range(3)]
    def formula(p):
        if p==2:return [(x,.5) for x in hs+list(reversed(hs))]
        f=formula(p-2)
        a=1/(2-2**(1/(p-1)))
        return [(x,c*w) for w in (a,1-2*a,a) for x,c in f]
    for p in (2,4,6,8):
        c=[np.eye(8,dtype=complex)]+[np.zeros((8,8),complex) for _ in range(p+1)]
        for term,b in formula(p):
            expc=[np.eye(8,dtype=complex)]
            for j in range(1,p+2):expc.append((1j*b/j)*term@expc[-1])
            c=[sum(c[i]@expc[n-i] for i in range(n+1)) for n in range(p+2)]
        a=[1j*sum(hs)@c[j]-(j+1)*c[j+1] for j in range(p+1)]
        f=[sum(c[i].conj().T@a[n-i] for i in range(n+1)) for n in range(p+1)]
        err=max(np.linalg.norm(x,2) for x in f[:p])
        check(err,1e-9)
        print(f'Formula order {p}. Largest canceled residual coefficient {err:.3g}. First retained {np.linalg.norm(f[p],2):.3g}')

def scalar_table():
    """Check moment separation with repeated endpoint and two time variables."""
    m=rule(14)
    worst=0.
    for _ in range(20):
        x0,y0=rng.uniform(0,1,2)
        h=.17
        a,b,c=map(int,rng.integers(0,8,3))
        def moment(v):return np.exp(-np.cosh(v+.5j))
        M=sum(w*z*u**(a+b+2)*v**(c+1)*moment(x0+y0+h*(u+v)) for u,w in m for v,z in m)
        separated=h**(a+b+c+5)*M/((a+1)*(b+1)*(c+1))
        def endpoint(u,j):return h*u*sum(w*(h*u*t)**j for t,w in m)
        direct=h*h*sum(w*z*endpoint(u,a)*endpoint(u,b)*endpoint(v,c)*moment(x0+y0+h*(u+v)) for u,w in m for v,z in m)
        err=abs(separated-direct)/max(1e-300,abs(direct))
        check(err,2e-12)
        worst=max(worst,err)
    print(f'Variable-endpoint factorization with two coincident lengths. Max relative error {worst:.3g}')

def stream_check():
    for side in (2,4,9,16):
        for length in (2,7,43):
            b=12
            seen={}
            for row in range(side):
                for col in range(side):
                    seen[row,col]=[(b*i+row+col,i) for i in range(length)]
            for (row,col),times in seen.items():
                for dx,dy in it.product(range(-4,5),repeat=2):
                    if (row+dy,col+dx) in seen:
                        nbr=seen[row+dy,col+dx]
                        assert all(times[i][0]<nbr[i+1][0] for i in range(length-1))
                if row+1<side:
                    assert [(t+1,i) for t,i in seen[row,side-1]]==seen[row+1,side-1]
            check(0)
    print('Reversible broadcast timing. All 12 layouts preserve neighboring order and equal merge times')

if __name__=='__main__':
    shell_check()
    tied_check()
    residual_check()
    scalar_table()
    stream_check()
    print('PASS',checks,'assertions')
