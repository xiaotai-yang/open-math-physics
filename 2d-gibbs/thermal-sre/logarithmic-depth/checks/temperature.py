"""Checks for temperature.tex, including Pauli strings on the original square.
The coupled spin calculation uses an open square. The circuit inequality
and the counting arguments are analytical statements in the manuscript.
"""
import math
from functools import reduce
from collections import Counter
from itertools import product,combinations
import numpy as np
from scipy.linalg import eigh, norm, svdvals
rng=np.random.default_rng(36)
checks=0
def check(x):
    global checks
    assert x
    checks+=1
def kron(*x):return reduce(np.kron,x)
def xorall(items):
    s=set()
    for x in items:s.symmetric_difference_update(x)
    return s
def around(S,d,L):
    return {((x+i)%L,(y+j)%L) for x,y in S for i in range(-d,d+1) for j in range(abs(i)-d,d+1-abs(i))}
def geometry(r):
    L=64*r
    def sq(x,y):
        return {((x+i)%L,(y+j)%L) for i,j in product(range(2),repeat=2)}
    def star(u,v):return sq(u+v,u-v)
    def face(u,v):return sq(u+v+1,u-v)
    def edge(x,y):
        return next(iter(star(*x)&star(*y)))
    def string(sgn):
        path=[(0,sgn*j) for j in range(4*r+1)]
        path.extend((j,sgn*4*r) for j in range(1,8*r+1))
        path.extend((8*r,sgn*j) for j in range(4*r-1,-1,-1))
        return {edge(p,q) for p,q in zip(path,path[1:])}
    top,bottom=string(1),string(-1)
    Zprod=xorall(face(i,j) for i in range(8*r) for j in range(-4*r,4*r))
    Xprod=xorall(star(i,j) for i,j in product(range(-2*r,2*r+1),repeat=2))
    check(Zprod==top^bottom)
    check(len(top&Xprod)==len(bottom&Xprod)==1)
    check(not(around(top,r,L)&around(bottom,r,L)&around(Xprod,r,L)))
    check(len(top)==len(bottom)==16*r)
    check(len(Xprod)==16*r+4)
    return len(Xprod)
def ranks(L,w):
    def checkop(x,y):
        sites=[(x+i)%L+L*((y+j)%L) for i,j in product(range(2),repeat=2)]
        b=sum(2**i for i in sites)
        return b if (x+y)%2==0 else b<<(L**2)
    stabilizers=[checkop(x,y) for x,y in product(range(L),repeat=2)]
    basis={}
    for row in stabilizers:
        while row:
            k=row.bit_length()
            if k not in basis:
                basis[k]=row
                break
            row^=basis[k]
    check(len(basis)==L*L-2)
    # Independent single-site X-error set: greedily keep disjoint flipped Z checks.
    hits=set();M=0
    for x,y in product(range(L),repeat=2):
        adj={((x-i)%L,(y-j)%L) for i,j in product(range(2),repeat=2) if (x-i+y-j)%2==1}
        if not hits&adj:
            hits.update(adj);M+=1
    check(M>=L*L/8)
    incidence=Counter()
    for x,y in product(range(L),repeat=2):
        for i,j in product(range(w+1),repeat=2):incidence[((x+i)%L,(y+j)%L)]+=1
    check(set(incidence.values())=={(w+1)**2})
    return M
def spins(w):
    """Open, all translates of a window, including partial overlaps."""
    L=3;d=2**(L*L)
    I=np.eye(2)
    X=np.array([[0.,1.],[1.,0.]])
    Z=np.diag([1.,-1.])
    def op(letters,positions):return kron(*(letters if z in positions else I for z in range(9)))
    def cell(x,y):return {x+i+L*(y+j) for i,j in product(range(2),repeat=2)}
    def pauli(x,y):return X if (x+y)%2==0 else Z
    loc=list(product(range(L-1),repeat=2))
    st={z:op(pauli(*z),cell(*z)) for z in loc}
    single={z:op(pauli(*z),[z[0]+z[1]*L]) for z in loc}
    eye=np.eye(d)
    p={z:(eye-st[z])/2 for z in loc}
    V={z:p[z]@(eye+single[z])/2 for z in loc}
    P=reduce(np.matmul,(eye-p[z] for z in loc))
    eta=.13
    g=int(round(np.trace(P)))
    chk=[]
    for i,j in product(range(1-w,L-1),repeat=2):
        covered=[s for s in loc if i<=s[0]<i+w and j<=s[1]<j+w]
        chk.append(eye-reduce(np.matmul,(eye-p[s] for s in covered)))
    # Energy shifted by the known constant.
    H=sum(chk)*(2*(1-eta)/(w+1)**2)+sum(V.values())*(eta/4)
    check(norm(V[(0,0)]@V[(1,0)]-V[(1,0)]@V[(0,0)])>.1)
    check(norm(H@P)<1e-11)
    check(norm(H@st[0,0]-st[0,0]@H)>.1)
    D,U=eigh(H)
    check(abs(D[0])<1e-12 and D[g]>1e-3 and abs(D[g-1])<1e-10)
    operators=np.array([np.einsum('ij,ij->j',U,a@U) for a in chk])
    for b in (1.,3.,8.,13.,20.,29.):
        weights=np.exp(-b*D);weights/=sum(weights)
        qbar=np.mean(operators@weights)
        c=math.e*(2**(w*w)-1)
        alpha=(1-eta)*w**2/(w+1)**2
        check(qbar<=c*math.exp(-2*alpha*b)+1e-12)
        S=-sum(weights*np.log(weights))
        h=-qbar*math.log(qbar)-(1-qbar)*math.log1p(-qbar)
        check(b*np.dot(D,weights)<=S-math.log(g)+1e-10)
        check(S-math.log(g)<=len(chk)*(h+qbar*math.log(2**(w*w)-1))/(w*w)+1e-10)
        # A local error test from distinct corner spins of the open lattice.
        check(np.sum(weights[:g])<=(1+math.exp(-2*b))**(-4)+1e-10)
        if b==13.:
            print(f'3 x 3 open Hamiltonian, w={w}, rank of ground space {g}, gap {D[g]:.5g}, average bad-window probability at b=13 is {qbar:.5g}')
def pt(rho,a,b):
    return rho.reshape(a,b,a,b).transpose(2,1,0,3).reshape(a*b,a*b)
def columns():
    worst=0.
    for l in (2,3,4,5):
        d=2**l
        for _ in range(8):
            a=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
            D,U=eigh(a@a.conj().T);D/=sum(D)
            X=(U*np.sqrt(D))@U.conj().T
            sigma=X@X
            for k in range(1,l):
                n,b=2**k,d//(2**k)
                s=sum(sum(svdvals(u.reshape(n,b)))**2 for u in X.T)
                op=X.reshape(n,b,n,b).transpose(0,2,1,3).reshape(n*n,b*b)
                pi=sum(svdvals(op))
                neg=sum(svdvals(pt(sigma,n,b)))
                check(neg<=s+1e-10 and s<=pi**2+1e-10)
                worst=max(worst,s/pi**2)
    print('All tested negativity, column and cross-norm inequalities hold. Largest column / squared projective norm ratio',round(worst,4))
def spectral():
    for n in (2,3,5,7):
        W=np.eye(n).reshape(-1)/np.sqrt(n)
        vs=[np.roll(W.reshape(n,n),i,axis=0).ravel() for i in range(min(3,n))]
        alpha=np.array([.93,.05,.02][:len(vs)]);alpha/=sum(alpha)
        rho=sum(p*np.outer(v,v) for p,v in zip(alpha,vs))
        cut=.08
        P=sum(np.outer(v,v) for p,v in zip(alpha,vs) if p>=cut)
        Op=norm(pt(P,n,n),2)
        check(Op<=1/n/cut**2+1e-12)
        check(np.trace(rho@P)<=Op*sum(svdvals(pt(rho,n,n)))+1e-12)
def constants():
    check((1-1/32-1/np.sqrt(2))/2>1/8)
    for w in range(1,10):
        for eta in (.01,.05,.15):
            c=math.e*(2**(w*w)-1)
            a=(1-eta)*w*w/(w+1)**2
            z=min(1/64,1/np.sqrt(8192*c))
            check(128*z*z*c<=1/32 and 0<a<1)
if __name__=='__main__':
    for r in range(1,13):geometry(r)
    print('Wrapped coordinate, star/face product, anticommutation and empty triple-cone tests at 12 sizes')
    for L in range(4,40,2):
        for w in range(1,min(5,L-1)):ranks(L,w)
    print('Checkerboard stabilizer rank and independent error images checked through L=38')
    for w in (1,2):spins(w)
    columns()
    spectral()
    constants()
    print('PASS',checks,'assertions')
