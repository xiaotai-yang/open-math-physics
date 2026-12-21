"""Check Clifford rectangle signs, a small thermal trace, and the row resolvent.
No input files. Uses only NumPy and the Python standard library."""
import numpy as np
from itertools import product, combinations
from math import prod, exp, pi, sqrt
def site(x,y,z=0):return (x,y,z)
# A monomial is an i-phase and a set of (vertex,direction) generators.
def mult(*words):
    expo=0
    bits=set()
    for c,b in words:
        expo+=c
        for v,k in b: expo+=2*sum((v,j) in bits for j in range(k+1,6))
        bits.symmetric_difference_update(b)
    return (expo%4,frozenset(bits))
one=(0,frozenset())
neg=(2,frozenset())
def step(v,k):
    return tuple(v[i]+(i==k) for i in range(3))
def link(v,k):return 0,frozenset([(v,2*k),(step(v,k),2*k+1)])
def path(v,k,n):
    words=[(n-1,frozenset())]
    for _ in range(n):words.append(link(v,k)); v=step(v,k)
    return mult(*words)
def plaquette(v,k,j):
    return mult(neg,link(v,k),link(step(v,j),k),link(v,j),link(step(v,k),j))
def signs():
    v=(1,2,3)
    assert mult(*[plaquette(w,k,j) for k,j in combinations(range(3),2)
                 for w in [v,step(v,3-k-j)]])==one
    for n in range(1,9):
        for m in range(1,9):
            l=path(site(0,0),1,m)
            r=path(site(n,0),1,m)
            bot=path(site(0,0),0,n)
            top=path(site(0,m),0,n)
            assert mult(l,l)==mult(r,r)==one
            W=mult(*[plaquette(site(x,y),0,1) for x in range(n) for y in range(m)])
            assert W==mult(neg,bot,top,l,r)
            for j in range(1,m):
                A=path(site(0,0),1,j)
                B=path(site(n,0),1,j)
                assert mult(A,l)==mult(neg,l,A)
                strip=mult(*[plaquette(site(x,y),0,1) for x in range(n) for y in range(j,m)])
                assert mult(A,B,l,r)==mult(strip,path(site(0,j),0,n),top)
    print('Clifford signs: 1 cube, 64 rectangles, 224 pairs of strings passed.')
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1.,-1.])
I=np.eye(2)
def kron(f):
    z=1
    for s in f:z=np.kron(z,s)
    return z
def thermal(H,b):
    l,v=np.linalg.eigh(H)
    p=np.exp(-b*(l-l.min()))
    return (v*(p/p.sum()))@v.conj().T
def checkspin():
    # Independent, full spin trace on 2x3 using two generators in the corners,
    # three on the sides (retain a faithful 4-dimensional representation there).
    width,height=2,3
    d=[2,2,4,4,2,2]
    def local(n,k):
        return [X,Y][k] if n==2 else [np.kron(X,I),np.kron(Y,I),np.kron(Z,X)][k]
    def bond(i,j,k,l):
        return kron([local(n,k) if a==i else local(n,l) if a==j else np.eye(n) for a,n in enumerate(d)])
    a=bond(0,1,0,0); b=bond(2,3,0,0); c=bond(4,5,0,0)
    u=bond(0,2,1,1); v=bond(1,3,1,1)
    w=bond(2,4,2,1); x=bond(3,5,2,1)
    W=-a@b@u@v
    Wp=-b@c@w@x
    s=thermal(.14*(a+b+c)-.113*(W+Wp),3.56)
    T=u@v; U=-u@w@v@x
    for op,r in [(T,1),(U,2),(T@U,1)]:
        assert abs(np.trace(s@op)+np.tanh(.14*3.56)**2*np.tanh(.113*3.56)**r*(1 if op is T or op is U else -1))<1e-10
    print('Thermal expectations on a six-vertex, two-plaquette spin system passed.')
def oneline(N,s):
    w=1/s**.5
    couplings=[w]+[1.]*(N-3)+[w]
    D=np.diag(couplings,1)+np.diag(couplings,-1)
    a,u=np.linalg.eigh(D)
    signed=(u*np.tanh(s*a))@u.T
    t=np.arange(60000)
    v=(2*t+1)*pi/(2*s)
    z=np.arcsinh(v/2)
    # Uniform continuants P_j, scaled by exp(-j z).
    def P(j):return (1+(-1)**j*np.exp(-2*(j+1)*z))/(1+np.exp(-2*z))
    den=v*v*P(N-2)+2*v*w*w*P(N-3)*np.exp(-z)+w**4*P(N-4)*np.exp(-2*z)
    res=w*w*np.exp(-(N-2)*z)/den
    assert abs(abs(signed[0,-1])-2/s*res.sum())<5e-10
    assert abs(signed[0,-1])>=.25*exp(-pi*(N-1)/(4*s))-5e-13
    if N<=10:
        h=N//2
        c=[kron([Z]*(j//2)+[[X,Y][j%2]]+[I]*(h-j//2-1)) for j in range(N)]
        H=sum(1j*co*c[j]@c[j+1] for j,co in enumerate(couplings))
        R=(1j)**(N-2)*np.linalg.multi_dot([1j*c[j]@c[j+1] for j in range(N-1)])
        assert abs(abs(np.trace(thermal(H,s)@R))-abs(signed[0,-1]))<1e-10
    return abs(signed[0,-1])
def syndrome():
    # Enumerate a two-cube set of allowed defects. Check that its cycle constraints
    # give exactly the required Fourier moments for any subset of plaquettes.
    def faces(v):
        return {(w,k,j) for k,j in combinations(range(3),2) for w in [v,step(v,3-k-j)]}
    L=faces((0,0,0));R=faces((1,0,0))
    Q=sorted(L|R)
    def code(F):return sum(1<<Q.index(f) for f in F)
    a,b=code(L),code(R)
    valid=[i for i in range(1<<len(Q)) if (i&a).bit_count()%2==0 and (i&b).bit_count()%2==0]
    assert len(valid)==1<<(len(Q)-2)
    for i in range(1<<len(Q)):
        M=mult(*[plaquette(*q) for j,q in enumerate(Q) if i>>j&1])
        assert M==one if i in (0,a,b,a^b) else len(M[1])>0
        assert sum((-1)**((i&v).bit_count()) for v in valid)==len(valid)*(M==one)
    print('All 2048 Fourier characters of the flux distribution on two cubes passed.')
if __name__=='__main__':
    signs(); checkspin(); syndrome()
    for N in [4,6,8,10,16,48,126,286]:
        for s in [1.,4.,20.,65.,120.]:oneline(N,s)
    print('Row resolvent verified at 40 pairs of length and temperature, including 20 full Majorana traces.')
