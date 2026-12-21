"""Independent algebra checks of low and high local projections and small gate coordinates."""
import itertools as it
import numpy as np
from scipy.linalg import expm, sqrtm, svd, norm, block_diag, eigvalsh
from functools import reduce
rng=np.random.default_rng(1281317)
tests=0
def check(x,tol=1e-11):
    global tests
    assert abs(x)<tol,(x,tol)
    tests+=1
def rand(d,scale=1):
    a=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    return a*(scale/norm(a,2))
def uni(d):
    a=rand(d)
    return expm(a-a.conj().T)
def ker(h,k):
    w,u=np.linalg.eigh(h)
    check(norm(w[:k]))
    return u[:,:k]@u[:,:k].conj().T
def prodseq(xs):return reduce(lambda x,y:x@y,xs)
def project(a):return a@np.linalg.inv(a.conj().T@a)@a.conj().T
def projectors(d=8):
    I=np.eye(d)
    f=np.diag([0.,1.])
    A=[np.kron(f,np.eye(4)),np.kron(np.eye(2),np.kron(f,np.eye(2)))]
    T=I+rand(d,.25)
    rows=[T@x@np.linalg.inv(T) for x in A]
    H=sum(q.conj().T@q for q in rows)
    P=ker(H,2)
    check(norm(P-project(T[:,:2])))
    alpha=2.2
    L=[I-q.conj().T@q/alpha**2 for q in rows]
    return rows,L,P
def dilation(m):
    d=m.shape[0]
    I=np.eye(d)
    return np.block([[m,sqrtm(I-m@m.conj().T).astype(complex)],[sqrtm(I-m.conj().T@m).astype(complex),-m.conj().T]])
def sweep_counter():
    d=8
    worst=0.
    for k in range(7):
        rows,L,P=projectors()
        n=k+1
        x=np.zeros((4*n+1,2*d,d),complex)
        x[0,:d]=np.eye(d)
        leakh=[]
        for i in [0,1]*n:
            u=dilation(rows[i]/2.2)
            check(norm(u.conj().T@u-np.eye(2*d)))
            x=u@x
            x[:,:d]=np.roll(x[:,:d],1,axis=0)
            x=u.conj().T@x
            x[:,d:]=np.roll(x[:,d:],1,axis=0)
            leakh.append(norm(x[0,d:]))
        B=prodseq([L[1],L[0]]*n)
        check(max(leakh))
        check(norm(x[0,:d]-B))
        check(norm(sum(y.conj().T@y for y in x)-np.eye(d)))
        worst=max(worst,norm(x[0,:d]-B))
    print(f'Exact zero-count block in the full counter evolution up to 14 tests. Max norm error {worst:.3g}')

def inverse_list():
    """Conjugation by the later all-short suffix in the inherited order."""
    worst=0.
    for d,m in it.product((5,8,12),(3,8)):
        a=[np.eye(d)+rand(d,.04) for _ in range(m)]
        b=[np.eye(d)+rand(d,.04) for _ in range(m)]
        full=prodseq(a)
        short=prodseq(b)
        prefix=np.eye(d)
        y=np.eye(d)
        for i in range(m):
            y=y@(np.eye(d)+prefix@(a[i]-b[i])@np.linalg.inv(b[i])@np.linalg.inv(prefix))
            prefix=prefix@b[i]
        err=norm(y-full@np.linalg.inv(short))
        check(err)
        worst=max(worst,err)
    print(f'Suffix placement on noncommuting factors. Max norm error {worst:.3g}')

def Neumann():
    """Explicit coefficient multiplication by total degree, not by a separate cutoff per factor."""
    rows,L,P=projectors()
    d=P.shape[0]
    I=np.eye(d)
    A=prodseq([L[1],L[0]]*9)
    assert norm(A-P,2)<.5
    R=I+rand(d,.041)
    Y=I-R.conj().T@R
    w,U=np.linalg.eigh(P)
    target=project(R@U[:,-2:])
    closed=R@P@np.linalg.inv(I-Y@P)@R.conj().T
    check(norm(target-closed))
    # Treat R and its adjoint on the ends exactly, assign a unit degree to Y.
    limit=35
    Pn=[I]+[np.linalg.matrix_power(A,n)-np.linalg.matrix_power(A,n-1) for n in range(1,limit+1)]
    seq=[x.copy() for x in Pn]
    total=np.zeros_like(P)
    errors=[]
    for j in range(limit+1):
        for a in range(j):
            seq[j]+=Pn[a]@Y@seq[j-1-a]
        total+=seq[j]
        err=norm(R@total@R.conj().T-target,2)
        if j in (1,4,8,12,16,20,24,30,35):errors.append((j,float(err)))
        assert norm(Pn[j])<=3*np.sqrt(d)*.5**j+1e-13
    check(errors[-1][1],1e-12)
    print('Total-degree projector errors',', '.join(f'{j} -> {e:.2g}' for j,e in errors))

def decompose(x):
    """Three square-zero directions per site on two q=2 spins, plus the scalar."""
    q=2
    rest=x.copy()
    out=[]
    for j in range(2):
        coeff=rest.reshape(2,2,2,2).transpose(j,1-j,j+2,3-j)
        avg=(coeff[0,:,0,:]+coeff[1,:,1,:])/2
        h=coeff[0,:,0,:]-avg
        y=coeff[0,:,1,:]+h
        z=coeff[1,:,0,:]-h
        put=lambda a,b: np.kron(a,b) if j==0 else np.kron(b,a)
        out.extend([put(np.array([[0,1],[0,0]]),y),put(np.array([[0,0],[1,0]]),z),put(np.array([[1,-1],[1,-1]]),h)])
        rest=put(np.eye(2),avg)
    return [rest]+out
def shear():
    I=np.eye(4)
    worst=0.
    for _ in range(10):
        B=rand(4,.015)
        x=B.copy()
        check(norm(sum(decompose(x))-x))
        for j in range(12):
            L=decompose(x)
            check(max(norm(v@v) for v in L[1:]))
            y=prodseq([I+v for v in L])
            x=x+B-(y-I)
        check(norm(y-I-B))
        check(norm(prodseq([I-v for v in L[:0:-1]])@prodseq([I+v for v in L[1:]])-I))
        worst=max(worst,norm(y-I-B))
    print(f'Square-zero coordinates on random complex matrices. Max reconstruction error {worst:.3g}')

def phase():
    worst=0
    for j in (1,2,4,7):
        d=5
        x=uni(d)
        alpha=1/np.sin(np.pi/(4*j+2))
        U=dilation(x/alpha)
        S=block_diag(-np.eye(d),np.eye(d))
        W=np.linalg.matrix_power(-U@S@U.conj().T@S,j)@U
        check(norm(W[:d,:d]-x))
        check(norm(W[d:,:d]))
        worst=max(worst,norm(W[:d,:d]-x))
    I=np.eye(7)
    for c in np.linspace(.5,1,35):
        v,b=uni(7)[:,:2].T
        y=c*v*np.exp(1j*rng.uniform(0,2*np.pi))+np.sqrt(1-c*c)*b
        z=np.exp(1j*np.arccos(1-1/(2*c*c)))
        w=1-1/(1+(z-1)*c*c)
        check(abs(w)-1)
        psi=(I+(w-1)*np.outer(v,v.conj()))@(I+(z-1)*np.outer(y,y.conj()))@v
        check(norm(psi-(z-1)*np.vdot(y,v)*y))
    print(f'Two exact phase angles for 35 overlaps, padded singular-value rotations for 4 choices. Max block error {worst:.3g}')

def coarse_QAC():
    """Check the Gaussian generator and the sign of the parallel derivative."""
    d=6
    P=np.zeros((d,d));P[0,0]=1
    a=rand(d)
    k=a-a.conj().T
    Q=np.diag(np.arange(d,dtype=float))
    v=expm(.37*k)
    h=v@Q@v.conj().T
    hp=k@h-h@k
    u=v[:,0]
    derivative=(np.eye(d)-np.outer(u,u.conj()))@k@u
    gap=np.arange(d)[:,None]-np.arange(d)[None,:]
    # Direct two-dimensional quadrature, with moderate variance for convergence.
    ts,ws=np.polynomial.hermite.hermgauss(80)
    xs,g=np.polynomial.legendre.leggauss(28)
    gamma=.55
    t=2*np.sqrt(gamma)*ts
    y=(xs+1)/2
    f=sum(a*b*1j*c*np.exp(1j*gap*c*z) for a,c in zip(ws/np.sqrt(np.pi),t) for b,z in zip(g/2,y))
    direct=(v@(f*(v.conj().T@hp@v))@v.conj().T)@u
    ideal=v@((1-np.exp(-gamma*np.diag(Q)**2))*(v.conj().T@derivative))
    check(norm(direct-ideal))
    print(f'Gaussian continuation derivative, direct integral error {norm(direct-ideal):.3g}')

if __name__=='__main__':
    sweep_counter()
    inverse_list()
    Neumann()
    shear()
    phase()
    coarse_QAC()
    print('PASS',tests,'assertions')
