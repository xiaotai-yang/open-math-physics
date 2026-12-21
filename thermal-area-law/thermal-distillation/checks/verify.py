"""Finite checks of identities in upper.tex and channel estimates in distillable.tex."""
import itertools
from math import log, sqrt
import numpy as np

rng=np.random.default_rng(4981)
def rn(n,m=None):
    if m is None: m=n
    return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
def unit(n): return np.linalg.qr(rn(n))[0]
def one(n): return np.eye(n)
def kron(*args):
    out=np.eye(1)
    for a in args: out=np.kron(out,a)
    return out
def norm(x,p=1):
    s=np.linalg.svd(x,compute_uv=False)
    return s[0] if np.isinf(p) else np.linalg.norm(s,ord=p)
def sample(n,p=2):
    x=rn(n)
    return x/norm(x,p)
def pt(x,a,b): return x.reshape(a,b,a,b).transpose(0,3,2,1).reshape(a*b,a*b)
def check(x,y): assert np.allclose(x,y,atol=5.e-11,rtol=1.e-10)
def functional(M,D,U,a,b,c):
    val=0j
    for i,j in itertools.product(range(a),repeat=2):
        x=one(a)[:,i:i+1]@one(a)[j:j+1]
        y=M.reshape(a,c,a,c)[i,:,j,:]
        val+=np.trace(D@kron(x,one(b*c))@U@kron(one(a*b),y.T))
    return val
def embed(M,a,b,c):
    return kron(M,one(b)).reshape(a,c,b,a,c,b).transpose(0,2,1,3,5,4).reshape(a*b*c,-1)
mx=np.zeros(5)
for _ in range(80):
    a,b,c=2,3,3
    M=unit(a*c); Mt=pt(M,a,c)
    F,G,P,L=sample(a*b),sample(b*c),sample(a),sample(c)
    R,W=unit(b*c),unit(a*b)
    D=kron(F,L)@kron(P,G)
    U=kron(one(a),R)@kron(W,one(c))
    Fp,Gp=W@F,G@R
    Z=np.einsum('ipjq,qkpl->iljk',Fp.reshape(a,b,a,b),Gp.reshape(b,c,b,c)).reshape(a*c,a*c)@kron(P,L.T)
    check(functional(M,D,U,a,b,c),np.trace(M@Z))
    mx[0]=max(mx[0],norm(Z))
    # Interior values of the four-power interpolation, including noncommuting B.
    x=rng.uniform(.01,.99)
    p,q=2/(1-x),2/x
    D=kron(sample(a*b,p),sample(c,p))@kron(unit(a*b),one(c))@kron(one(a),unit(b*c))@kron(sample(a,p),sample(b*c,p))
    U=kron(sample(a,q),sample(b*c,q))@U@kron(sample(a*b,q),sample(c,q))
    mx[1]=max(mx[1],abs(functional(M,D,U,a,b,c)))
    # Weighted transpose in the middle operation estimate.
    S,T,AA,BB=[sample(n) for n in (a,c,a,c)]
    mx[2]=max(mx[2],norm(kron(S,T)@Mt@kron(AA,BB)))
    p,q=2,2
    W=kron(unit(a*p),unit(q*c))@kron(one(a),unit(p*q),one(c))
    D=kron(sample(a*p,1),sample(q*c,1))
    mx[3]=max(mx[3],abs(np.trace(D@W@embed(Mt,a,p*q,c))))
    # Leading-term rotation and integral commutator identities.
    r=rn(a*b*c); r=r@r.conj().T; r/=np.trace(r)
    V=unit(a*b*c)
    LL=kron(unit(a*b),one(c))
    UU=kron(one(a),unit(b*c))@LL
    dV=r@V.conj().T
    adj=LL.conj().T@embed(Mt,a,b,c)@LL
    check(functional(M,dV,UU,a,b,c),np.trace(dV@UU@adj))
    mx[4]=max(mx[4],abs(functional(M,dV,UU,a,b,c)-np.trace(dV@UU@adj)))
    Hx=kron(sample(a*b),one(c)); Hy=kron(one(a),sample(b*c))
    B=kron(one(a),sample(b),one(c))
    H=Hx+Hy+B; H0=Hy+B
    dU=H@V-V@H0
    check(dU-(H-Hy)@V+V@(H0-Hy),Hy@V-V@Hy)
    O=kron(one(a),sample(b*c))
    comm=lambda x,y:x@y-y@x
    check(comm(O,dU)-H@comm(O,V)+comm(O,V)@H0,comm(comm(O,H0),V)+comm(O,H-H0)@V)
assert np.max(mx)<1+1.e-10
print('80 complex-matrix tests passed. Maxima for the two-power endpoint, interpolation, four weights, single-history contraction, leading identity residual:')
print(mx)

# Geometry for the borderline alternative in the proof.
counter=0
for s,w in [(71,2),(104,3),(170,4)]:
    for _ in range(80):
        col=np.zeros((s,w),dtype=int)
        col[:rng.integers(1,8)]=1
        for j in range(rng.integers(4)):
            r=rng.integers(1,s//2); col[r:r+rng.integers(1,9)]=1
        for j in range(rng.integers(4)): col[rng.integers(s),rng.integers(w)]=1
        a=int(np.abs(np.diff(col,axis=0)).sum()+np.abs(np.diff(col,axis=1)).sum())
        full=np.flatnonzero(np.all(col,axis=1))
        g=np.min(abs(np.arange(s)[:,None]-full[None,:]),axis=1)
        assert col.sum()-w*len(full)<=a*a
        for depth in range(a+2,s):
            assert w*np.sum(np.diff(g>depth)!=0)<=2*a
            counter+=1
print(counter,'axis-level counts passed')

# Spectral test without using the determinant bound, allowing noninteger t/10^6.
for n in [3,5,10,33,60,128,260]:
    t=1.e6*(n+.47)
    eps=.01
    M=one(n)+np.diag(np.ones(n-1),-1); M[0,0]=eps/n; M[1,0]=1/sqrt(n); M[-1,-1]=eps/sqrt(n)
    G=np.linalg.inv(M)
    scale=n/(eps**2)
    assert np.linalg.norm(G)**2/scale**2<=1+3*eps**2+eps**4+1e-9
    u,s,v=np.linalg.svd(M); W=abs((u@v)[0,-1])
    error=2*np.exp(-t*s/2).sum()
    assert W-2*error>.97
    print(f'XX n={n:3d}  |Q[1,n]|={W:.10f}   thermal population bound={error:.3g}')
print('Hashing margin in nats:',log(2)+.05*log(.05/3)+.95*log(.95))

# Basis-state spin tests end to end, with exact thermal weighting on all sectors.
def direct_spin_test(n):
    # Exact spin basis, all number sectors. Constant energy shifts are irrelevant.
    eps=.01
    L=2*n
    a=[1.]*(L-1); a[0]=eps/n; a[1]=1/sqrt(n); a[-1]=eps/sqrt(n)
    spectra=[]
    for k in range(L+1):
        words=[w for w in range(1<<L) if w.bit_count()==k]
        idx={w:i for i,w in enumerate(words)}
        H=np.zeros((len(words),len(words))); W=H.copy()
        for i,w in enumerate(words):
            for j,x in enumerate(a):
                if ((w>>j)^(w>>(j+1)))&1: H[i,idx[w^(3<<j)]]=x/2
            if (w^(w>>(L-1)))&1: W[i,idx[w^1^(1<<(L-1))]]=1
        E,V=np.linalg.eigh(H)
        spectra.extend(zip(E,((W@V)*V).sum(axis=0)))
    energy,obs=np.array(spectra).T
    weights=np.exp(-1e6*n*(energy-energy.min()))
    w=abs(weights@obs/weights.sum())
    assert w>.97
    print(f'2n={L:2d}: thermally averaged end hopping in spin basis, magnitude {w:.9f}')
for n in range(3,6): direct_spin_test(n)

# Mean geometric tail and entropy bound on finite ensembles, with small tails.
def entropy(w):
    eig=np.linalg.eigvalsh(w); eig=eig[eig>1.e-14]
    return -eig@np.log(eig)
def binary(x):
    return -sum(z*log(z) for z in (x,1-x) if z>0)
for trial in range(240):
    a,b,l=rng.integers(2,11,3)
    weights=rng.dirichlet(np.ones(l))
    R=np.zeros((a,a),complex); tail=R.copy(); e=0.
    for pi in weights:
        v=rn(a,1)@rn(1,b)+10**rng.uniform(-3,1)*rn(a,b)
        mat=v@v.conj().T; mat/=np.trace(mat)
        lam,T=np.linalg.eigh(mat)
        R+=pi*mat
        tail+=pi*(mat-lam[-1]*np.outer(T[:,-1],T[:,-1].conj()))
        e+=pi*entropy(mat)
    t=np.trace(tail).real
    H=2*log(np.sqrt(np.maximum(np.linalg.eigvalsh(R),0.)).sum())
    assert 0<t<1
    assert e<=binary(t)+t*entropy(tail/t)+2e-9
    assert binary(t)+t*entropy(tail/t)<=binary(t)+t*(H-log(t))+2e-9
print('240 random pure ensembles passed the two entropy steps')

# Logical register comparison: every branch of the signed address trial encodes
# the same qubits in a different order. Test a tree of four core slots,
# a root with two slots and two leaves. Leaf domains are disjoint.
N=8
tuples=[w for w in itertools.permutations(range(N)) if w[6]<N//2 and w[7]>=N//2]
def sign(w):
    return (-1)**sum(w[i]>w[j] for i in range(N) for j in range(i+1,N))
sgn={w:sign(w) for w in tuples}
edges=[(0,1),(1,2),(2,3),(3,4),(3,5),(4,6),(5,6),(4,7),(5,7)]
count=0
for w in tuples:
    for i,j in edges:
        if j in (6,7) and w[i]//4!=j-6: continue
        v=list(w); v[i],v[j]=v[j],v[i]
        assert sgn[tuple(v)]==-sgn[w]
        count+=1
times=np.bincount(np.array(tuples)[:,6:8].ravel(),minlength=N)
check(times*(N//2)/len(tuples),np.ones(N))
print('Signed address trial:',len(tuples),'configurations and',count,'admissible directed swaps; leaf interaction weights correct')

# Direct coherent information after the discarded region is traced out.
# Correlations between pair errors are arbitrary, not iid.
def hprob(p):
    p=np.array(p); p=p[p>0]
    return -p@np.log(p)
for m in [2,3,4,5]:
    for _ in range(25):
        q=rng.dirichlet(np.full(4**m,.05))
        q*=.048; q[0]+=.952
        mean=sum(1-q.reshape((4,)*m).sum(axis=tuple(i for i in range(m) if i!=j))[0] for j in range(m))/m
        assert mean<=.05
        assert m*log(2)-hprob(q)>=m*(log(2)-binary(mean)-mean*log(3))-1e-10
        assert m*log(2)-hprob(q)>=.43*m
print('100 correlated Bell error laws passed the one-way coherent information bound')
