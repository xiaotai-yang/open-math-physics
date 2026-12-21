"""Finite checks for the clock and the modified XX chain. Run with Python and NumPy."""
from itertools import product
from math import sqrt, log, exp
import numpy as np

def valid(word, N):
    if len(word)!=2*N+1 or word[0] not in 'LeHQ' or word[-1] not in 'HQfR': return False
    if 'L' in word[N:] or 'R' in word[:N+1]: return False
    allowed=('LL','Le','LH','LQ','ee','eH','eQ','Hf','HR','Qf','QR','ff','fR','RR')
    return all(word[i:i+2] in allowed for i in range(2*N))

def neighbors(w,N):
    for z in range(2*N):
        for pair,other in [('Hf','eH'),('Qf','eQ'),('LH','Qf'),('eQ','HR')]:
            if pair=='LH' and not (z<N and (z==0 or w[z-1]=='L')): continue
            if pair=='eQ' and not (z>=N and (z+2==len(w) or w[z+2]=='R')): continue
            part=w[z:z+2]
            if part in (pair,other):
                new=w[:z]+(pair if part==other else other)+w[z+2:]
                # Ordered locations carrying a qubit move only where the rule acts.
                a=[p for p,c in enumerate(w) if c in 'LQR']
                b=[p for p,c in enumerate(new) if c in 'LQR']
                assert len(a)==len(b) and all(u==v or {u,v}<={z,z+1} for u,v in zip(a,b))
                yield new

def tape(N):
    sector={m:set() for m in range(2*N+2)}
    for i,k,h in product(range(N+1),range(N+1),'HQ'):
        for z in range(2*N+1-i-k):
            w='L'*i+'e'*z+h+'f'*(2*N-i-k-z)+'R'*k
            assert valid(w,N)
            sector[i+k+(h=='Q')].add(w)
    if N<=3:
        allwords={''.join(t) for t in product('LeHQfR',repeat=2*N+1) if valid(''.join(t),N)}
        assert set.union(*sector.values())==allwords
    least=100.
    mu=1/(100*(N+1)**5)
    for m,S in sector.items():
        adj={w:set(neighbors(w,N)) for w in S}
        assert all(v in S and w in adj[v] for w in S for v in adj[w])
        assert sum(map(len,adj.values()))==2*len(S)-2 and max(map(len,adj.values()))<=2
        seen=set()
        node=next(w for w in S if len(adj[w])<=1)
        while True:
            seen.add(node)
            choices=adj[node]-seen
            if not choices: break
            node=next(iter(choices))
        assert seen==S
        assert sum(w[N-1:N+1]=='LQ' for w in S)==int(m>N)
        if N<=10:
            ix={w:i for i,w in enumerate(S)}
            A=np.zeros((len(S),len(S)))
            for w in S:
                A[ix[w],ix[w]]=len(adj[w])+int(w[N-1:N+1]=='LQ')
                for v in adj[w]: A[ix[w],ix[v]]=-1
            vals=np.linalg.eigvalsh(A)+mu*(N-m)
            if m==N: assert abs(vals[0])<1e-10
            least=min(least,vals[int(m==N)])
    if N<=10: assert least>0.98*mu
    W=sector[N]; T=2*N*N+4*N+1
    assert len(W)==T
    for j in range(1,N+1):
        occ=sum(w[N+j]=='R' for w in W)
        assert occ==j*(N+1)+(j-1)*(N+2)
        assert all(w[N+j]!='R' or sum(c in 'LQR' for c in w[:N+j])==j-1 for w in W)
    if N%4==0:
        assert sum(w[N//2-1]=='L' for w in W)*2>=T
        assert min(sum(w[N+j]=='R' for w in W)/T for j in range(N//4,N//2+1))>=1/16
    print(f'N={N:2d}  code clock length={T:4d}  all sectors are paths; flags, payload order and readout agree')

def wire(n):
    eps=.01
    M=np.eye(n)+np.diag(np.ones(n-1),-1)
    M[0,0]=eps/n; M[1,0]=1/sqrt(n); M[-1,-1]=eps/sqrt(n)
    L=n/eps**2
    G=np.linalg.inv(M)
    assert abs(abs(G[-1,0])/L-1)<1e-10
    excess=(np.linalg.norm(G)/L)**2-1
    assert excess<3*eps**2+eps**4+1e-12
    u,s,v=np.linalg.svd(M)
    pol=abs((u@v)[0,-1]); assert pol>.98
    weight=2*np.log1p(np.exp(-1e6*n*s/2)).sum()
    assert weight<.001
    print(f'n={n:3d}  |polar corner|={pol:.9f}  log(Z/ground weight)={weight:.3g}')
for N in [1,2,3,4,5,8,10,12,16,24]: tape(N)
for n in [3,4,8,16,64,128,256]: wire(n)
print('Hashing lower bound per accepted pair, nats:',log(2)+.05*log(.05/3)+.95*log(.95))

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
