"""Check local determination, legal clocks and the one-layer bound.

Each cell has a mask and a data label. Reading the physical value is
a running parity since the last zero mask. Constrained refresh at a
cell is allowed if the next mask is zero. The constraints act on an
entire four-valued cell at once. This finite example checks formulas,
not the large-volume sufficient thresholds.
"""
import numpy as np
from scipy.linalg import eigh
from scipy.special import softmax

rng=np.random.default_rng(481)
n=5
count=4**n
y = (np.arange(count)[:,None] // 4**np.arange(n)) % 4
m,b=y//2,y%2
x=np.zeros_like(y)
for i in range(n):
    x[:,i]= b[:,i] ^ (m[:,i]*x[:,i-1])
phys=x+2*m
assert np.unique(phys,axis=0).shape[0]==count
rev=x ^ (m*np.c_[np.zeros(count,int), x[:,:-1]])
assert np.array_equal(rev+2*m,y)
p = np.array([.36, .31, .21, .12])
pi=p[y].prod(axis=1)
assert np.isclose(pi.sum(),1)
r=np.arange(count)
legal=np.c_[m[:,1:]==0, np.ones(count,bool)]
K=np.zeros((count,count))
projectors=[]
for i in range(n):
    vi=r[:,None]+(np.arange(4)[None,:]-y[:,i,None])*4**i
    cut=np.abs(np.delete(phys[vi]-phys[:,None,:],i,axis=-1))
    assert cut[legal[:,i]].max()==0
    block=np.zeros_like(K)
    block[r[:,None],vi]= np.sqrt(p[y[:,i,None]]*p[None,:])*legal[:,i,None]
    K+=np.diag(legal[:,i].astype(float))-block
    projectors.append(block)
lam=eigh(K,subset_by_index=[0,1],eigvals_only=True)[1]
for i in range(n):
    k=eigh(K+projectors[i],subset_by_index=[0,0],eigvals_only=True)[0]
    assert k>=lam/(3+2/lam)-1.e-10
print("Finite constrained gap",lam)

for i in range(n):
    for k in range(i+1):
        idx=np.arange(i-k,i+1)
        obs=y[:,idx]@4**np.arange(len(idx))
        forced=(m[:,idx].min(axis=1)==0)|(k==i)
        for key in np.unique(obs[forced]):
            assert len(np.unique(x[obs==key,i]))==1

for rep in range(80):
    idx=np.array([0,2,4])
    z=b.copy()
    z[:,1:]=b[:,1:] ^ (m[:,1:]*b[:,:-1])
    bad=m.copy()
    bad[:,0]=0
    bad[:,1:]*=m[:,:-1]
    assert np.all((x!=z)<=bad)
    w=rng.uniform(-.5,.5,len(idx))
    H=x[:,idx]@w
    A=z[:,idx]@w
    norm=np.log(pi@np.exp(H))
    H-=norm
    A-=norm
    M=bad[:,idx].sum(axis=1)
    G=A+.5*M
    assert np.all(H<=G+1e-12)
    assert np.log(pi@np.exp(G/2)) <= .5*3*(p[2:].sum()**2)*(np.exp(1)-1)+1.e-10
    gamma=softmax(np.log(pi)+rng.normal(size=count))
    div=gamma@np.log(gamma/pi)
    assert gamma@H <= 2*(div+np.log(pi@np.exp(G/2)))+1.e-11

print("Coding, local legal moves, killed gaps and entropy tests passed.")
