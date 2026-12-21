"""Check classical reflection gluing, the quantum pressure inequality,
and two finite information identities from quantum-periodic.tex.
Requires NumPy and SciPy.
"""
import numpy as np
from scipy.special import logsumexp,softmax
from numpy.linalg import eigvalsh,norm
from check_sector import dag,kron,P
from check_transport import reductions,powmat,rel


def entropy(p):
    return -(p[p>0]*np.log(p[p>0])).sum()


def classical(rng):
    # A possibly nonreversible stationary process. Mirrors require
    # symmetry of the energy being tested, not reversibility of this process.
    M=softmax(rng.normal(size=(3,3)),axis=1)
    pi=np.linalg.matrix_power(M,200)[0]
    first=pi[:,None,None]*M[:,:,None]*M[None,:,:]
    ends=first.sum(1)
    circle=np.einsum("ijk,ilk,ik->ijkl",first,first,1/ends)
    h=entropy(pi[:,None]*M)-entropy(pi)
    assert norm(circle.sum(3)-first)<1.e-12
    assert entropy(circle)>=4*h-1.e-12
    assert abs(entropy(circle)-(2*entropy(first)-entropy(ends)))<1.e-12
    W=rng.normal(size=(3,3))
    W=W+W.T
    avg=np.sum(circle*(W[:,:,None,None]+W[None,:,:,None]+W[None,None,:,:]+W[:,None,None,:]))
    assert abs(avg/4-np.sum(pi[:,None]*M*W))<1.e-12
    return entropy(circle)-4*h


def quantum(rng):
    # Four slabs (eight spins) and two slabs. Arbitrary two-site probes
    # including imaginary off-diagonal entries; the next slab is mirrored.
    O=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))
    O=(O+dag(O))/6
    swap=np.eye(4)[[0,2,1,3]]
    weights=rng.uniform(.15,.6,3)
    def logpartition(k):
        n=4*k
        H=np.zeros((2**n,2**n),complex)
        for t in range(n//2):
            M=O if t%2==0 else swap@O.conjugate()@swap
            H+=kron(np.eye(4) if i!=t else M for i in range(n//2))
        for j in range(n//2):
            for A,w in zip(P,weights):
                H-=w*kron(A if i==2*j+1 else A.conj() if i==(2*j+2)%n else np.eye(2)
                          for i in range(n))
        return logsumexp(-eigvalsh(H))
    slack=2*logpartition(1)-logpartition(2)
    assert slack>=-1.e-10
    return slack


def density(rng,n):
    A=rng.normal(size=(2**n,2**n))+1j*rng.normal(size=(2**n,2**n))
    a=A@dag(A)
    return a/np.trace(a).real


def info(rng):
    n=5
    w=density(rng,n)
    def S(idx):
        return entropy(eigvalsh(reductions(n,w,sorted(idx))))
    def J(A):
        return S(A)+S({4})-S(A|{4})
    def f(t):
        return sum(t**mask.bit_count()*(1-t)**(3-mask.bit_count())*
                   J({i for i in range(3) if mask>>i&1}|{3}) for mask in range(8))
    t=.78
    rhs=0.
    for mask in range(8):
        A={i for i in range(3) if mask>>i&1}|{3}
        pr=t**mask.bit_count()*(1-t)**(3-mask.bit_count())
        rhs+=pr*sum(J(A)-J(A-{i}) for i in A if i<3)
    err=abs((f(t+1.e-5)-f(t-1.e-5))*t/2.e-5-rhs)
    assert err <1.e-8
    # KMS norm of the Petz defect.
    r=reductions(n,w,range(3))
    H=kron([P[2],np.eye(4)])
    Hx=kron([H,np.eye(4)])
    q=powmat(w,.5)
    root=powmat(r,.5)
    ir=powmat(r,-.5)
    R=ir@reductions(n,q@Hx@q,range(3))@ir
    def quad(root,B):
        return np.trace(root@B@root@dag(B)).real
    slack=quad(root,H)-quad(q,Hx)-quad(root,H-R)
    assert slack >-1.e-10
    return err,slack


if __name__=="__main__":
    rng=np.random.default_rng(143)
    print("minimum classical entropy surplus on test words",min(classical(rng) for _ in range(60)))
    print("minimum mirrored pressure slack",min(quantum(rng) for _ in range(12)))
    vals=[info(rng) for _ in range(12)]
    print("maximum random-erasure derivative residual",max(x for x,_ in vals))
    print("minimum KMS defect slack",min(y for _,y in vals))
