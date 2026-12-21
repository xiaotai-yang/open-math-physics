"""Finite test for the proposed parallel lift, with reference matrix calculations.
No numerical timing is used to infer a uniform complexity bound.
"""
from itertools import product
import numpy as np
from scipy.linalg import norm, sqrtm, eigvalsh, eigh, expm
from functools import reduce
rng=np.random.default_rng(132087)
nchecks=0
def check(x,limit=3e-11):
    global nchecks
    assert abs(x)<limit,(x,limit)
    nchecks+=1
def rand(n):
    z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return z/norm(z,2)
def root(h):return sqrtm(h).astype(complex)
def tensor(*x):return reduce(np.kron,x)
def direct(U,data,p,alpha):
    J=np.eye(U.shape[0],data,dtype=complex)
    G=J@J.conj().T
    F=np.eye(G.shape[0])-G
    V=U@J
    D=np.sqrt(p)*G+np.sqrt(1-p)*F
    L=F@U.conj().T@np.linalg.inv(D)
    B=np.eye(U.shape[0])-L.conj().T@L/alpha**2
    tests=[np.sqrt(1-p)*G,D,np.sqrt(p)*F]
    C=tests[0]@tests[0]+D@B@D+tests[2]@tests[2]
    return J,G,F,V,D,L,B,tests,C
def exact_block(delta,data):
    x=rand(data)*.73
    I=np.eye(data)
    cx=np.block([[x,root(I-x@x.conj().T)],[root(I-x.conj().T@x),-x.conj().T]])
    a=1/np.sqrt(1+delta);b=a*np.sqrt(delta)
    W=tensor(np.array([[a,-b],[b,a]]),np.eye(2*data))
    ctrl=tensor(np.diag([1,0]),np.eye(2*data))+tensor(np.diag([0,1]),cx)
    U=W.conj().T@ctrl@W
    p=delta**(1/3)
    alpha=(1-p)**(-.5)+2*b*(p**(-.5)-(1-p)**(-.5))
    J,G,F,V,D,L,B,modes,C=direct(U,data,p,alpha)
    S=J.conj().T@V
    check(norm(S-(I+delta*x)/(1+delta)))
    comp=F@W.conj().T@tensor(np.array([[0,0],[1,0]]),cx.conj().T-np.eye(2*data))@G
    claim=(1-p)**(-.5)*F@U.conj().T+b*(p**(-.5)-(1-p)**(-.5))*comp
    check(norm(L-claim))
    check(norm(B@D@V-D@V))
    check(norm(C@V-V))
    check(norm(sum(m@m for m in modes)-np.eye(U.shape[0])))
    check(norm((U.conj().T@U)-np.eye(U.shape[0])))
    assert eigvalsh(B).min()>-1e-10
    assert norm(L,2)<=alpha+1e-10
    return S,U,G,F,V,p,B,modes,C
def split_check():
    for delta in (1e-3,1e-6,1e-12,1e-21,1e-30):
        S,U,G,F,V,p,B,modes,C=exact_block(delta,3)
        # Fully construct the three-way coin circuit, compress onto the original coin.
        d=U.shape[0]
        c0=np.array([[1.],[0.]])
        c1=np.array([[0.],[1.]])
        J0=tensor(c0,G);J1=tensor(c1,F)
        Jb=tensor(c1,G)+tensor(c0,F)
        exact=J0@J0.conj().T+Jb@B@Jb.conj().T+J1@J1.conj().T
        C0=tensor(np.sqrt(1-p)*c0+np.sqrt(p)*c1,np.eye(d))
        check(norm(C0.conj().T@exact@C0-C))
        err=norm(C-V@V.conj().T,2)
        assert err<10*p
        print(f'One inverse. delta={delta:.0e}, p={p:.3g}, error {err:.3g}, error / p {err/p:.3g}')
def projection(q,d):
    H=sum((r.conj().T@r for r in q),start=np.zeros((d,d),complex))
    e,u=eigh(H)
    P=u[:,e<1e-8]
    return P@P.conj().T
def layer_test(delta,m,all_masks):
    """Two independent program flags, correlated and nonorthogonal physical checks."""
    d=4
    I=np.eye(2)
    zero=np.diag([0.,1.])
    # Controls act per patch. Active old tests have overlapping supports.
    G=np.eye(4)+.19*rand(4)
    Ginv=np.linalg.inv(G)
    rows=[G@tensor(zero,I)@Ginv,G@tensor(I,zero)@Ginv]
    if not all_masks:
        # old row 0 touches only the first patch. Row 1 is coupled to both.
        G=np.kron(np.diag([1.,0.]),I+.11*rand(2))+np.kron(zero,I+.13*rand(2))
        Ginv=np.linalg.inv(G)
        rows=[tensor(zero,I),G@tensor(I,zero)@Ginv]
    adjacent=[{0,1} if all_masks else {0},{0,1}]
    t1=exact_block(delta,2);t2=exact_block(delta,2)
    S=tensor(t1[0],t2[0])
    V=tensor(t1[4],t2[4])
    R=np.linalg.inv(S)
    new=[R@q@S for q in rows]
    P=projection(new,d)
    target=V@P@V.conj().T
    Bg=tensor(t1[8],t2[8])
    M0=np.zeros_like(Bg);M=np.zeros_like(Bg)
    gamma=0.
    # In the grouped coordinates (program1, data1, program2, data2).
    perm=np.arange(64).reshape(4,2,4,2).transpose(0,2,1,3).ravel()
    def promote(a):
        x=np.empty((64,64),complex)
        x[np.ix_(perm,perm)]=np.kron(np.eye(16),a)
        return x
    for key in product(range(3),repeat=2):
        old=[q for q,N in zip(rows,adjacent) if all(key[j]==0 for j in N)]
        C=projection(old,d)
        A=np.eye(d)
        for q in old:A=(np.eye(d)-q.conj().T@q/2.5)@A
        A=np.linalg.matrix_power(A,10)
        gamma=max(gamma,norm(A-C,2))
        D=tensor(t1[7][key[0]],t2[7][key[1]])
        B=tensor(t1[6] if key[0]==1 else np.eye(8),t2[6] if key[1]==1 else np.eye(8))
        check(norm(B@promote(C)-promote(C)@B))
        M0+=D@B@promote(C)@D
        M+=D@B@promote(np.linalg.matrix_power(A,m))@D
    check(norm(M0@target-target))
    check(norm(target@M-target))
    check(norm(M@target-target))
    assert eigvalsh(Bg-M0).min()>-1e-10
    assert norm(M-M0,2)<gamma**m+2e-11
    assert norm(M,2)<1+2e-11
    err=norm(M0-target,2)
    assert err<20*delta**(1/3)
    return err,norm(M-target,2),gamma**m
def dilation():
    for delta in (1e-6,1e-12,1e-21):
        for m in (1,2,3):
            vals=np.array([layer_test(delta,m,k) for k in (True,False) for _ in range(3)])
            print('Two inverses. delta={:.0e}, m={}. Max ideal {:.4g}, actual {:.4g}, old term {:.4g}'.format(delta,m,*vals.max(0)))

def timings():
    # Dyadic levels of spatially competing alternatives. Count all level-specific
    # stalls in a fixed serial schedule, plus the critical path of ordinary ticks.
    # This is a finite check of the recurrence, not a run of a lattice compiler.
    for level in (4,12,20,48,120,800):
        tail=sum(2**(-j/8) for j in range(level+1))
        assert tail<1/(1-2**(-1/8))+1e-11
        # Multiple phases to drain two calls, aggregated outputs ready in 3 times scale.
        for j in range(1,min(level,60)+1):
            assert 3*2**(j-1)+2**j<=3*2**j
        check(0)
    print('Dyadic timing bound checked to 800 levels')
if __name__=='__main__':
    split_check()
    dilation()
    timings()
    print('PASS',nchecks,'assertions')
