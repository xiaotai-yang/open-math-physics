"""Finite algebra, contraction, wire and overlap checks for LT, SC, AT and PC.
The tests exercise exact identities up to round-off and finite combinatorics.
They do not certify complexity bounds or the earlier project inputs.
"""
from itertools import product
from math import factorial
import numpy as np
from scipy.linalg import expm, norm
from deterministic_transfer import embed

rng = np.random.default_rng(19002102)
l2 = lambda a: norm(a, 2)
adj = lambda a: a.conj().T


def rand(n):
    a = rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))
    return a / l2(a)


def root(a):
    w,v = np.linalg.eigh(a)
    assert min(w) > -1.e-12
    return (v * np.sqrt(np.maximum(w,0))) @ adj(v)


def polyprod(a,b,N):
    c = [np.zeros_like(a[0], dtype=complex) for _ in range(N)]
    for i in range(min(len(a),N)):
        for j in range(min(len(b),N-i)):
            c[i+j] += a[i] @ b[j]
    return c


def invpoly(g,N):
    assert l2(g[0]-np.eye(len(g[0]))) < 1.e-12
    d=[g[0]]
    for j in range(1,N):
        d.append(-sum(g[a] @ d[j-a] for a in range(1,min(len(g),j+1))))
    return d


def empty(n,N):
    return [np.zeros((n,n),dtype=complex) for _ in range(N)]


def project(v):
    a,_=np.linalg.qr(v)
    return a @ adj(a)


def step(series, exact, p, r, N):
    # The extra two bits are the sign and block bit. Rotate plus to blank.
    n=len(p)
    I=np.eye(4*n)
    H=np.array([[1.,1.],[1.,-1.]])/np.sqrt(2)
    h=np.kron(H,np.eye(2*n))
    e=np.diag([1,0,0,0])
    q=np.kron(e,np.eye(n))
    R=2*q-I
    P=np.kron(e,p)
    W=[I]+empty(4*n,N-1)
    w=I
    B=[I]+empty(4*n,N-1)
    for d in range(r,2*r):
        L=series[d]
        mu=1.07*l2(L)+1.e-12
        K=L@p/mu
        U=np.block([[K,root(np.eye(n)-K@adj(K))],
                    [root(np.eye(n)-adj(K)@K),-adj(K)]])
        J=h@np.block([[0*U,-adj(U)],[U,0*U]])@h
        assert l2(J@J+I)<1.e-11
        s=-mu*(J+R@J@R)
        assert l2(q@s@q - np.kron(e,-L@p+p@adj(L))) < 1.e-11
        B[d]=-np.kron(np.eye(4),L)-s
        for j in (J,R@J@R):
            rot=empty(4*n,N)
            for k in range((N-1)//d+1):
                rot[k*d]=(-mu)**k/factorial(k)*np.linalg.matrix_power(j,k)
            W=polyprod(W,rot,N)
            w=w@(np.cos(mu)*I-np.sin(mu)*j)
    b=sum(B)
    assert l2((I-P)@b@P)<1.e-11
    assert l2(adj(w)@w-I)<1.e-11
    new=polyprod(polyprod(B,[np.kron(np.eye(4),g) for g in series],N),W,N)
    err=max(l2(a) for a in new[1:2*r])
    assert err<1.e-11
    return new,b@np.kron(np.eye(4),exact)@w,P,w,err


def triangular():
    worst=np.zeros(5)
    for iteration in range(4):
        n,N=4,4
        I=np.eye(n)
        p=np.diag([1.,1.,0,0])
        factors=[[I, 0.045*rand(n)] for _ in range(4)]
        T=[I]+empty(n,N-1)
        t=I
        L=0*I
        for f in factors:
            L=L+f[1]
            T=polyprod(T,f,N)
            t=t@sum(f)
        assert l2(L-T[1])<1.e-12
        H=I+.004*rand(n)
        target=np.linalg.solve(t,p[:,:2])
        for r in [1,2]:
            # Independent derivative/product-of-inverses coefficient check.
            diff=[j*a for j,a in enumerate(T) if j]+[0*T[0]]
            deriv=polyprod(diff,invpoly(T,N),N)
            for j in range(r,2*r):
                assert l2(deriv[j-1]/j-T[j])<1.e-12
            T,t,p,w,err=step(T,t,p,r,N)
            q=np.zeros((4,1)); q[0,0]=1.
            target=adj(w)@np.kron(q,target)
            H=adj(w)@np.kron(np.eye(4),H)@w
            worst[0]=max(worst[0],err)
        n=len(p); I=np.eye(n)
        Q=[]
        for j in range(5):
            Q.append(embed(np.diag([0,1]),[j],6))
        D=sum(invpoly(T,N))
        A=I
        for proj in Q:
            row=D@proj@t
            worst[1]=max(worst[1],l2(row@target))
            assert l2(row-proj) < .01
            A=(I-adj(row)@row/(1.01**2))@A
        assert l2((I-adj(A)@A)@target) < 1.e-11
        F=root(I-adj(A)@A)@H/1.01
        S=I-adj(F)@F
        P=project(np.linalg.solve(H,target))
        worst[2]=max(worst[2],l2(S@P-P))
        D0=S-S@S
        Z=S-p
        assert l2(D0-(Z-p@Z-Z@p-Z@Z))<1.e-11
        # b=u+b^2. Recover g=b/(1-b)^2 coefficient by coefficient.
        b=np.zeros(13)
        for k in range(1,len(b)):
            b[k]=1. if k==1 else b[1:k]@b[k-1:0:-1]
        g=b.copy()
        den=np.convolve(np.eye(1,13,0)[0]-b,np.eye(1,13,0)[0]-b)
        for k in range(1,len(b)):
            g[k]-=den[1:k+1]@g[k-1::-1]
        y=0*I
        estimates=[]
        for k in range(1,len(g)):
            y=y+g[k]*np.linalg.matrix_power(D0,k)
            M=S-adj(F)@F@y@adj(F)@F
            estimates.append(l2(M-P))
            worst[3]=max(worst[3],l2((M-P)@P),l2(P@(M-P)))
            assert l2(M)<1+1.e-11
        assert estimates[0] > 1.e-7 and estimates[-1] < 1.e-11
        worst[4]=max(worst[4],estimates[-1])
    assert max(worst)<1.e-10
    print("LT and AT with degenerate free input, 4 random systems, 2 order doublings")
    print("Full coefficient cancellation, row kernel and phase acceptance residuals below 1e-10")
    print("All 12 failure polynomial truncations fixed the target on both sides")
    print("Final rejection error below 1e-11 on each finite instance")


def sparse():
    # Reentrant graph. Pieces A and B send two wires in opposite directions.
    # A computes gate 0, waits for a different wire, then computes gate 2.
    # B computes gate 1. The two cuts have one Bell pair each.
    for _ in range(12):
        def unitary():
            M=rand(4)
            return expm(1j*(M+adj(M)))
        a,b,c=unitary(),unitary(),unitary()
        expected=embed(c,[0,2],3)@embed(b,[1,2],3)@embed(a,[0,1],3)
        a,b,c=[x.reshape(2,2,2,2) for x in (a,b,c)]
        # x,y,z inputs. a's second output h is b's first input j.
        # b's second output k is c's second input l.
        phi=np.eye(2)/np.sqrt(2)
        actual=np.einsum("ahxy,tnjz,ubas,ho,jo,nv,sv->utbxyz",
                         a,b,c,phi,phi,phi,phi,optimize=True).reshape(8,8)
        assert l2(4*actual-expected)<1.e-12
        U=unitary()
        L=rand(4)
        V=expm(1j*1.e-7*(L+adj(L)))@U
        x=np.array([[0,1],[1,0]])
        z=np.diag([1,-1])
        pauli=[np.eye(2),x,z,x@z]
        delta=4.e-6
        rec=V.copy()
        for l,r in product(pauli,repeat=2):
            w=np.kron(l,r)
            coeff=4*np.trace(adj(w)@(U-V))/delta
            assert abs(coeff)<=1
            rec+=delta/16*coeff*w
        assert l2(rec-U)<1.e-13
    print("SC exact library residual and Bell contractions with reentrant pieces, 12 trials")


def boundary_and_intervals():
    cutcount=tot=0
    for it in range(72):
        side=12; D=5; B=7
        n=120
        coords=np.indices((side,side)).reshape(2,-1).T
        def addresses():
            xy=rng.integers(0,side,2)
            v=rng.integers(-1,2,2)
            yy=np.clip(xy+v,0,side-1)
            return sorted({int(a[0]*side+a[1]) for a in (xy,yy)})
        ls=[addresses() for _ in range(n)]
        def tiles(a,b):
            return [set(tuple((coords[w]+[a,b])//D) for w in s) for s in ls]
        parts=min((tiles(a,b) for a,b in product(range(D),repeat=2)),
                  key=lambda x:sum(len(v)>1 for v in x))
        count=sum(len(t)>1 for t in parts)
        assert count*D<=2*n
        use={}; last={}; cut=0
        for j,(t,ws) in enumerate(zip(parts,ls)):
            if len(t)>1: p=('bridge',j)
            else:
                block=next(iter(t))
                u=use.get(block,0)
                p=(block,u//B)
                use[block]=u+1
            for w in ws:
                cut+=int(w in last and last[w]!=p)
                last[w]=p
        assert cut<=4*count+sum((u-1)//B for u in use.values())*D*D
        cutcount+=cut
        intervals=[]
        for i in range(n+1):
            l,r=sorted(rng.integers(0,side**2,2))
            intervals.append((l,r))
        for w in range(side**2):
            a=len(intervals)
            pos=[-1]+[i for i,s in enumerate(ls) if w in s]+[n]
            hits=[i for i,(l,r) in enumerate(intervals) if l<=w<=r]
            kept=[p+1 for p,q in zip(pos,pos[1:]) if any(p<i<=q for i in hits)]
            assert len(kept)<=len(pos)-1
            for p,q in zip(pos,pos[1:]):
                assert any(p<i<=q for i in kept)==any(p<i<=q for i in hits)
                tot+=1
    print("SC mesh and temporal cut counts in 72 programs,",cutcount,"cuts,",tot,"wire gaps")


def overlap():
    # Overlapping sets of active letters use one similarity but orthogonal kernels.
    worst=0.
    for _ in range(10):
        n=6
        I=np.eye(2**n)
        T=I
        for i in [0,2,4,1,3]:
            T=(I+0.16*embed(rand(4),[i,i+1],n))@T
        q=[T@embed(np.diag([0,1]),[i],n)@np.linalg.inv(T) for i in range(n)]
        def kernel(lst):
            w,v=np.linalg.eigh(sum(adj(q[j])@q[j] for j in lst))
            assert w[2**(n-len(lst))]>.2
            return v[:,w<1.e-8]@adj(v[:,w<1.e-8])
        for radius in range(2,5):
            A=set(range(radius))
            B=set(range(radius-1,n))
            small=kernel({0}); pa=kernel(A); pb=kernel(B); pu=kernel(A|B)
            m=pb+0.0005*(I-pb)
            eps=l2((I-small)@m@pa)
            for _ in range(16):
                v=rand(2**n)[:,0]
                loss=(l2(v)**2-l2(m@v)**2)**.5
                worst=max(worst,l2((I-small)@m@v)-l2((I-pa)@v)-eps*l2((I-pu)@v))
                assert l2((I-pb)@v)<=2*loss
            assert l2(m@pu-pu) < 1.e-10
    assert worst<1.e-10
    print("PC joint-kernel transport and loss inequalities on 30 overlapping sublist pairs")


if __name__=="__main__":
    triangular()
    sparse()
    boundary_and_intervals()
    overlap()
