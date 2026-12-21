"""Finite tests of MR, ST, RL, CS and AW. No asymptotic certification."""
from itertools import product
import numpy as np
from scipy.linalg import norm, expm, polar, null_space
from deterministic_transfer import embed

rng=np.random.default_rng(88202026)
adj=lambda a: a.conj().T
l2=lambda a: norm(a,2)
I=np.eye(2)
pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
dirs=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/np.sqrt(3)
tetra=np.einsum("ij,jkl->ikl",dirs,pauli)


def rand(n):
    x=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return x/l2(x)


def herm(n):
    a=rand(n)
    return (a+adj(a))/2


def den(n):
    a=rand(n)
    t=.6*np.eye(n)+a@adj(a)
    return t/t.trace()


def power(a,p):
    w,v=np.linalg.eigh(a)
    assert min(w)>-1.e-10
    return (v*np.maximum(0,w)**p)@adj(v)


def tr_first(a,d):
    n=len(a)//d
    return np.trace(a.reshape(d,n,d,n),axis1=0,axis2=2)


def tr_last(a,d):
    n=len(a)//d
    return np.trace(a.reshape(n,d,n,d),axis1=1,axis2=3)


def tr_one(a,i,n):
    return np.trace(a.reshape(2**i,2,2**(n-i-1),2**i,2,2**(n-i-1)),
                    axis1=1,axis2=4).reshape(2**(n-1),2**(n-1))


def local_map(y,i,n,p):
    # y -> (1-p)y + p (I/2)_i tensor Tr_i y
    z=np.kron(I/2,tr_one(y,i,n))
    loc=np.array([i]+[j for j in range(n) if j!=i])
    order=np.argsort(loc)
    b=z.reshape([2]*2*n).transpose(list(order)+list(order+n)).reshape(2**n,2**n)
    return (1-p)*y+p*b


def choi(f,d):
    # Output first, input copy last.
    e=np.eye(d)
    return sum(np.kron(f(np.outer(a,b)),np.outer(a,b)) for a in e for b in e)/d


def reserve():
    n=3; N=2**n
    v=np.eye(N)+.16*rand(N)
    w=expm(1.4j*herm(N))
    F=np.diag(np.exp(np.arange(N)*.01))
    G=v@w@F
    r=np.linalg.solve(v,G)
    inv=np.linalg.inv(r)
    eps=1.e-8
    def noise(x,p):
        for i in range(n):
            x=local_map(x,i,n,p)
        return x
    def repair(x):
        a=inv@x@adj(inv)
        b=noise(a,-eps/(1-eps))
        return noise(r@b@adj(r),.15)
    c=choi(repair,N)
    c0=choi(lambda x: noise(x,.15),N)
    q=power(c0,-.5)
    assert l2(q@c@q-np.eye(N*N))<1.e-3
    assert np.linalg.eigvalsh(c).min()>0
    out=np.zeros_like(v)
    for j in range(N):
        x=np.diag(np.eye(N)[j])
        a=noise(x,eps)
        out+=v@repair(r@a@adj(r))@adj(v)/F[j,j]**2
    assert l2(out-v@adj(v))<1.e-12
    print("MR product noise, normalized Choi comparison and unweighted cancellation verified")


def movement():
    n=5
    J=np.eye(2**n)
    sites=[[0,2],[1,4],[1,2],[0,3],[3,4]]
    gates=[J+.18*embed(rand(4),s,n) for s in sites]
    def gram(i):
        Q=J
        for s,g in zip(sites,gates):
            if i not in s: Q=g@Q
        return adj(Q)@Q
    A=gram(-1)
    for trial in range(48):
        i=trial%3
        labels=[den(2) for _ in range(3)]
        w=labels[0]
        for t in labels[1:]:w=np.kron(w,t)
        def ei(X):
            a=tr_one(embed(labels[i],[i],n)@X,i,n)
            return embed(a,[j for j in range(n) if j!=i],n)
        D=A@np.linalg.inv(gram(i))
        z=rand(32)
        L=ei(z@D)@np.linalg.inv(ei(D))
        rhs=ei(z)+ei((z-ei(z))@(D-J))@np.linalg.inv(ei(D))
        assert l2(L-rhs)<1.e-11
        assert l2(ei(z@A)-ei(L@A))<1.e-11
        assert l2(tr_first(np.kron(w,np.eye(4))@(z-L)@A,8))<1.e-11
    print("ST local transport on 48 noncommuting inputs with two open spins verified")


def column(g,x):
    # Interior dimension 4. Output order is interior / open / extra copy.
    v=power(x,.5).reshape(4,4)
    return np.einsum("ilaj,ab->ilbj",g.reshape(4,2,4,2),v).reshape(32,2)


def ext(q):
    return np.column_stack([q,null_space(adj(q))])


def label_step():
    J=np.eye(8)
    M=J+.084*embed(rand(4),[1,2],3)
    V=J+.061*embed(rand(4),[0,1],3)
    R=J+1.e-5*embed(rand(2),[0],3)
    Gm=M@V
    G=R@Gm
    F=adj(G)@G
    Fm=adj(Gm)@Gm
    Y=Fm@np.linalg.inv(F)
    y=tr_last(Y,2)/2
    assert l2(Y-np.kron(y,I))<1.e-12
    taus=[den(2),den(2)]
    frames=[a[None]+.031*tetra for a in taus]
    base=np.kron(*taus)
    zs=list(product(range(4),repeat=2))
    inputs=[np.kron(frames[0][a],frames[1][b]) for a,b in zs]
    outputs=[]; channel=[]
    maxerr=0.
    for idx,(s,z) in enumerate(zip(inputs,zs)):
        x=(s@y+adj(y)@s)/2
        assert np.linalg.eigvalsh(x).min()>0
        outputs.append(x)
        L=column(Gm,s); M2=column(G,x)
        assert l2(adj(L)@L-adj(M2)@M2)<1.e-12
        U,P=polar(L); W,Q=polar(M2)
        update=ext(W)@adj(ext(U))
        maxerr=max(maxerr,l2(M2-update@L))
        # Include the slightly different Gram case, both columns and arbitrary inputs.
        Mt=M2@(I+.004*rand(2))
        Wt,Qt=polar(Mt)
        B=np.eye(32)+Wt@(Qt@np.linalg.inv(P)-I)@adj(Wt)
        assert l2(B@ext(Wt)@adj(ext(U))@L-Mt)<1.e-11
        channel.append(choi(lambda a:tr_last(update@L@a@adj(L)@adj(update),4),2))
    T=np.column_stack([v.ravel() for v in inputs])
    T1=np.column_stack([v.ravel() for v in outputs])
    perturb=np.linalg.solve(T,T1)-np.eye(16)
    f=np.linalg.solve(np.eye(16)+perturb,np.ones(16)).real
    assert norm(T1@f/16-base.ravel())<1.e-12
    fh=np.fft.fftn((f-1).reshape(4,4))/16
    wt=sum(abs(fh[a,b])*2**(int(a!=0)+int(b!=0)) for a,b in zs)
    assert wt<.5
    P=.5*np.eye(4)+.125*np.ones((4,4))
    g=np.linalg.solve(np.kron(P,P),f)
    assert min(g)>0 and min(P.ravel())>=.125
    assert max(abs(g-1))<=wt+1.e-12
    assembled=np.zeros_like(channel[0])
    for j,s in enumerate(zs):
        for k,z in enumerate(zs):
            assembled+=g[j]/16*P[s[0],z[0]]*P[s[1],z[1]]*channel[k]
    expected=choi(lambda a:G@np.kron(base,a)@adj(G),2)
    assert l2(assembled-expected)<1.e-11
    assert maxerr<1.e-11
    # Apply the new lifting at one site, including its old purification and label.
    cols=[]
    for z,t in enumerate(frames[0]):
        v=np.kron(power(t,.5).ravel(),np.eye(4)[z])
        cols.append(np.outer(v,v.conj()))
    dual=np.linalg.inv(np.column_stack([t.ravel() for t in frames[0]]))
    lift=lambda x:sum(c*w for c,w in zip(dual@x.ravel(),cols))
    for a in range(4):
        sigma=sum(P[a,b]*cols[b] for b in range(4))
        assert l2(lift(tr_last(sigma,8))-sigma)<1.e-12
        for x in tetra:
            assert l2(tr_last(lift(x),8)-x)<1.e-12
            assert np.linalg.eigvalsh(sigma+.001*lift(x)).min()>-1.e-12
    print("RL positive reweighting and controlled 16-label channel with an open reference verified")
    print("RL second lifting and perturbed polar extension residuals below 1e-11")


def smooth():
    for _ in range(12):
        a,b,c=4,2,2
        rho=den(a*b*c)
        ra=tr_last(rho,b*c)
        rb=tr_last(tr_first(rho,a),c)
        rab=tr_last(rho,c)
        root=power(rho,.5)
        m=root.reshape(a,b*c,a,b*c).transpose(0,2,1,3).reshape(a*a,(b*c)**2)
        u,s,v=np.linalg.svd(m)
        k=4
        cut=((u[:,:k]*s[:k])@v[:k]).reshape(a,a,b*c,b*c).transpose(0,2,1,3).reshape(root.shape)
        rnew=tr_last(cut@adj(cut),c)
        t=tr_first(rnew,a)
        assert np.linalg.eigvalsh(rb-t).min()>-1.e-12
        assert np.linalg.norm(rab-rnew,ord="nuc")<=2*norm(s[k:])+1.e-12
        for j in range(k):
            l=u[:,j].reshape(a,a)
            assert np.linalg.eigvalsh(ra-s[j]**2*l@adj(l)).min()>-1.e-12
        scale=k*l2(ra)/s[k-1]**2
        assert np.linalg.eigvalsh(scale*np.kron(np.eye(a),rb)-rnew).min()>-1.e-11
        w=power(rb,-.5-.3j)
        miss=np.eye(b)-adj(w)@t@w
        assert np.linalg.eigvalsh(miss).min()>-1.e-12
        d=power(rab,.3j)@power(rnew,.5)
        def rec(y):
            return d@np.kron(np.eye(a),w@y@adj(w))@adj(d)+np.trace(miss@y)*np.eye(a*b)/(a*b)
        J=choi(rec,b)
        assert np.linalg.eigvalsh(J).min()>-1.e-11
        assert l2(tr_first(J,a*b)-np.eye(b)/b)<1.e-11
        assert l2(rec(den(b)))<scale+1/(a*b)
    print("CS Schmidt truncation, marginal order and completed rotated recovery verified")


def simultaneous():
    for _ in range(48):
        x,y=rand(3),rand(4)
        u,p=polar(x);v,q=polar(y)
        F=np.kron(x,y)
        w=np.kron(u,v)
        assert l2(adj(w)@F-np.kron(p,q))<1.e-12
        z=rng.normal(size=12)+1j*rng.normal(size=12)
        z=z/norm(z)
        assert norm((F-w)@z)**2<=1-norm(F@z)**2+1.e-12
    print("CS product of compressed star polars tested on 48 entangled vectors")


if __name__=="__main__":
    reserve()
    movement()
    for _ in range(2):
        label_step()
    smooth()
    simultaneous()
