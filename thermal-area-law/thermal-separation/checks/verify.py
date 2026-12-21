"""Numerical consistency checks for trace-norm separation, not a proof.
Usage: python verify.py (Python 3 and NumPy). No input files."""
import numpy as np
from itertools import product
from math import prod
rng=np.random.default_rng(91218)
dot=np.vdot
tr=np.trace
adj=lambda a:a.conj().T
fro=lambda a:np.linalg.norm(a)
op=lambda a:np.linalg.norm(a,2)
tn=lambda a:np.linalg.norm(a,'nuc')
herm=lambda a:(a+adj(a))/2
cr=lambda shape:rng.normal(size=shape)+1j*rng.normal(size=shape)
def dm(n):
    X=cr((n,n+1))
    p=X@adj(X)+.13*np.eye(n)
    return p/tr(p)
def func(a,f):
    w,u=np.linalg.eigh(herm(a))
    return (u*f(w))@adj(u)
def pw(a,z):
    return func(a,lambda x:x**z)
def entropy(a):
    p=np.linalg.eigvalsh(a)
    return -np.dot(p,np.log(p))
def pt(a,d,i):
    axes=list(range(2*len(d)))
    axes[i],axes[len(d)+i]=axes[i+len(d)],axes[i]
    return a.reshape(d+d).transpose(axes).reshape(a.shape)
def keep(a,d,indices):
    rest=[i for i in range(len(d)) if i not in indices]
    r=prod(d[i] for i in indices)
    ind=list(indices)+rest
    out=a.reshape(d+d).transpose(ind+[x+len(d) for x in ind])
    return np.einsum("ikjk->ij",out.reshape(r,-1,r,len(a)//r))
def lift(a,d,ind):
    idx=list(ind)+[i for i in range(len(d)) if i not in ind]
    newdims=[d[i] for i in idx]
    v=np.kron(a,np.eye(prod(d)//len(a)))
    order=list(np.argsort(idx))
    return v.reshape(newdims+newdims).transpose(order+[k+len(d) for k in order]).reshape(v.shape)
def vecdm(mat):
    return np.outer(mat.ravel(),mat.ravel().conj())
def runchoi(J,x,m):
    return np.einsum("iajb,ij->ab",J.reshape(m,-1,m,len(J)//m),x)
def tests(J,r,m,z):
    X=herm(cr((r*z,r*z)))
    X/=op(X)
    N=np.einsum('iaub,jbka->ikuj',X.reshape(r,z,r,z),J.reshape(m,z,m,z)).reshape(r*m,r*m)
    assert op(N)<1+1e-8
    assert op(pt(N,[r,m],1))<2+1e-8
def check1(rich):
    # Orientation P F G. Both orientations are calculated, including the discarded copy.
    p,f,g=2,3,4
    d=[p,f,g]
    state=dm(prod(d))
    if rich:
        # Vary the rank and spectral skew to exercise the filter with negative eigenvalues.
        # Pure/identity noise by itself need not give a nonzero partial-transpose defect.
        R=cr((prod(d),rng.integers(2,10)))
        state=(state+.97*R@adj(R))/(1+.97*tr(R@adj(R)))

    if rich==2:
        sw=np.eye(f*g)
        for i in range(f):
            for j in range(f):
                sw[i*g+j]=np.eye(f*g)[j*g+i]
        H=np.kron(np.eye(p),sw)+.005*herm(cr((p*f*g,p*f*g)))
        state=func(H,lambda x:np.exp(.12*x))
        state=state/tr(state)
    PF=keep(state,d,[0,1])
    FG=keep(state,d,[1,2])
    F=keep(state,d,[1])
    delta=entropy(PF)+entropy(FG)-entropy(F)-entropy(state)
    a=.5+1j*(7.9 if rich==2 else rng.normal())
    X=pw(state,a)
    PFl=lift(pw(PF,a),d,[0,1])
    FGl=lift(pw(FG,a),d,[1,2])
    Fl=lift(pw(F,-a),d,[1])
    A=PFl@Fl@FGl
    B=FGl@Fl@PFl
    assert abs(fro(A)-1)<1e-9 and abs(fro(B)-1)<1e-9
    # F->G isometry obtained by multiplying on the physical F.
    V=np.einsum('iajb,jk->iabk',pw(FG,a).reshape(f,g,f,g),pw(F,-a)).reshape(f*g*g,f)
    assert fro(adj(V)@V-np.eye(f))<1e-9
    out=(np.kron(np.eye(p),V)@PF@np.kron(np.eye(p),adj(V)))
    PG=keep(out,[p,f,g,g],[0,2])
    assert fro(PG-keep(vecdm(B),d+d,[0,2]))<1e-9
    nu=keep(vecdm(X),d+d,[4,2])
    eta=keep(vecdm(pw(FG,a)),[f,g,f,g],[2,1])
    assert fro(eta-keep(vecdm(A),d+d,[4,2]))<1e-9
    # The rotated reference in the weighted Choi state.
    s=F.T
    rot=np.kron(pw(s,-a.imag*1j),np.eye(g))
    omega=rot@nu@adj(rot)
    assert fro(keep(omega,[f,g],[0])-s)<1e-9
    w=keep(func(pt(omega,[f,g],1),np.abs),[f,g],[0])
    normed=np.kron(pw(w,-.5),np.eye(g))
    J0=normed@omega@normed
    tail=keep(omega,[f,g],[1])-runchoi(J0,F,f)
    assert np.min(np.linalg.eigvalsh(tail))>-1e-8
    J=J0
    if tr(tail).real>1e-10:
        J=J+np.kron(np.eye(f)-keep(J0,[f,g],[0]),tail/tr(tail))
    assert fro(keep(J,[f,g],[0])-np.eye(f))<1e-7
    assert fro(runchoi(J,F,f)-keep(omega,[f,g],[1]))<1e-7
    for i in range(6):tests(J,2,f,g)
    sq=np.kron(pw(s,.5),np.eye(g))
    assert tn(sq@J@sq-omega)<6*max(0,tr(w).real-1)**.5+1e-7
    O,Q=cr((f,f)),cr((g,g))
    P=lift(O,d,[1])
    R=lift(Q,d,[2])
    assert abs(tr(pt(nu,[f,g],0)@np.kron(O,Q))-tr(adj(X)@R@X@P))<1e-8
    for b1 in [a.imag,.17]:
        U=pw(state,1j*b1)
        assert abs(tr(pw(state,1-1j*b1)@R@U@P)-tr(state@adj(U)@R@U@P))<1e-8
        assert abs(tr(adj(U)@R@pw(state,1+1j*b1)@P)-tr(state@P@adj(U)@R@U))<1e-8
    # Check gradient at common scale in the PPT lemma with V=G, U=P, B=F.
    H=herm(cr((p*g,p*g)))
    H/=max(op(H),op(pt(H,[p,g],1)))
    M=lift(H,d,[0,2])
    x,v=np.linalg.eigh(FG)
    y,u=np.linalg.eigh(np.kron(F,np.eye(g)))
    ov=adj(u)@v
    ff=lambda Z:lift(Z,d,[1,2])
    vM=lift(PF,d,[0,1])
    W=lambda t: ff(u@((x/(x+t*y[:,None]))*ov)@adj(v))
    Wp=lambda t:ff(u@((-x*y[:,None]/(x+t*y[:,None])**2)*ov)@adj(v))
    t=1.234
    D=t*M@Wp(t)
    I=np.eye(len(X))
    aa=lambda t:tr(state@adj(I-W(t))@M@(I-W(t)))
    bb=lambda t:tr(vM@M@W(t)@adj(W(t)))
    gg=lambda z:tr(state@adj(I-z)@(I-z))+t*tr(vM@z@adj(z))
    h=1e-5
    lhs=(gg(W(t)+h*D)-gg(W(t)-h*D))/(2*h)
    rhs=t*(aa(t+h)-aa(t-h)+t*(bb(t+h)-bb(t-h)))/(2*h)
    assert abs(lhs-rhs)<1e-7
    # Fourier Plancherel check by quadrature in modular time and logarithmic scale.
    ev,eu=np.linalg.eigh(state)
    vy,vu=np.linalg.eigh(vM)
    def gap(z):
        t=np.exp(z)
        wt=W(t)
        Z=vu@((ev/(ev+t*vy[:,None]))*(adj(vu)@eu))@adj(eu)
        e=wt-Z
        return (tr(state@adj(e)@e).real,t*tr(vM@e@adj(e)).real)
    bounds=np.arange(-42,42,.25)
    q=np.array([gap(z) for z in bounds]).sum(0)*.25
    assert abs(q.sum()-delta)<1e-8
    def integrand(u):
        a=.5+1j*u
        approx=np.kron(pw(PF,a),np.eye(g))@np.kron(np.eye(p),np.kron(pw(F,-a),np.eye(g))@pw(FG,a))
        return fro(pw(state,a)-approx)**2*np.pi/2/np.cosh(np.pi*u)**2
    integral=sum(integrand(v) for v in np.arange(-8,8,.05))*.05
    assert abs(integral-q[1])<1e-8 and integral<delta
    return tr(w).real-1,abs(integral-q[1])
def check2():
    # Direct qubit Hamiltonian in the occupation basis, no call to the Jordan-Wigner map.
    for n in [2,3,4,5]:
        w=.01/n**.5
        b=20*n/.01**2
        L=2*n
        N=1<<L
        H=np.zeros((N,N))
        W=np.zeros_like(H)
        s=np.arange(N)
        for i in range(L-1):
            j=i+1
            idx=s[((s>>i)^(s>>j))&1==1]
            H[idx,idx^(3<<i)]=.5*(w if i in [0,L-2] else 1)
        idx=s[((s>>0)^(s>>(L-1)))&1==1]
        W[idx,idx^1^(1<<(L-1))]=1
        e,V=np.linalg.eigh(H)
        v=V[:,0]
        p=np.exp(-b*(e-e[0]))
        p/=p.sum()
        thermal=abs(np.dot(p,np.sum(V*(W@V),axis=0)))
        gs=abs(v@W@v)
        M=np.diag([w]+[1.]*(n-2)+[w])+np.diag(np.ones(n-1),-1)
        u,sv,vh=np.linalg.svd(M)
        polar=abs((u@vh)[0,-1])
        assert abs(gs-polar)<1e-8
        assert abs(p[0]-np.prod(1/(1+np.exp(-b*sv/2)))**2)<2e-8
        assert gs>.98 and thermal>.9
        print("sites %d | ground witness %.10f | thermal witness %.10f | excited weight %.3g"%(L,gs,thermal,1-p[0]))
if __name__=='__main__':
    checks=np.array([check1(i%3) for i in range(12)])
    print('Complex density, filter, gradient, two orientations and rotation checks passed: 12 independent trials.')
    print('Maximum Plancherel integration error: %.2g'%checks[:,1].max())
    print('Max. transposed reference norm excess in trials: %.5g'%checks[:,0].max())
    assert checks[:,0].max()>.05
    check2()
