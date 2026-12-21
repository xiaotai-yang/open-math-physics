"""Matrix and component checks for the independent-row undistillability certificate."""
from math import sqrt
from itertools import product
import numpy as np

def tensor(*args):
    ret=np.ones((1,1),complex)
    for M in args:
        ret=np.kron(ret,M)
    return ret
I=np.eye(2)
X=np.array([[0,1],[1,0]])
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1,-1])
def gammas(m):
    return [tensor(*([Z]*(i//2)+[[X,Y][i%2]]+[I]*(m//2-i//2-1))) for i in range(m)]

def label(idx,m):
    return np.array([(idx>>i)&1 for i in range(m)],int)

def cocycle(x,y):
    return sum(x[i]*sum(y[:i]) for i in range(len(x)))%2

def mv(x,G):
    M=np.eye(len(G[0]),dtype=complex)
    for i in range(len(G)):
        if x[i]:
            M=M@G[i]
    return M

def p(y,u):
    return np.prod(np.where(y==0,(1+u)/2,(1-u)/2))

def blocks(m,u):
    pts=np.array([label(i,m) for i in range(1<<m)])
    h=2*u/(1+u*u)
    g=2*u/(1-u*u)
    P=np.array([(1+u*u)/2,(1-u*u)/2])
    w=pts.sum(axis=1)
    v=(w%2==0)
    eig=(((-1)**((w*(w-1))//2))*g**w)*v
    def one(s):
        q=tensor(*([[1,h],[h,0]] if j==0 else [[1,0],[0,-g**2]] for j in s[::-1]))
        return q*np.prod(P[s])*v[:,None]*v[None,:]
    def ptone(s):
        a=eig * (np.max(pts-s,axis=1)<=0)
        return np.outer(a,a)*np.prod(P[s])
    q=np.array([(one(s)+one(1-s))/2 for s in pts])
    pt=np.array([(ptone(s)+ptone(1-s))/2 for s in pts])
    weights=np.array([(p(y,u)+p(1-y,u))/2 for y in pts])
    F=(-1.)**((pts@pts.T+np.outer(w,w))%2)/sqrt(len(pts))
    D=np.array([len(pts)*(F@(np.diag(weights*weights[np.arange(len(pts))^s])))@F for s in range(len(pts))])
    assert np.max(np.abs(D[:,:,0]-q[:,:,0]))<1e-11
    # Direct binary transformation, without building a Hilbert-space Choi matrix.
    dsum=np.arange(len(pts))
    a=dsum[:,None]
    b=dsum[None,:]
    v=a^b
    signs=(-1.)**((w*(w-1))//2)
    err=max(np.max(np.abs(q[t^v,a,b]*signs[v]-pt[t])) for t in dsum)
    assert err<1e-11,err
    mm=min(np.min(np.linalg.eigvalsh(D+q)),np.min(np.linalg.eigvalsh(D-q)),
           np.min(np.linalg.eigvalsh(pt)))
    assert mm > -1e-11,mm
    return pts,F,weights,D,q,pt,err,mm

def pt_in(M,d):
    return M.reshape(d*d,d*d,d*d,d*d).transpose(0,3,2,1).reshape(M.shape)

def choi_check(m,u):
    pts,F,weights,D,q,pt,err,mm=blocks(m,u)
    d=1<<(m//2)
    G=gammas(m)
    P=[mv(x,G) for x in pts]
    # Explicit solution of J_0 bar(U) J_0^†=U from a product of generators.
    J0=next(V for V in P if all(np.allclose(V@g.conj()@V.conj().T,g) for g in G))
    for a,b in product(range(1<<m),repeat=2):
        assert np.allclose(P[a]@P[b],(-1)**cocycle(pts[a],pts[b])*P[a^b])
    Dsum=np.zeros((d**4,d**4),complex)
    joint=Dsum.copy()
    cand=Dsum.copy()
    ptcand=Dsum.copy()
    for s in range(1<<m):
        V=[]; Vr=[]
        for y in range(1<<m):
            U=tensor(P[s^y],P[y].conj())
            r=U.reshape(-1)
            Dsum+=weights[y]*weights[s^y]*np.outer(r,r.conj())
            sign=(-1)**cocycle(pts[s],pts[y])
            V.append(sign*r/d)
            Vr.append(sign*(U@tensor(J0,J0.conj())).reshape(-1)/d)
        V=np.column_stack(V) @ F
        Vr=np.column_stack(Vr) @ F
        joint+=V@D[s]@V.conj().T
        cand+=V@q[s]@V.conj().T
        ptcand+=Vr@pt[s]@Vr.conj().T
    assert np.max(abs(joint-Dsum))<1e-11
    phi=np.eye(d).reshape(-1,1)/sqrt(d)
    lifted=tensor(np.eye(d*d),phi)
    mismatch=np.max(abs((Dsum-cand)@lifted))
    ptmiss=np.max(abs(ptcand-pt_in(cand,d)))
    assert mismatch<1e-11 and ptmiss<1e-11
    eig=[np.min(np.linalg.eigvalsh(mat)) for mat in (Dsum-cand,Dsum+cand,pt_in(cand,d))]
    assert min(eig)>-1e-11
    out=lifted.conj().T@Dsum@lifted
    for a,b in product(range(1<<m),repeat=2):
        tau=np.trace(out@tensor(P[a],P[b].conj()))
        tgt=(u**(2*pts[a].sum()) if a==b and pts[a].sum()%2==0 else 0)
        assert abs(tau-tgt)<1e-11
    print(f"M={m}, a={u:.8f}, Choi matrix {d**4} by {d**4}")
    print(f"  matching and input-PT errors {mismatch:.3g}, {ptmiss:.3g}; smallest eigenvalues",
        ', '.join(f'{z:.3g}' for z in eig))

def ideal(M,u):
    # Minimal partial-transpose eigenvalue for the *even* coefficient family on full CAR.
    # Simultaneous signs for the transposed generators can all equal +1.
    ev=((1+1j*u*u)**M).real/2**M
    print(f"M={M}, witness eigenvalue of output PT {ev:.9g}")

if __name__=="__main__":
    for a in [.31,sqrt(2)-1]:
        for M in [2,4]:
            choi_check(M,a)
    for M in [6,8]:
        pts,F,pv,D,Q,pt,e,k=blocks(M,sqrt(2)-1)
        print(f"M={M}, {1<<M} blocks of size {1<<M}, formula residual {e:.3g}, "
              f"least certificate eigenvalue {k:.3g}")
    for M in [10,12,14]:
        ideal(M,sqrt(2)-1)
