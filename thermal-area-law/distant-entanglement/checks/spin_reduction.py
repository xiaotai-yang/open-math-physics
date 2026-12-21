"""Independently compare full thermal spin marginals with the flux-sector recipe.

Uses only numpy. Also checks a local Majorana dilation with nonzero marginal
covariances, and a partial-transpose witness in a larger Clifford algebra.
"""
from itertools import product
import numpy as np
from certificate import X,Y,Z,I,tensor,gammas,mv,label

def hermitian_function(K,f):
    E,U=np.linalg.eigh(K)
    return (U*f(E))@U.conj().T

def pfaff(M):
    if len(M)==0:
        return 1
    ans=0
    for j in range(1,len(M)):
        keep=[i for i in range(1,len(M)) if i!=j]
        ans+=(-1)**(j-1)*M[0,j]*pfaff(M[np.ix_(keep,keep)])
    return ans

def term(links,M):
    out=np.eye(len(links[0]),dtype=complex)
    for i in M:
        out=out@links[i]
    return out

def spin_ring():
    n=8
    keep=[0,1,2,4,5,6]
    L=[0,1,4,5]
    # Eight physical spins on a cycle. Each edge has a distinct
    # generator at each of its vertices.
    links=[tensor(*(X if j==i else Y if j==(i+1)%n else I for j in range(n)))
           for i in range(n)]
    central=term(links,range(n)) # i^8=1
    J=np.array([.31,-.19,.26,.12,.27,-.3,.09,.17])
    H=sum(j*e for j,e in zip(J,links))-.13*central
    def reduce(rho):
        perm=keep+[3,7]
        t=rho.reshape([2]*(2*n)).transpose(perm+[j+n for j in perm])
        return np.trace(t.reshape([64,4,64,4]),axis1=1,axis2=3)

    local=[tensor(*(X if j==i else Y if j==(i+1)%n else I for j in keep)) for i in L]
    c=gammas(n)
    for beta in [1.6,4.1,8.2]:
        rho=hermitian_function(H,lambda E: np.exp(-beta*(E-E.min())))
        rho/=np.trace(rho)
        result=np.zeros((64,64),complex)
        for z in [1,-1]:
            block=(rho+z*central@rho)/2
            prob=np.trace(block).real
            reduced=reduce(block)/prob
            # In each sector the chord carries sign z.
            Major=[1j*c[j]@c[(j+1)%n] for j in range(n)]
            Major[-1]*=z
            ham=sum(j*e for j,e in zip(J,Major))
            G=hermitian_function(ham,lambda E:np.exp(-beta*E))
            G/=np.trace(G)
            K=np.zeros((n,n))
            for j in range(n):
                K[j,(j+1)%n]=2*J[j]*(z if j==n-1 else 1)
            K-=K.T
            cov=(1j*hermitian_function(1j*K,lambda E:np.tanh(beta*E/2))).real
            pred=np.zeros_like(reduced)
            err=0
            for mask in range(16):
                ids=[j for j in range(4) if (mask>>j)&1]
                spin=term(local,ids)
                ferm=term(Major,[L[j] for j in ids])
                moment=np.trace(ferm.conj().T@G)
                axes=[k for j in ids for k in [L[j],L[j]+1]]
                # Build <gamma_i gamma_j> with an exact same-mode contraction on repeated indices.
                W=(np.eye(n)-1j*cov)[np.ix_(axes,axes)]
                upper=np.triu(W,1)
                wick=np.conj(1j**len(ids)*pfaff(upper-upper.T))
                err=max(err,abs(wick-moment))
                pred+=moment*spin/64
            diff=np.linalg.norm(pred-reduced)
            assert err<1e-10 and diff<1e-10
            result+=prob*pred
            print(f"Cycle, b={beta:.1f}, sector {z:+}, p={prob:.6g}, Wick residual {err:.2g}, "
                  f"full marginal residual {diff:.2g}")
        assert np.linalg.norm(result-reduce(rho))<1e-10

def dilation():
    rng=np.random.default_rng(1138)
    q=3-2*np.sqrt(2)
    m=4
    # On each side use four matched, four maximally mixed and four ancillary modes.
    def orth():
        return np.linalg.qr(rng.normal(size=(m,m)))[0]
    def local():
        v=np.zeros((m,m))
        for j in range(0,m,2):
            v[j,j+1]=rng.uniform(-.98,.98)
        O=orth()
        return O@(v-v.T)@O.T
    def sqrt(M):
        return hermitian_function(M,lambda x:np.sqrt(np.maximum(x,0))).real
    def data(V):
        absV=sqrt(-V@V)
        D=sqrt(np.eye(m)-absV)
        return D,sqrt(absV),V@np.linalg.inv(absV)
    worst=0.
    for _ in range(15):
        A,C=local(),local()
        DA,BA,SA=data(A)
        DC,BC,SC=data(C)
        O,P=orth(),orth()
        w=np.diag(rng.uniform(0,1,size=m))
        R=DA@O@w@P.T@DC*q
        target=np.block([[A,R],[-R.T,C]])
        left=np.column_stack((DA@O,np.zeros((m,m)),BA))
        right=np.column_stack((DC@P@w,DC@P@sqrt(np.eye(m)-w@w),BC))
        z=np.zeros((m,m))
        assert np.linalg.norm(left@left.T-np.eye(m))<1e-11
        assert np.linalg.norm(right@right.T-np.eye(m))<1e-11
        src=np.block([[z,z,z,q*np.eye(m),z,z],
                      [z,z,z,z,z,z],[z,z,SA,z,z,z],
                      [-q*np.eye(m),z,z,z,z,z],[z,z,z,z,z,z],[z,z,z,z,z,SC]])
        W=np.zeros((2*m,6*m))
        W[:m,:3*m]=left
        W[m:,3*m:]=right
        worst=max(worst,np.linalg.norm(W@src@W.T-target))
    assert worst<1e-10
    print(f"15 local covariance dilations, largest residual {worst:.2g}")

def witness():
    c=gammas(10)
    d=len(c[0])
    q=3-2*np.sqrt(2)
    # Common +1 eigenvector of c_j tensor c_j, found by commuting projections.
    v=np.random.default_rng(84).normal(size=(d,d)).astype(complex)
    for U in c:
        v=(v+U@v@U.T)/2
    v/=np.linalg.norm(v)
    terms=0j
    for k in range(1<<10):
        if k.bit_count()%2:
            continue
        U=mv(label(k,10),c)
        terms+=q**k.bit_count()*np.vdot(v,U@v@U.conj())/d**2
    exact=((1+1j*q)**10).real/d**2
    assert abs(terms-exact)<1e-10 and exact<0
    print(f"Output PT negative expectation from direct words {terms.real:.12g}")
if __name__=="__main__":
    spin_ring()
    dilation()
    witness()
