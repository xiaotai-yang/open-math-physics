"""Check the cluster-to-unitary conversion for a transverse field.

Small systems illustrate the factorization and check the double commutator
identity. They are not large regular expanders and do not test asymptotics.
"""
from itertools import product
import numpy as np
from numpy.linalg import norm, eigh
from scipy.linalg import expm
from check_sector import kron, P, I, vec, dag
from check_encoding import parent


def test(n,J,h,lam):
    d=2**n
    Z=[kron(P[2] if i==j else I for j in range(n)).real for i in range(n)]
    X=[kron(P[0] if i==j else I for j in range(n)).real for i in range(n)]
    D=sum(h*(np.eye(d)-z)/2 for z in Z)-lam*sum(X)
    for i in range(n-1):
        D+=J*(np.eye(d)-Z[i]@Z[i+1])/2
    w=vec(expm(-D/2))
    target=w/norm(w)
    # The connected tag is not needed to test a finite matrix equality.
    ops=[]
    for i,j in product(range(d),repeat=2):
        if i+j==0:continue
        m=np.kron(np.eye(d),np.eye(d))[:,0]
        O=np.eye(d*d)
        for k in range(n):
            a=i>>k & 1
            b=j>>k & 1
            if a+b==0:continue
            row=kron(np.eye(2) if k0!=n-1-k else np.array([[1-a,0],[a,0]])
                     for k0 in range(n))
            col=kron(np.eye(2) if k0!=n-1-k else np.array([[1-b,0],[b,0]])
                     for k0 in range(n))
            O=O@np.kron(row,col)
        assert np.argmax(O@m)==i*d+j
        ops.append(O)
    T0=np.tensordot(w[1:]/w[0],ops,axes=1)
    T=sum(((-1)**(k-1)/k)*np.linalg.matrix_power(T0,k) for k in range(1,n+1))
    assert norm(expm(T)[:,0]-w/w[0])<1.e-12
    def gen(t):
        E=expm(t*T)
        G=(expm(-t*T)@(np.asarray(ops).transpose(0,2,1)@E[:,0]).T)[1:]
        c=np.linalg.solve(np.eye(d*d-1)-G,T[1:,0])
        B=np.tensordot(c,ops,axes=1)
        return B-B.T
    W0=np.eye(d*d)
    # Use fixed second-order steps with Richardson extrapolation to check
    # the normalized thermal amplitude and the energy cutoff below.
    def W(k):
        Q=W0.copy()
        for i in range(k):
            Q=expm(gen((i+.5)/k)/k)@Q
        return Q
    Wt=(4*W(20)-W(10))/3
    err=norm(Wt[:,0]-target)
    assert err<5.e-6,err
    e,V=eigh(D)
    seeds=[kron(p if j==i else I for j in range(n)) for i in range(n) for p in P]
    U=np.kron(V,V.conj())
    K=U@parent(e,[dag(V)@b@V for b in seeds])@dag(U)
    h0=dag(Wt)@K@Wt
    assert norm(h0[:,0])<5.e-5
    val,Q=eigh(h0)
    count=np.array([bin(i|j).count("1") for i,j in product(range(d),repeat=2)])
    f=np.diag(np.maximum(0,1.-count/(.8*n)))
    y=Q[:,1]
    c=f@(f@h0-h0@f)-(f@h0-h0@f)@f
    residual=abs(np.vdot(f@y,h0@(f@y))-val[1]*norm(f@y)**2+.5*np.vdot(y,c@y))
    assert residual<1.e-10
    print(f"n={n}, J={J}, h={h}, transverse={lam}, preparation error={err:.3g}, "
          f"cutoff identity residual={residual:.2g}")


if __name__=="__main__":
    for n in [2,3]:
        test(n,1.,4.,.09)
        test(n,3.,6.,.31)
