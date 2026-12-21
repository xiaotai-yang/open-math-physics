"""Small noncommuting tests for the spatial field differential.

Compare the differentiated physical formula by finite differences with
a Bohr divided difference, including eigenvalue degeneracies, the paired
row correction and the extra rotation used to transport entropy. Also
check the telescoping decomposition by boxes.
"""
from itertools import product
import numpy as np
from numpy.linalg import norm, eigh
from scipy.special import ndtr
from check_sector import dag, P, I, kron


def thermal(H):
    e, u = eigh(H)
    w = np.exp(-e/2)
    return (u*(w/norm(w)))@dag(u)


def jump(H, p, z, v):
    e, u = eigh(H)
    q = e[:, None]-e[None, :]
    V = (dag(u)@p@u)*np.exp(-.25*(z-q)**2-1j*v*q)
    V *= (2*np.pi)**(-.25)*np.exp(-.5*max(0., z+.5))
    return u@V@dag(u)


def test(n, degenerate, rng):
    d = 2**n
    cols = [kron(P[k] if i == j else I for i in range(n))
            for j in range(n) for k in range(3)]
    D = sum(c*kron(w) for c, w in zip(rng.normal(size=d*d), product([I,*P], repeat=n)))
    e, u = eigh(3.4*D/norm(D))
    if degenerate:
        e[1::2] = e[::2]
    Pk = [dag(u)@p@u for p in cols]
    x = e[:, None]-e[None, :]
    H = np.diag(e)
    weights = ndtr((1.6-x)/2)-ndtr((-1.6-x)/2)
    B = [p*weights for p in Pk]
    W = B[0]@B[-1]
    W = .5*(W+dag(W)) + .4*B[1]
    psi = thermal(H)
    rho = psi@psi
    m = np.divide(np.tanh(x/4),x,out=np.full_like(x,.25),where=x!=0.)
    A = -m*(W-np.trace(W@rho)*np.eye(d))
    A1 = A*np.cosh(x/16)**32
    ds = 4.e-6
    der = (thermal(H+ds*W)-thermal(H-ds*W))/(2*ds)
    errors = [norm(der-A@psi-psi@A),
              norm(A1/np.cosh(x/16)**32-A)]
    r, w = np.polynomial.legendre.leggauss(30)
    r = (r+1)/2
    w = w/2
    trial = rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    trial /= norm(trial)
    def comm(M, X):
        return M@X-X@M
    def mult(Y):
        return A@Y+Y@A
    for z,v in [(-1.7, .36), (.6, -.84), (1.2, .11)]:
        c = (2*np.pi)**(-.25)*np.exp(-.5*max(0,z+.5))
        p = Pk[0]
        V = jump(H,p,z,v)
        def kernel(y):
            return c*np.exp(-.25*(z-y)**2-1j*v*y)*(.5*(z-y)-1j*v)
        ans = np.zeros_like(p)
        for a,b,k in product(range(d),repeat=3):
            ans[a,b] += W[a,k]*p[k,b]*(w@kernel(x[k,b]+r*x[a,k]))
            ans[a,b] -= p[a,k]*W[k,b]*(w@kernel(x[a,k]+r*x[k,b]))
        diff = (jump(H+ds*W,p,z,v)-jump(H-ds*W,p,z,v))/(2*ds)
        errors.append(norm(ans-diff))
        def row(t, Y):
            G = H+t*W
            return jump(G,p,z,v)@Y-Y@dag(jump(G,p,-1-z,v))
        actual = (row(ds,trial)-row(-ds,trial))/(2*ds)
        actual += row(0,mult(trial))-mult(row(0,trial))
        Z = ans+comm(V,A)
        expected = Z@trial-trial@(np.exp(x/2)*Z)
        errors.append(norm(actual-expected))
    assert max(errors) < 1.e-7
    return max(errors)


def check_boxes():
    # Coefficients of every three-by-three Pauli support, for two anchors.
    positions = list(product(range(3), repeat=2))
    by = np.array([[int(v)&1 for v in (w >> j for j in range(9))]
                   for w in range(512)])
    for a in [(1,1), (0,1)]:
        def proj(box):
            b,c,d,e=box
            outside = [j for j,(x,y) in enumerate(positions) if not (b<=x<=c and d<=y<=e)]
            return (by[:,outside].sum(axis=1)==0).astype(int)
        pieces = []
        for box in product(range(3),repeat=4):
            i,j,h,k=box
            if not (i<=a[0]<=j and h<=a[1]<=k):
                continue
            moves = [int(i<a[0]), int(j>a[0]), int(h<a[1]), int(k>a[1])]
            out = np.zeros(512,dtype=int)
            for step in product(*[range(1+v) for v in moves]):
                b = [box[l]+(-1)**l*step[l] for l in range(4)]
                out += (-1)**sum(step)*proj(b)
            pieces.append(out)
        assert min(x.min() for x in pieces)>=0
        assert np.all(sum(pieces)==1)


if __name__ == "__main__":
    rng=np.random.default_rng(55213)
    check_boxes()
    errors=[test(n,flag,rng) for n,flag,i in product([2,3],[True,False],range(2))]
    print("Checked all 512 supports at two anchors.")
    print("Maximum field differential error across eight samples",max(errors))
