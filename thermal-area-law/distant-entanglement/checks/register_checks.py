"""Independent finite checks for the register argument. Run with Python and numpy.

The tests cover the signed trial, the averaging of arbitrary entangled payloads,
the local clock controls on invalid words, and the constants in the link model.
They are finite tests, not a verification of the asymptotic reductions.
"""
import itertools as it
import math
import numpy as np

rng = np.random.default_rng(918672)
eye = np.eye
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1., -1.])
Q = (X + 0.6 * Z + Y * 0.9) / math.sqrt(1 + .6**2 + .9**2)
def kron(*args):
    out = eye(1)
    for v in args:
        out = np.kron(out, v)
    return out

def mat(n,m):
    return rng.normal(size=(n,m)) + 1j*rng.normal(size=(n,m))

def unitary(n):
    return np.linalg.qr(mat(n,n))[0]

def trace_distance(x,y):
    return .5 * np.linalg.svd(x-y, compute_uv=False).sum()

def norm(x):
    return np.linalg.norm(x, ord=2)

def part(psi, keep):
    n = psi.ndim
    dims = math.prod(psi.shape[j] for j in keep)
    v = psi.transpose(tuple(keep) + tuple(j for j in range(n) if j not in keep))
    v = v.reshape(dims, -1)
    return v @ v.conj().T

def act(psi, gate, on):
    order = tuple(on) + tuple(j for j in range(psi.ndim) if j not in on)
    rotated = psi.transpose(order)
    v = gate @ rotated.reshape(len(gate), -1)
    return v.reshape(rotated.shape).transpose(np.argsort(order))

def trial():
    # One small core, p, root, two leaves.  The lead states may depend on
    # the particular address.  The register dimension per position is 4.
    n=6
    d=4
    psi=mat(d**n,2)
    psi=(psi/np.linalg.norm(psi)).reshape([d]*n+[2])
    def sign(w):
        return (-1)**sum(a>b for i,a in enumerate(w) for b in w[i+1:])
    words = [w for w in it.permutations(range(n)) if w[-2]<3<=w[-1]]
    lookup = {w: sign(w) for w in words}
    opts = [unitary(2*d) for _ in range(n)]
    obs = [u.conj().T @ kron(eye(d), Z) @ u for u in opts]
    target = sum(np.vdot(psi, act(psi,obs[j],(j,n))) for j in range(n))
    got = 0
    maxerr = 0
    checks = 0
    for w in words:
        bare = psi.transpose(w+(n,)) * lookup[w]
        for i,j in [(0,1),(1,2),(2,3),(3,4),(3,5)]:
            v=list(w)
            v[i],v[j]=v[j],v[i]
            v=tuple(v)
            if v not in lookup:
                continue
            checks+=1
            other = psi.transpose(v+(n,)) * lookup[v]
            maxerr = max(maxerr, np.max(np.abs(other+bare.swapaxes(i,j))))
        for site in [4,5]:
            got += 3*np.vdot(bare, act(bare,obs[w[site]],(site,n)))/len(words)
    assert maxerr < 1e-10 and abs(got-target) < 1e-10
    print(f"Signed exchange test on {len(words)} words and {checks} allowed moves")
    print(f"  amplitude residual {maxerr:.3g}, leaf-interaction residual {abs(got-target):.3g}")

def clock():
    # Each word has three bits per edge.  The first two represent
    # independently placed locks.  The third performs the data operation.
    # Edge 0 is inside the core. Edge 1 joins it to p. Edge 2 goes outside.
    # Only edge 2's first lock is visible to the local decoder.
    # All superpositions include inconsistent lock and clock sectors.
    words = list(it.product([0,1], repeat=9))
    sel = {}
    matches={}
    legal = { (1,)*i+(0,)*(3-i) for i in range(4) }
    for w in words:
        active=[]
        for e in range(3):
            y=w[e*3:e*3+3]
            valid = y in legal and y[1] == 1
            if e > 0 and w[3*e-2] == 1:
                valid=False
            if e < 2 and w[3*e+3] == 1:
                valid=False
            if valid and y[2] == 1:
                active.append(e)
        assert not any(e+1 in active for e in active)
        sel[w] = active
        matches.setdefault(w[:7],set()).add(tuple(e for e in active if e!=2))
    assert all(len(v)==1 for v in matches.values())
    gates=[unitary(4) for _ in range(3)]
    worst=0.
    for _ in range(8):
        data=mat(len(words),32)
        data=data.reshape((len(words),2,2,2,2,2))/np.linalg.norm(data)
        full=np.zeros_like(data)
        local=np.zeros_like(data)
        for i,w in enumerate(words):
            v=data[i]
            for e in reversed(sel[w]):
                v=act(v,gates[e],(e,e+1))
            full[i]=v
            v=data[i]
            for e in next(iter(matches[w[:7]])):
                v=act(v,gates[e],(e,e+1))
            local[i]=v
        worst=max(worst, trace_distance(part(full,(1,2,5)),part(local,(1,2,5))))
    assert worst<1e-11
    print(f"Lock selection on {len(words)} words (including illegal ones)")
    print(f"  largest trace distance for joint core and reference after decoding {worst:.3g}")

def link(length):
    # One path, an arbitrary complex Pauli observable at each end.
    def single(op,i):
        return kron(eye(2**i),op,eye(2**(length-i-1)))
    left,right=single(X,0),single(X,length-1)
    H=sum(kron(eye(2**j),(kron(X,X)+kron(Y,Y))/4,eye(2**(length-2-j)))
          for j in range(length-1))
    l,U=np.linalg.eigh(H)
    l=l-l[0]
    ground=U[:,:1]
    D=(U*l) @ U.conj().T
    inv=(U[:,1:]/l[1:]) @ U[:,1:].conj().T
    cross=(ground.conj().T @ left @ inv @ right @ ground)[0,0].real
    assert abs(abs(cross)-2.)<1e-10
    # Choose controls to make the negative of the cross term Q tensor Y.
    G=kron(Q/2,eye(2),left)-np.sign(cross)*kron(eye(2),Y/2,right)
    P=kron(eye(4),ground)
    K=P.conj().T@G@kron(eye(4),inv)@G@P
    diag=K+kron(Q,Y)
    assert norm(diag-eye(4)*np.trace(diag)/4)<1e-11
    T=kron(eye(4),D)
    w=1e-6/length
    eps=4*math.sqrt(w*length*math.log(2*length))
    R=T+math.sqrt(w)*G+w*kron(K,eye(2**length))
    Y0=math.sqrt(w)*kron(eye(4),inv)@G@P
    g,U=np.linalg.eigh(eye(4)+Y0.conj().T@Y0)
    J=(P-Y0)@(U/np.sqrt(g))@U.conj().T
    assert norm(J.conj().T@J-eye(4))<1e-10
    lower=np.linalg.eigvalsh(R-eps*T).min()
    upper=np.linalg.eigvalsh(J.conj().T@R@J).max()
    const=eps*w*math.log(2*length)
    # Exact square-completion estimates, keeping the factors in the proof.
    P0=P@P.conj().T
    E=eye(len(T))-P0
    for sign in (+1,-1):
        assert np.linalg.eigvalsh(E@(eps*T+sign*math.sqrt(w)*G)@E).min()>-1e-11
    assert lower>=-2*eps*w*norm(K)/(1-2*eps)-1e-13
    assert upper<=(eps+norm(Y0)**2)*w*norm(K)+1e-13
    print(f"Even path length {length}, corner resolvent {cross:.7g}, "
          f"normalized lower and trial residuals {lower/const:.5g}, {upper/const:.5g}")

if __name__=="__main__":
    trial()
    clock()
    for n in [2,4,6]:
        link(n)
