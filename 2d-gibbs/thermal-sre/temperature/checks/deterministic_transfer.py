"""Exact combinatorial and finite matrix tests of the work-space arguments."""
import math
from itertools import product
import numpy as np
from numpy.linalg import norm
from scipy.linalg import expm
from pressure_strip import herm, rand


def embed(u, indices, n):
    order = np.argsort(list(indices)+[i for i in range(n) if i not in indices])
    a = np.kron(u, np.eye(2**(n-len(indices))))
    return a.reshape([2]*(2*n)).transpose(list(order)+list(order+n)).reshape(2**n,2**n)


def permutation():
    total = 0
    for q in (2, 3, 4):
        maps = set()
        for a, af, lab, b, bf, other in product(range(q), repeat=6):
            out = (a, bf, other, b, (af+bool(a or b or other or bf))%q, lab)
            assert out not in maps and out[-1]==lab
            maps.add(out)
            if af == lab == 0:
                assert (out[4] == 0) == (a == b == bf == other == 0)
            total += 1
        assert len(maps) == q**6
    print(f"Reversible transfer and flag tested on {total} input words")


def transfer():
    # Six qubits, A and B in that order, each word, tag, one-bit label.
    s = np.zeros((64,64))
    for i, (a, af, lab, b, bf, other) in enumerate(product(range(2),repeat=6)):
        out = (a, bf, other, b, (af+bool(a or b or other or bf))%2, lab)
        s[np.ravel_multi_index(out,(2,)*6),i] = 1
    iz = np.zeros((8,8))
    iz[0,0] = 1
    p, q = np.kron(iz, np.eye(8)), np.kron(np.eye(8), iz)
    worst = 0.
    for _ in range(10):
        ua = embed(expm(3j*herm(16)), [0,3,4,5],6)
        ub = embed(expm(2j*herm(16)), [3,0,1,2],6)
        worst = max(worst, norm(q@ub@s@ua@p - q@ub@q@p@ua@p))
    print(f"Single transfer on coherent input residual {worst:.3g}")
    assert worst < 1.e-12


def fixed_point():
    # Separate three-dimensional label. Each label transmits identically.
    w = np.exp(1j*np.pi/3)
    z = np.exp(1.03j)
    at, goal = [], []
    for x in (1.,.18,.06,.23):
        u = np.sqrt(1-x*x)
        at.append(np.array([[x,-u],[u,x]]))
        goal.append(np.diag([1.,0.]))
    from scipy.linalg import block_diag
    v = np.kron(np.eye(3), block_diag(*at))
    r = block_diag(*goal)
    e = np.eye(3)
    mat = lambda i,j: np.kron(np.outer(e[i],e[j]),r)
    p = mat(0,0)
    pf, qf = mat(1,1), mat(2,2)
    def phase(z, comp):
        return np.eye(24)+(z-1)*p+(np.conj(z)-1)*comp
    swap = np.eye(24)-p-pf+mat(1,0)-mat(0,1)
    g = np.zeros(24)
    g[0]=1
    f = swap@g
    target = np.eye(24)+(z-1)*np.outer(g,g)+(np.conj(z)-1)*np.outer(f,f)
    errors, worst = [], 0.
    g0 = p@v@p
    for j in range(4):
        m = 3**j
        a = p@v@p
        exact = g0@np.linalg.matrix_power(g0.conj().T@g0,(m-1)//2)
        worst = max(worst,norm(a-exact))
        h = v.conj().T@phase(z,qf)@v
        err = norm(h@swap@h.conj().T@swap.conj().T-target,2)
        assert err<8*.23**m+1.e-11
        errors.append(err)
        v = v@phase(w,pf)@v.conj().T@phase(w.conjugate(),qf)@v
    assert worst<1.e-11
    print(f"Singular power identities residual {worst:.3g}")
    print("Opposite-phase errors for powers 1,3,9,27", *[f"{t:.3g}" for t in errors])


def compression():
    # One crossing qubit and preassigned arbitrary interior operator.
    # A common subspace must work for all possible outside input words and
    # each of the single-site faults, in superposition.
    k = 7
    inner = expm(.12*rand(2**k))
    inside = inner[:, :2]
    pauli = [np.array([[0.,1.],[1.,0.]]),np.array([[0.,-1j],[1j,0.]]),np.diag([1.,-1.])]
    all_terms = [inside]+[embed(p,[i],k)@inside for p in pauli for i in range(k)]
    basis, s, _ = np.linalg.svd(np.hstack(all_terms),full_matrices=True)
    rank = int(sum(s>1.e-9))
    assert rank<=2*(1+3*k)<2**(k-1)
    residual = norm(basis[:,rank:].conj().T@np.hstack(all_terms))
    assert residual<1.e-10
    # Illustrate the exponential dimension allowance with exact integers.
    for dim in range(2,9):
        for v in [256, 512, 1024]:
            words = sum(math.comb(v,j)*(dim**2-1)**j for j in range(v//128+1))
            assert words*dim**(v//4) <= dim**(v//2)
    print(f"Patch span residual {residual:.3g}. Integer sparse-volume bounds passed.")


if __name__ == "__main__":
    permutation()
    transfer()
    fixed_point()
    compression()
