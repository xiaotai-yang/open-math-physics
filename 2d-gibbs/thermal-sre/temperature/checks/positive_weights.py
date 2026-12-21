"""Independent finite checks of the exact-weight argument.

The half-chain minor comparison uses Decimal arithmetic and explicit sine
eigenvectors instead of the tridiagonal recurrence used in the proof.
Rows in the low-degree check are small enough for dense linear algebra.
"""
from decimal import Decimal as D, getcontext
from itertools import combinations
from math import prod
import numpy as np

getcontext().prec = 110


def arctan(x):
    v, term, j = x, x, 1
    while term:
        term *= -x*x
        j += 2
        old, v = v, v + term/j
        if old == v:
            return v


PI = 16*arctan(D(1)/5)-4*arctan(D(1)/239)


def sin(x):
    x = (x+PI) % (2*PI) - PI
    value, term, k = x, x, 0
    while term:
        k += 2
        term *= -x*x/(k*(k+1))
        old, value = value, value + term
        if old == value:
            return value
    return value


def abs_det(mat):
    A = [row[:] for row in mat]
    n = len(A)
    value = D(1)
    for j in range(n):
        p = max(range(j,n), key=lambda i: abs(A[i][j]))
        A[p], A[j] = A[j], A[p]
        value *= A[j][j]
        for i in range(j+1,n):
            r = A[i][j]/A[j][j]
            for k in range(j+1,n):
                A[i][k] -= r*A[j][k]
    return abs(value)


def half_minor(m):
    n = 2*m
    z = PI/(n+1)
    scale = (D(2)/(n+1)).sqrt()
    basis = [scale*sin(z*j) for j in range(2*(n+1))]
    t = [2*sin(PI/2-z*j) for j in range(1,m+1)]
    energies = [(1+x**2).sqrt() for x in t]
    mix = [x+y for x,y in zip(t,energies)]
    V = [[basis[(j*i) % (2*n+2)]*(1+((-1)**(i+1))*mix[j-1]) /
          (1+mix[j-1]**2).sqrt() for j in range(1,m+1)] for i in range(1,n+1)]
    for i in range(n):
        for j in range(m):
            residual = ((-1)**(i+1)+energies[j])*V[i][j]
            residual += V[i-1][j] if i else 0
            residual += V[i+1][j] if i < n-1 else 0
            assert abs(residual)<D('1e-94')
    determinant = abs_det(V[:m])*abs_det(V[m:])
    product = prod(x+y for x in energies for y in energies)
    error = abs(determinant*product-1)
    assert error < D('1e-55') and determinant >= D(6)**(-m*m)
    print(f"m={m:2d}   log minor product={float(determinant.ln()):12.6f}"
          f"   relative discrepancy={float(error):.3g}")


def majorana(word, j, n):
    # Degrees of freedom are counted from the high bit.
    mode, phase = divmod(j,2)
    shift = n-1-mode
    par = (-1)**((word >> (shift+1)).bit_count())
    if phase:
        par *= (1j if not (word >> shift)&1 else -1j)
    return word ^ (1 << shift), par


def balanced(m):
    amplitudes = {}
    for s in range(2**m):
        # The low and high indices below use a high-bit-first convention.
        exponent = sum((1-((s >> i)&1))*((s >> j)&1)
                       for j,i in combinations(range(m),2))
        amplitudes[(s<<m) | ((1<<m)-1-s)] = (-1)**exponent
    return amplitudes


def check_orbit(m):
    a = balanced(m)
    n = 2*m
    count = 0
    for size in range(min(4*m,5)+1):
        for inds in combinations(range(2*n),size):
            val = 0
            for word, coeff in a.items():
                w, p = word, coeff
                for j in inds:
                    w, factor = majorana(w,j,n)
                    p *= factor
                val += a.get(w,0) * p
            assert abs(val) in (0,1<<m)
            count += 1
    print(f"m={m}   exact Pauli expectations checked={count}")


def slater_vector(columns):
    n, r = columns.shape
    a = np.zeros(1<<n,complex)
    for occupied in combinations(range(n),r):
        a[sum(1<<(n-i-1) for i in occupied)] = np.linalg.det(columns[list(occupied),:])
    return a


def check_excitations(m):
    n = 2*m
    H = np.diag([(-1.)**(j+1) for j in range(n)])+np.eye(n,k=1)+np.eye(n,k=-1)
    eig,U = np.linalg.eigh(H)
    # Use SVD for the left modes and normalize right columns independently,
    # avoiding subtraction of a tiny eigenvalue near one.
    L, left, v = np.linalg.svd(U[:m,:m],full_matrices=True)
    R = U[m:,:m]@v.T
    right = np.linalg.norm(R,axis=0)
    R /= right
    V = np.vstack([L.T@U[:m], R.T@U[m:]])
    filt = np.array([prod(right[j]/left[j] for j in range(m)
                         if word & (1 << (n-j-1))) for word in range(2**n)])
    assert np.linalg.norm(V@V.T-np.eye(n)) < 1e-9
    omega = balanced(m)
    vectors = []
    for k in range(3):
        for seq in combinations(range(2*n),k):
            b = np.zeros(2**n,complex)
            for word, amplitude in omega.items():
                for j in seq:
                    word, p = majorana(word,j,n)
                    amplitude *= p
                b[word] = amplitude
            b /= b[np.flatnonzero(b)[0]]
            if not any(np.array_equal(b, col) for col in vectors):
                vectors.append(b)
        mat = np.stack(vectors,axis=1)*2**(-m/2)
        assert np.linalg.norm(mat.conj().T@mat-np.eye(mat.shape[1])) < 1e-10
        maxerr = 0
        for seq in combinations(range(n),k):
            inds = sorted(set(range(m)) ^ set(seq))
            psi = slater_vector(V[:,inds])*filt
            psi /= np.linalg.norm(psi)
            e = np.linalg.norm(psi-mat@(mat.conj().T@psi))
            maxerr = max(e,maxerr)
        assert maxerr < 5e-8
        print(f"m={m}   excitations={k}   rank of translated span={len(vectors)}"
              f"   max residual={maxerr:.3g}")


if __name__=="__main__":
    for m in (1,2,3,4,5,6,8,10,14,18,24,32,40,48):
        half_minor(m)
    for m in (1,2,3,5):
        check_orbit(m)
    for m in (2,3,4):
        check_excitations(m)
    print("All finite half-chain checks passed.")
