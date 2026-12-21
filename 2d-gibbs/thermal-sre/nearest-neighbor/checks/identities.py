"""Deterministic checks of finite identities in the nearest-neighbor draft.

Run with Python 3 and NumPy. The examples test matrix algebra and finite
permutations only. They do not verify the two thermal inputs or any uniform
complexity estimates.
"""
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np

rng = np.random.default_rng(20261221)


def adj(a):
    return a.conj().T


def check(a, b, tol=2e-11):
    err = np.linalg.norm(a - b)
    if not err < tol:
        raise ArithmeticError(f"Numerical discrepancy {err} at tolerance {tol}")


def matrix(n):
    a = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
    return a / np.linalg.norm(a, 2)


def vector(n):
    a = rng.normal(size=n) + 1j*rng.normal(size=n)
    return a / np.linalg.norm(a)


def mul(seq, n):
    a = np.eye(n, dtype=complex)
    for b in seq:
        a = a @ b
    return a


def polar(a):
    u, s, vh = np.linalg.svd(a, full_matrices=False)
    return u @ vh, (adj(vh) * s) @ vh


def kernel(a):
    u, _ = np.linalg.qr(a)
    return u @ adj(u)


def orthocomp(u):
    return np.linalg.qr(u, mode="complete")[0][:, u.shape[1]:]


def relative_product():
    n, m = 7, 6
    for _ in range(6):
        eye = np.eye(n, dtype=complex)
        low = [eye + .09*matrix(n) for j in range(m)]
        full = [a + .004*matrix(n) for a in low]
        ll = mul(low, n)
        for mask in product((0, 1), repeat=m):
            chosen = [full[j] if bit else low[j] for j, bit in enumerate(mask)]
            rr = mul(chosen, n)
            brackets = []
            for i in range(m):
                suffix = mul(low[i+1:], n)
                correction = np.linalg.solve(low[i], (chosen[i]-low[i]) @ suffix)
                brackets.append(eye + np.linalg.solve(suffix, correction))
            t = mul(brackets, n)
            check(t, np.linalg.solve(ll, rr))
            check(np.linalg.inv(t) @ np.linalg.inv(ll), np.linalg.inv(rr))
    print("Relative product and inverse order verified for 384 sublists.")


def projector():
    n = 8
    I = np.eye(n)
    for rank in (1, 2, 4):
        P0 = I[:, :rank]
        for _ in range(16):
            g = I + .021*matrix(n)
            h = I + .008*matrix(n)
            rows = []
            for j in range(rank, n):
                r = g @ np.diag(I[j]) @ np.linalg.inv(g)
                r = (I + .009*matrix(n)) @ r
                rows.append(r)
            A = mul([I-adj(a)@a/1.04**2 for a in rows], n)
            S = I - adj(h) @ (I-adj(A)@A) @ h / 1.02**2
            P = kernel(np.linalg.solve(h, g@P0))
            D = S-S@S
            vals, v = np.linalg.eigh((D+adj(D))/2)
            root = (1-np.sqrt(1-4*vals))/2
            check(S-(v*root)@adj(v), P)
            f = root / (1-root)**2
            check(S-(I-S)@(v*f)@adj(v)@(I-S), P)
            # Truncation is permitted only between the two failure factors.
            for _ in range(3):
                a = S - (I-S) @ matrix(n) @ (I-S)
                check(a@P, P)
                check(P@a, P)
    print("Projector formula verified for 48 systems and 144 failure-space changes.")


def phases():
    n = 12
    I = np.eye(n)
    for proposed in (.5, .500001, .61, .93, .999999, 1.):
        for rank in (1, 2, 7, 11):
            P = np.diag(np.arange(n) < rank).astype(complex)
            x = vector(n)
            y = P@x
            w = x-y
            v = proposed*y/np.linalg.norm(y) + np.sqrt(1-proposed**2)*w/np.linalg.norm(w)
            c = np.linalg.norm(P@v)
            if c < .5-1.e-14 or c>1+1.e-14:
                raise ArithmeticError("Overlap outside the phase interval.")
            # A mathematical overlap of exactly 1/2 can round below the endpoint.
            cos_angle = np.clip(1-1/(2*c*c), -1., 1.)
            z = np.exp(1j*np.arccos(cos_angle))
            a = 1-1/(1+(z-1)*c*c)
            check(np.array([abs(a)]), np.ones(1))
            out = (I+(a-1)*np.outer(v,v.conj())) @ (I+(z-1)*P) @ v
            check(out, (z-1)*P@v)
    print("Phase rotations verified for 24 overlap and rank choices, including 1/2.")


def simultaneous_columns():
    n, k = 32, 10
    for _ in range(24):
        a = np.linalg.qr(matrix(n)[:,:k])[0]@(np.eye(k)+.02*matrix(k))
        ua, p = polar(a)
        ub = np.linalg.qr(matrix(n)[:,:k])[0]
        b = ub@(p+.002*matrix(k))
        ub, q = polar(b)
        u = np.column_stack([ub, orthocomp(ub)])@adj(np.column_stack([ua, orthocomp(ua)]))
        corr = np.eye(n)+ub@(q@np.linalg.inv(p)-np.eye(k))@adj(ub)
        check(corr@u@a, b)
        ref = matrix(k)[:,:3]
        check(corr@u@(a@ref), b@ref)
        if np.linalg.norm(corr-np.eye(n),2) > np.linalg.norm(adj(a)@a-adj(b)@b,2):
            raise ArithmeticError("Unexpected amplification on this test.")
    print("Joint column corrections verified on 24 inputs with a reference.")


def transport():
    for _ in range(24):
        n=8
        s=matrix(2); tau=s@adj(s); tau=tau/np.trace(tau)
        E=lambda v: np.trace((np.kron(tau,np.eye(n))@v).reshape(2,n,2,n),axis1=0,axis2=2)
        g=np.eye(2*n)+.023*matrix(2*n)
        base=np.eye(n)+.04*matrix(n)
        F=adj(g)@g
        D=F@np.kron(np.eye(2),np.linalg.inv(adj(base)@base))
        z=matrix(2*n)
        M=E(D)
        result=E(z@D)@np.linalg.inv(M)
        check(E(z@F),E(np.kron(np.eye(2),result)@F))
        x0=E(z)
        check(result,x0+E((z-np.kron(np.eye(2),x0))@(D-np.eye(2*n)))@np.linalg.inv(M))
    print("One-site transport and the order of the inverse verified on 24 systems.")


def guard():
    # Verify the reversible joint selection and its exact acceptance probabilities.
    for q, m in ((2, 3), (3, 2)):
        words=list(product(range(q),repeat=m))
        zero=words[0]
        counts={xy:0 for xy in product(words,repeat=2)}
        def add(x,r):
            return tuple((a+b)%q for a,b in zip(x,r))
        for r,s in product(words,repeat=2):
            seen=set()
            for x,y in product(words,repeat=2):
                t=add(y,r) if x!=zero else y
                v=add(x,s) if t!=zero else x
                seen.add((v,t))
                counts[x,y] += int(v[-1]==0)
            if len(seen)!=q**(2*m):
                raise ArithmeticError("Noninvertible guard update.")
        if counts[zero,zero]!=q**(2*m):
            raise ArithmeticError("Blank input not preserved.")
        for pair,k in counts.items():
            if pair!=(zero,zero) and Fraction(k,q**(2*m))>Fraction(1,q**m)+Fraction(1,q):
                raise ArithmeticError("Guard estimate failed.")
    print("Exhaustive guard-permutation and one-letter guard checks for q=2 and q=3.")


def redraw():
    # Exact rational resampling law, with the mask kept as part of the label.
    p=[Fraction(1,7),Fraction(2,7),Fraction(4,7)]
    theta=Fraction(1,11)
    n=3
    labels=list(product(range(3),repeat=n))
    for k in range(n+1):
        z0=sum(comb(n,j)*theta**j*(1-theta)**(n-j) for j in range(k+1))
        out={z:Fraction(0) for z in labels}
        for a in labels:
            pa=p[a[0]]*p[a[1]]*p[a[2]]
            for bits in product((0,1),repeat=n):
                j=sum(bits)
                if j>k:
                    continue
                for v in product(range(3),repeat=j):
                    ziter=iter(v)
                    z=tuple(next(ziter) if flag else t for flag,t in zip(bits,a))
                    w=pa*theta**j*(1-theta)**(n-j)/z0
                    for x in v:
                        w*=p[x]
                    out[z]+=w
        for z,v in out.items():
            if v!=p[z[0]]*p[z[1]]*p[z[2]]:
                raise ArithmeticError("Incorrect product probability.")
    print("Exact product probabilities preserved for all four redraw cutoffs.")


if __name__=="__main__":
    for f in (relative_product,projector,phases,simultaneous_columns,transport,guard,redraw):
        f()
