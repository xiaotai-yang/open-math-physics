"""Noncommuting finite checks for the comparison on a strip and its crossing gates."""
import numpy as np
from numpy.linalg import norm
from numpy.polynomial.legendre import leggauss
from scipy.linalg import expm, expm_frechet
from pressure_strip import rand, herm, density, power, sub, fc


def adj(a):
    return a.conj().T


def inv(a):
    return np.linalg.inv(a)


def op(a):
    return norm(a, 2)


def polar(a):
    return adj(a) @ power(a @ adj(a), -.5)


def jump():
    ratios = [0., 0.]
    worst = 0.
    for _ in range(70):
        g = expm(.2*rand(8))
        rho = density(4)
        x = rand(2)
        opx = np.kron(x, np.eye(4))
        n = sub(np.kron(np.eye(2), rho) @ g @ adj(g), [0])
        r, ir = power(n, .5), power(n, -.5)
        ratios[0] = max(ratios[0], op(ir@x@r)/op(inv(g)@opx@g))
        j = ir @ (x@n-n@x) @ ir
        bound = sum(op(inv(g)@a@g-a) for a in (opx, adj(opx)))
        ratios[1] = max(ratios[1], op(j)/bound)
        vals, u = np.linalg.eigh(n)
        d = vals**.5
        schur = d[None, :]/(d[:, None]+d[None, :])
        worst = max(worst, op(u @ (schur*(adj(u)@j@u)) @ adj(u) - (ir@x@r-x)))
    assert max(ratios) < 1+1.e-11 and worst < 2.e-10
    print("Largest positive contraction and commutator ratios", *(f"{r:.6f}" for r in ratios))
    print(f"Square-root Schur multiplier residual {worst:.3g}")


def log_derivative():
    worst = 0.
    for _ in range(30):
        a = 1j*herm(8)
        f = rand(8)/4
        s = expm(-herm(8))
        n = expm(.8*herm(8))
        r = power(n, .5)
        m = s @ r
        d = inv(r)@f@r
        y = polar(m)
        rhs = adj(y) @ (d+adj(d)) @ y
        left = m @ adj(m)
        j = fc(left, np.log)
        eig, v = np.linalg.eigh(j)
        delta = eig[:, None]-eig[None, :]
        multiplier = np.ones_like(delta)
        np.divide(delta, 2*np.sinh(delta/2), out=multiplier, where=abs(delta)>1.e-10)
        pred = j@a-a@j+v@(multiplier*(adj(v)@rhs@v))@adj(v)
        dh = (-a@m+m@d)@adj(m)
        checked = expm_frechet(j, pred, compute_expm=False)
        worst = max(worst, op(checked-dh-adj(dh)))
    assert worst <= 2.e-10
    print(f"Left logarithm differential residual {worst:.3g}")


def algebra():
    worst, shift = 0., 0.
    grid, weights = leggauss(250)
    grid *= 7
    weights *= 7
    normal = weights @ np.exp(-np.cosh(grid))
    for _ in range(14):
        # Exterior qubit first, inner qubit second. No commutation is imposed.
        g = expm(.35*rand(4))
        inner = rand(2)
        inner = inner / norm(inner)
        outside = expm(-herm(2)/2)
        root = np.kron(outside, expm(-herm(2)/2))
        q = sub(np.kron(np.eye(2), adj(inner)@inner) @ g @ adj(g), [0])
        qr = power(q, .5)
        rq = np.kron(qr, np.eye(2))
        y = polar(root @ g)
        w = np.kron(qr @ outside @ power(outside @ q @ outside, -.5), np.eye(2))
        t = adj(y) @ adj(g) @ inv(rq) @ w
        d = y @ adj(w)
        other = g@d@inv(rq)
        gram = sub(np.kron(np.eye(2), adj(inner)@inner) @ adj(t)@t, [0])
        worst = max(worst, op(inv(root)@t@root-other), op(adj(d)@d-np.eye(4)),
                    op(gram-np.eye(2)))
        large = np.kron(expm(-herm(2)/2), expm(-herm(2)/2))
        lo = fc(root, np.log)
        ll = fc(large, np.log)
        pt = np.zeros_like(g)
        ct = pt.copy()
        for value, weight in zip(grid, weights):
            u = expm(-1j*value*ll)@expm(1j*value*lo)
            pt += weight/normal*np.exp(-np.cosh(value))*u@t@adj(u)
            ct += weight/normal*np.exp(-np.cosh(value+1j))*u@other@adj(u)
        shift = max(shift, abs(1-weights@np.exp(-np.cosh(grid+1j))/normal),
                    op(inv(large)@pt@large-ct))
        # Include separate left unitary, right error and outer factors algebraically.
        vo = expm(1j*herm(4))
        e = expm(.003*rand(4))
        go = expm(.1*rand(4))
        l = vo @ large @ e @ go
        copy = inv(g) @ inv(go) @ inv(e) @ inv(large) @ pt @ large @ e @ go @ rq
        physical = vo @ pt @ adj(vo)
        worst = max(worst, op(physical @ l @ rq - l @ g @ copy))
        sigma = rq@inv(copy)@adj(inv(copy))@rq
        lhs, rhs = physical@l, l@g
        worst = max(worst, op(lhs@sigma@adj(lhs)-rhs@adj(rhs)))
    assert worst < 4.e-9 and shift < 2.e-10
    print(f"Column, polar and copy return residual {worst:.3g}")
    print(f"Shifted transport integral residual {shift:.3g}")


def petz():
    worst = 0.
    for _ in range(50):
        l = expm(.2*rand(8))
        k = [np.kron(np.eye(4), x[None, :]) for x in np.eye(2)]
        row = np.hstack([a @ l for a in k])
        root = power(l@adj(l), .5)
        invroot = power(row@adj(row), -.5)
        isom = np.vstack([root @ adj(a) @ invroot for a in k])
        test = np.kron(np.eye(2), polar(l)) @ isom
        worst = max(worst, op(test-polar(row)), op(adj(isom)@isom-np.eye(4)))
    assert worst < 1.e-10
    print(f"Rectangular polar / Petz isometry residual {worst:.3g}")


def linked_graph():
    def ray(n):
        v = rand(n, 1)
        return v/norm(v)
    margin = 1.
    worst = 0.
    # Three links on disjoint ports. The two copies have different left inputs.
    for _ in range(40):
        eta = .032
        gates = []
        for i in range(3):
            x = herm(4)
            gates.append(power(np.eye(4)-eta*(np.eye(4)+x)/2, .5))
        product = np.kron(np.kron(*gates[:2]), gates[2])
        fixed = np.kron(ray(4), ray(4))
        def gram():
            t = product @ np.kron(np.kron(ray(2), fixed), np.eye(2))
            return adj(t) @ t
        a, b = gram(), gram()
        a, b = a/np.trace(a), b/np.trace(b)
        r = power(b, -.5)
        vals = np.linalg.eigvalsh(r @ a @ r)
        p = (8*eta)**3
        margin = min(margin, vals[0]-(1-p), 1/(1-p)-vals[-1])
        # The congruence maps the chosen reference exactly to the new positive input.
        rb, ib = power(b, .5), power(b, -.5)
        f = ib @ power(rb@a@rb, .5) @ ib
        worst = max(worst, op(f@b@f-a))
    assert margin >= -1.e-12 and worst < 1.e-10
    print(f"Two-copy inequality slack on a path {margin:.6f}")
    print(f"Positive congruence residual {worst:.3g}")


if __name__ == "__main__":
    jump()
    log_derivative()
    algebra()
    petz()
    linked_graph()
