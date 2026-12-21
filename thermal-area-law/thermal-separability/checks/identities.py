"""Deterministic, finite-dimensional checks of the revised analytic identities.

Run with Python and NumPy. The checks catch ordering and normalization mistakes.
No finite collection of these examples establishes the uniform inequalities.
"""

from math import prod

import numpy as np
from numpy.linalg import eigh, norm
from numpy.testing import assert_allclose

rng = np.random.default_rng(139973)


def random_matrix(n):
    return (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))) / np.sqrt(n)


def density(n):
    x = random_matrix(n)
    y = x @ x.conj().T + np.eye(n) / 10
    return y / np.trace(y)


def power(x, z):
    s, u = eigh(x)
    assert np.min(s) > 0
    return (u * s**z) @ u.conj().T


def entropy(x):
    s = np.linalg.eigvalsh(x)
    return -np.dot(s, np.log(s))


def partial(x, dims, keep):
    rest = [i for i in range(len(dims)) if i not in keep]
    perm = [*keep, *rest]
    n = prod(dims[i] for i in keep)
    m = prod(dims[i] for i in rest)
    y = x.reshape(*dims, *dims).transpose(perm + [i + len(dims) for i in perm])
    return np.trace(y.reshape(n, m, n, m), axis1=1, axis2=3)


def check_transfer(dims, n):
    # Physical order U,V,E,F. The last pair is the memory.
    u, v, e, f = dims
    k, m = u * v, e * f
    xi = density(k * m)
    mu, omega = partial(xi, dims, [2, 3]), partial(xi, dims, [0, 1])
    left, right = partial(xi, dims, [0, 2]), partial(xi, dims, [1, 3])
    a, b = partial(mu, [e, f], [0]), partial(mu, [e, f], [1])
    delta = (
        entropy(left)
        + entropy(right)
        - entropy(xi)
        - entropy(a)
        - entropy(b)
        + entropy(mu)
    )
    vals, basis = eigh(herm_test((u, v)))
    g = (basis * np.exp(0.8 * vals)) @ basis.conj().T
    s, w = eigh(g)
    target = np.trace(omega @ (w * np.log(s)) @ w.conj().T).real - delta

    def factors(z):
        x = power(left, z) @ np.kron(np.eye(u), power(a, -z))
        y = power(right, z) @ np.kron(np.eye(v), power(b, -z))
        # Reorder both indices UE,VF -> UV,EF.
        ell = np.kron(x, y).reshape(u, e, v, f, u, e, v, f)
        return ell.transpose(0, 2, 1, 3, 4, 6, 5, 7).reshape(k * m, k * m)

    def transfer(z, B):
        tmp = power(xi, 1 - z) @ np.kron(power(g, z), B) @ factors(z)
        return power(mu, z - 1) @ partial(tmp, [k, m], [1])

    def value(z):
        B = np.eye(m)
        for _ in range(n):
            B = transfer(z, B)
        return np.trace(mu @ B)

    def check_edges(t):
        B = random_matrix(m)
        norm_mu = lambda X: norm(power(mu, 0.5) @ X)
        assert norm_mu(transfer(1j * t, B)) <= norm_mu(B) + 1e-10
        z = 0.5 + 1j * t
        J = power(xi, z) @ np.kron(np.eye(k), power(mu, -z))
        L = factors(z)
        tr = lambda X: partial(X, [k, m], [1])
        for op in (J, L):
            assert_allclose(tr(op.conj().T @ op), np.eye(m), atol=3e-11)
        assert_allclose(
            transfer(z, B), tr(J.conj().T @ np.kron(power(g, z), B) @ L), atol=3e-11
        )
        # Test the actual positive recursion, including the trace over both old labels.
        Y, Z = np.eye(m), np.eye(m)
        for _ in range(n):
            Y = transfer(z, Y)
            Z = tr(L.conj().T @ np.kron(g, Z) @ L)
            assert np.linalg.eigvalsh(Z - Y.conj().T @ Y).min() >= -1e-10
        assert abs(value(z)) ** 2 <= np.trace(Z).real + 1e-10

    assert_allclose(value(0), 1, atol=1e-11)
    h = 0.00003
    deriv = (value(-2 * h) - 8 * value(-h) + 8 * value(h) - value(2 * h)) / (12 * h)
    assert_allclose(deriv, n * target, rtol=5e-8, atol=2e-8)
    for t in (-1.37, -0.43, 0, 0.23, 0.9, 2.2):
        check_edges(t)
    print(f"Transfer {dims}, {n} round(s), slope error {abs(deriv - n * target):.2e}")


def dagger(x):
    return x.conj().swapaxes(-1, -2)


def herm_test(dims):
    x = random_matrix(prod(dims))
    h = (x + dagger(x)) / 2
    return h / max(norm(h, 2), norm(pt(h, dims), 2))


def pt(x, dims):
    return x.reshape(*dims, *dims).transpose(0, 3, 2, 1).reshape(x.shape)


def check_prediction(dims):
    """Both edge replacements, including the transpose in the Choi matrix."""
    u, b, v = dims
    xi = density(prod(dims))
    y, k, phi = [partial(xi, dims, s) for s in ([0, 1], [1, 2], [1])]
    m = herm_test((u, v))
    mv = (
        np.kron(m, np.eye(b))
        .reshape(u, v, b, u, v, b)
        .transpose(0, 2, 1, 3, 5, 4)
        .reshape(xi.shape)
    )
    delta = entropy(y) + entropy(k) - entropy(phi) - entropy(xi)
    true = np.trace(xi @ mv)
    left = lambda a: np.kron(a, np.eye(v))
    right = lambda a: np.kron(np.eye(u), a)
    middle = lambda a: np.kron(a, np.eye(v))
    q, base = 0.31, -0.05

    def functions(z):
        a = right(power(k, z))
        c = right(middle(power(phi, -z))) @ left(power(y, z))
        x = power(xi, 1 - z)
        g, f = np.trace(x @ a @ c), np.trace(x @ a @ mv @ c)
        correction = 4 * (g - 1) + 2 * q * z * (f - base) + q * q * (z * z - 3 * z) / 2
        return g, f, correction, a, c

    h = 1.0e-5
    derivative = (functions(h)[2] - functions(-h)[2]) / (2 * h)
    target = -4 * delta + 2 * q * (true - base) - 1.5 * q * q
    assert_allclose(derivative, target, atol=3e-8)
    assert_allclose(functions(0)[:2], [1, true], atol=1e-11)
    for t in (-2, -0.17, 0, 0.87, 2.3):
        z = 1j * t
        g, f, c0, a, c = functions(z)
        e0 = norm((power(xi, z) - a @ c) @ power(xi, 0.5))
        assert_allclose(e0**2, 2 * (1 - g.real), atol=4e-11)
        assert abs(f.imag) <= e0 + 1e-11 and c0.real <= 1.0e-10
        z += 0.5
        g, f, c1, a, c = functions(z)
        e1 = norm(power(xi, z) - a @ c)
        assert_allclose(e1**2, 2 * (1 - g.real), atol=4e-11)
        ell = middle(power(phi, -z.conjugate())) @ k @ middle(power(phi, -z))
        assert_allclose(partial(ell, (b, v), [0]), np.eye(b), atol=2e-11)
        guessed = np.einsum(
            "aibj,itjs->atbs", y.reshape(u, b, u, b), ell.T.reshape(b, v, b, v)
        ).reshape(u * v, u * v)
        predicted = np.trace(mv @ left(y) @ right(ell))
        assert_allclose(predicted, np.trace(pt(m, (u, v)) @ guessed), atol=2e-11)
        assert_allclose(predicted, np.vdot(a @ c, a @ mv @ c), atol=2e-11)
        assert abs(f - predicted) <= e1 + 1e-11
        assert c1.real <= q * (predicted.real - base) - q * q / 2 + 1e-11
    print(f"Prediction {dims}, derivative error {abs(derivative - target):.2e}")


def reset(state, n, first=True):
    """Kraus array in (new mirror, old physical) order."""
    d = len(state) // n
    rest = partial(state, (n, d) if first else (d, n), [1 if first else 0])
    inverse = power(rest, -0.5)
    units = np.eye(n * n).reshape(n * n, n, n)
    lifted = np.kron(units, inverse) if first else np.kron(inverse, units)
    column = power(state, 0.5) @ lifted
    assert_allclose((dagger(column) @ column).sum(axis=0), np.eye(n * d), atol=1e-11)
    assert_allclose((column @ state @ dagger(column)).sum(axis=0), state, atol=1e-11)
    return column


def evolve(state, z, column):
    return power(state, z) @ column @ power(state, -z)


def left_right(left, right, root):
    return left[:, None, :, :] @ right[None, :, :, :] @ root


def packet(left, right):
    x, y = (a.reshape(-1, prod(a.shape[-2:])) for a in [left, right])
    return x @ dagger(y)


def check_crossed(dims):
    """Section 7, both boundary orders and the exact retained labels."""
    a, m, c = dims
    xi = density(prod(dims))
    root = power(xi, 0.5)
    left = reset(xi, a)
    right = reset(xi, c, first=False)
    local_left = np.kron(reset(density(a * m), a), np.eye(c))
    local_right = np.kron(np.eye(a * m), reset(density(c), c))
    double = lambda x, y: (x[:, None] @ y[None, :]).reshape(a**4, len(xi), len(xi))
    # Only the first left reset is global. The two readers are local.
    first = double(local_left, left)
    target_array = local_right[None, :] @ first[:, None] @ root
    projection = partial(
        packet(target_array, target_array), (a, a, a, a, c, c), [1, 2, 5]
    )
    target = partial(np.outer(root, root.conj()), (*dims, *dims), [0, 3, 2])
    assert_allclose(projection, target, atol=1e-11)
    ll = double(local_left, local_left)

    def cross(z):
        x = left_right(ll, evolve(xi, z, right), root)
        y = evolve(xi, -z.conjugate(), right)[None, :] @ ll[:, None] @ root
        return packet(x, y)

    for t in [-0.8, 0, 0.37]:
        rt = evolve(xi, 1j * t, right)
        reverse = root @ dagger(rt) @ power(xi, -0.5)
        assert_allclose(
            reverse.reshape(c, c, len(xi), len(xi)).swapaxes(0, 1).reshape(rt.shape),
            rt,
            atol=2e-11,
        )
        rhs = packet(
            reverse[None, :] @ ll[:, None] @ root, left_right(ll, reverse, root)
        )
        edge = pt(cross(0.5 + 1j * t), (len(ll), len(right)))
        assert_allclose(edge, rhs, atol=2e-11)
        assert norm(cross(1j * t), "nuc") <= 1 + 1e-10
        assert norm(edge, "nuc") <= 1 + 1e-10
    print(f"Crossed reset {dims}, retained-state error {norm(projection - target):.2e}")


def check_shift():
    """Section 6, the imaginary half-unit shift in the Gaussian integral."""
    a, b, g = 2, 2, 2
    xi = density(a * b * g)
    y = partial(xi, (a, b, g), [0, 1])
    small, big = reset(y, a), reset(xi, a)
    unitary = np.linalg.qr(random_matrix(a * b * g))[0]
    t = 0.41
    root = power(xi, 0.5)

    def w(z):
        return np.kron(evolve(y, z, small), np.eye(g))

    def integrand(v, positive):
        z = v + 0.5j if positive else v
        x = evolve(xi, 1j * z, big)
        c = unitary @ w(1j * (z + t)) @ dagger(unitary)
        pair = np.vdot(root @ x, root @ c) if positive else np.vdot(x @ root, c @ root)
        return np.exp(-z * z) * pair

    nodes, weights = np.polynomial.legendre.leggauss(160)
    integrals = [
        sum(9 * d * integrand(9 * v, s) for v, d in zip(nodes, weights))
        for s in [False, True]
    ]
    assert_allclose(*integrals, atol=3e-10, rtol=1.0e-11)
    for v in (-0.4, 0.2):
        for z in [0, 0.25 - 0.24j, 0.5 + 0.3j]:
            op = w(1j * (v + t) - z)
            lhs = power(xi, z) @ evolve(xi, -1j * t, op) @ power(xi, 0.5 - z)
            rhs = evolve(xi, z - 1j * t, w(1j * v + 1j * t - z)) @ root
            assert_allclose(lhs, rhs, atol=1e-10)
    print(f"Gaussian shift, discrepancy {abs(integrals[0] - integrals[1]):.2e}")


def check_small(dims):
    """Section 8, both sides of the subnormalized reference test."""
    p, c, g = dims
    a, e = 3, 2
    xi = density(prod(dims))
    root = power(xi, 0.5)
    dim = c * g

    def pack(x):
        return x.reshape(p, dim, p, dim).transpose(0, 2, 1, 3).reshape(p * p, dim * dim)

    v = pack(root)
    d = random_matrix(max(a * e, p * p))[: a * e, : p * p]
    d = d / (1.4 * norm(d, 2))

    def state(amp):
        x = amp.reshape(a, e, dim * dim).transpose(0, 2, 1).reshape(a * dim * dim, e)
        return x @ dagger(x)

    z = state(d @ v)
    assert (
        np.linalg.eigvalsh((dagger(v) @ v).T - partial(z, (a, dim * dim), [1])).min()
        >= -1e-11
    )
    m = random_matrix(a * c)
    m = (m + dagger(m)) / 2
    m /= norm(m, 2)
    cells = m.reshape(a, c, a, c).transpose(2, 0, 1, 3)
    ds = d.reshape(a, e, p * p)
    u = np.linalg.qr(random_matrix(dim))[0]
    rotated = u @ np.kron(cells, np.eye(g)) @ dagger(u)
    physical = np.kron(np.eye(p), rotated)

    def score(amps):
        return sum(
            np.vdot(ds[i] @ v, ds[j] @ pack(amps[i, j]))
            for i in range(a)
            for j in range(a)
        )

    def combine(block):
        return block.transpose(0, 2, 1, 3).reshape(a * dim * dim, a * dim * dim)

    tested = score(np.kron(np.eye(p), np.kron(cells, np.eye(g))) @ root)
    assert_allclose(
        tested, np.trace(z @ np.kron(pt(m, (a, c)).T, np.eye(g * dim))), atol=2e-11
    )
    near = score(physical @ root)
    far = score(root @ physical)
    assert_allclose(
        near, np.trace(z @ combine(np.kron(rotated, np.eye(dim)))), atol=2e-11
    )
    assert_allclose(
        far,
        np.trace(z @ combine(np.kron(np.eye(dim), rotated.swapaxes(-1, -2)))),
        atol=2e-11,
    )
    assert abs(near.imag) < 2e-11 and abs(far) <= np.trace(z).real + 1e-11
    print(
        f"Small reference {dims}, trace {np.trace(z).real:.5f}, mirror score {far.real:.5f}"
    )


def check_strip_identity():
    t = (np.arange(-768, 768) + 0.5) / 64
    c = np.array([1 + 0.3j, -0.7j, 0.91, 0.25 - 0.83j])
    exponents = np.array([-2.5, 2.2, 0, 1.3])

    def f(z):
        return np.exp(np.outer(z, exponents)) @ c

    estimate = (
        np.sum(
            f(0.5 + 1j * t).real / np.cosh(np.pi * t)
            - (f(1j * t).imag - c.sum().imag) / np.sinh(np.pi * t)
        )
        / 64
    )
    assert_allclose(estimate, c.sum().real, rtol=0, atol=1.0e-11)
    print(f"Sine identity, error {abs(estimate - c.sum().real):.2e}")


def check_nested():
    """Section 3, the normalized product in both tensor coordinates."""
    dims = (2, 3, 2, 2)
    xi = density(prod(dims))
    sigma, phi = [], []
    for k in [1, 2, 3, 4]:
        sigma.append(partial(xi, dims, list(range(k))))
        phi.append(partial(xi, dims, list(range(1, k))))
    weights = (0.24, 0.43, 0.33)
    target = sum(
        w * (entropy(sigma[i]) + entropy(phi[-1]) - entropy(phi[i]) - entropy(xi))
        for i, w in enumerate(weights)
    )

    def full(a, k):
        return np.kron(a, np.eye(prod(dims[k:])))

    def buf(a, k):
        return np.kron(np.eye(dims[0]), full(a, k))

    def score(z):
        op = np.eye(len(xi), dtype=complex)
        undo = op
        for i, w in enumerate(weights):
            op = op @ full(power(sigma[i], w * z), i + 1)
            undo = buf(power(phi[i], -w * z), i + 1) @ undo
        x = buf(power(phi[-1], z), 4) @ undo @ op @ power(xi, -z)
        assert norm(x @ power(xi, 0.5)) <= 1 + 2e-10 or z.real < 0
        return np.trace(xi @ x)

    for t in [-1.1, -0.1, 0.1, 2.5]:
        for z in (1j * t, 0.25 + 1j * t, 0.5 + 1j * t):
            assert abs(score(z)) <= 1 + 2e-10
    h = 1.0e-5
    derivative = (score(h) - score(-h)) / (2 * h)
    assert_allclose(derivative, -target, atol=5e-8)
    print(f"Nested rotations, derivative error {abs(derivative + target):.2e}")


def check_pressure():
    """Section 5, including a degenerate eigenvalue and a noncommuting variation."""
    n, u = 6, 0.35
    v = np.linalg.qr(random_matrix(n))[0]
    c = (v * np.array([0.1, 0.2, 0.45, 0.45, 0.7, 1])) @ dagger(v)
    h = random_matrix(n)
    h = (h + dagger(h)) / 2
    pi = power(c, 1 / u)
    pi /= np.trace(pi)

    def cost(s):
        return (u + s) * np.log(np.trace(power(c + s * h, 1 / (u + s)))).real

    a = 1.0e-5
    diff = (cost(a) - cost(-a)) / (2 * a)
    expected = np.trace(pi @ power(c, -1) @ h).real + entropy(pi)
    assert_allclose(diff, expected, rtol=0, atol=2e-8)
    print(f"Log Schatten norm, derivative error {abs(diff - expected):.2e}")


def check_deletion():
    """Section 9, the finite local alphabet and two noncommuting generators."""
    for n in [1, 2, 4]:
        basis = np.eye(n)
        total = np.zeros((n, n), dtype=complex)
        for i in range(n):
            for j in range(n):
                entry = np.zeros_like(total)
                for z in [1, -1, 1j, -1j]:
                    w = (basis[i] + z * basis[j]) / 2
                    ray = np.outer(w, w.conj())
                    total += ray
                    entry += z * ray
                assert_allclose(entry, np.outer(basis[i], basis[j]), atol=2e-12)
        assert_allclose(total, 2 * n * np.eye(n), atol=2e-12)

    def expm(x):
        s, v = eigh(x)
        return (v * np.exp(s)) @ dagger(v)

    old = np.kron(np.eye(2), density(3))
    new = old + density(6) / 3
    acc = term = np.eye(6)
    for j in range(1, 30):
        term = (new @ term - term @ old) / j
        acc = acc + term
    error = norm(acc @ expm(old) - expm(new))
    assert error < 3e-11
    print(f"Single-site deletion, exponential error {error:.2e}")


if __name__ == "__main__":
    check_nested()
    check_pressure()
    check_deletion()
    for dims in [(2, 2, 2, 2), (2, 3, 3, 2), (3, 2, 1, 2)]:
        for steps in (1, 4, 11):
            check_transfer(dims, steps)
    for dims in [(2, 2, 2), (3, 2, 2), (2, 3, 2)]:
        check_prediction(dims)
        check_small(dims)
    for dims in [(2, 2, 2), (2, 3, 3), (3, 1, 2)]:
        check_crossed(dims)
    check_shift()
    check_strip_identity()
