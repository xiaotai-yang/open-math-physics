"""Small, independent finite-matrix checks of the Gibbs-width manuscript.

Run with Python 3 and NumPy. All partial traces and transposes below are
ordinary tensor-factor operations. Numerical tests can falsify an algebraic
identity but do not certify the estimates or their asymptotic use.
"""
from itertools import product
from math import pi, sqrt
import numpy as np

SEED = 20261218
rng = np.random.default_rng(SEED)
observed = {}


def record(label, value, tolerance=5e-10):
    value = float(value)
    assert np.isfinite(value) and -tolerance <= value <= tolerance, (label, value, tolerance)
    observed[label] = max(abs(value), observed.get(label, 0.0))


def eye(n):
    return np.eye(n, dtype=complex)


def tensor(*matrices):
    r = matrices[0]
    for a in matrices[1:]:
        r = np.kron(r, a)
    return r


def random_matrix(n, m=None):
    shape = n, n if m is None else m
    return (rng.normal(size=shape) + 1j*rng.normal(size=shape))/sqrt(2*n)


def hermitian(n):
    a = random_matrix(n)
    a = a + a.conj().T
    return a/np.linalg.norm(a, 2)


def unitary(n):
    return np.linalg.qr(random_matrix(n))[0]


def invertible(n, scale=0.4):
    return (unitary(n) * (1 + scale*np.linspace(-1, 1, n))) @ unitary(n)


def spectral(h, f):
    e, u = np.linalg.eigh((h+h.conj().T)/2)
    return (u*f(e)) @ u.conj().T


def he(h, z=1.):
    return spectral(h, lambda x: np.exp(z*x))


def hp(h, z):
    return spectral(h, lambda x: x**z)


def gram(a):
    return a @ a.conj().T


def norm(a):
    return np.linalg.norm(a, 2)


def trace_norm(a):
    return np.linalg.svd(a, compute_uv=False).sum()


def density(a):
    d = gram(a)
    return d/d.trace().real


def entropy(d):
    e = np.linalg.eigvalsh(d)
    e = e[e > 0]
    return -np.dot(e, np.log(e))


def polar(a):
    u, _, vh = np.linalg.svd(a, full_matrices=False)
    return vh.conj().T @ u.conj().T


def partial_trace(a, dims, keep):
    """Trace away all omitted positions, in any order, keep in the order requested."""
    omit = tuple(i for i in range(len(dims)) if i not in keep)
    order = tuple(keep)+omit
    new_dims = int(np.prod([dims[i] for i in keep])), int(np.prod([dims[i] for i in omit]))
    t = a.reshape(tuple(dims)*2).transpose(order+tuple(i+len(dims) for i in order))
    return np.einsum("abcb->ac", t.reshape(new_dims*2))


def reduction(vector, dims, keep):
    omit = tuple(i for i in range(len(dims)) if i not in keep)
    rows = int(np.prod([dims[i] for i in keep]))
    m = vector.reshape(tuple(dims)).transpose(tuple(keep)+omit).reshape(rows, -1)
    return gram(m)


def pt(a, n, m):
    return a.reshape(n, m, n, m).transpose(2, 1, 0, 3).reshape(n*m, n*m)


def kernel_f(x):
    mask = np.abs(x) > 1e-8
    f = np.ones_like(x)
    f[mask] = x[mask]/(2*np.sinh(x[mask]/2))
    return f


def filter_op(k, x, f):
    w, u = np.linalg.eigh(k)
    return u @ (f(w[:, None]-w[None, :])*(u.conj().T @ x @ u)) @ u.conj().T


def fd4(fn, step=0.0004):
    return (fn(-2*step)-8*fn(-step)+8*fn(step)-fn(2*step))/(12*step)


def log_gram(a):
    return spectral(gram(a), np.log)


def check_log_polar_ode():
    for n, m in [(7, 4), (9, 7), (4, 4)]:
        l = invertible(n, .65)
        k = random_matrix(m, n)
        f = random_matrix(n)
        a = 1j*hermitian(n)
        # The quadratic term in the path does not affect the derivative at zero.
        def path(t):
            return l @ (eye(n)+t*f+.5*t*t*(f@f))
        def y1(t):
            return polar(path(t))
        def y2(t):
            return polar(k @ path(t))
        def j(t):
            return y1(t).conj().T @ y2(t)
        def c(mat):
            y, h = polar(mat), log_gram(mat)
            d = y.conj().T @ f @ y
            return .5*(d.conj().T-d-filter_op(h, d+d.conj().T, lambda x: np.tanh(x/4)))
        y = y2(0.)
        dy = (eye(n)-gram(y)) @ f.conj().T @ y + y @ c(k @ l)
        record("rectangular polar derivative", norm(fd4(y2)-dy))
        u = j(0.)
        d = y1(0.).conj().T @ f @ y1(0.)
        dj = u @ c(k @ l) - c(l) @ u + (eye(n)-gram(u)) @ d.conj().T @ u
        record("relative isometry derivative", norm(fd4(j)-dj))
        h = log_gram(l)
        dh = a @ h - h @ a + filter_op(h, d+d.conj().T, kernel_f)
        actual = fd4(lambda t: log_gram((eye(n)+t*a) @ path(t)))
        record("left log derivative with anti-Hermitian part", norm(actual-dh))
        record("Petz relative isometry identity",
               norm(u-hp(gram(l), .5) @ k.conj().T @ hp(gram(k@l), -.5)))


def check_square_root_flow():
    nodes, weights = np.polynomial.legendre.leggauss(256)
    nodes, weights = 6*nodes, 6*weights
    kernel = np.exp(-np.cosh(nodes))
    normalization = np.dot(kernel, weights)
    for n in [3, 5, 8]:
        h = 3*hermitian(n)
        v = hermitian(n)
        def gen(j):
            shifted = np.exp(-np.cosh(nodes+0.5j*j)) / normalization
            def f(x):
                k = np.empty(x.shape, dtype=complex)
                for index, value in np.ndenumerate(x):
                    factor = (-np.expm1(1j*nodes*value)/value if abs(value)>1e-8
                              else -1j*nodes)
                    k[index] = np.dot(shifted*weights, factor)
                return k
            return filter_op(h, v, f)
        a, b = gen(0), gen(1)
        s = he(h, -.5)
        record("flow anti-Hermiticity", norm(a+a.conj().T))
        record("thermal square-root flow", norm(fd4(lambda t: he(h+t*v, -.5)) + a@s-s@b))


def check_weight_matching():
    for n, m in [(3, 4), (4, 3)]:
        x = he(hermitian(n), 1.1)
        s = he(hermitian(n), -1.3)
        b = invertible(m) @ invertible(m)
        p = tensor(hp(x, .5)@s, b)
        q = tensor(s@hp(x, .5), b)
        w = tensor(polar(hp(x, .5)@s), eye(m))
        kp = log_gram(p)
        kq = log_gram(q)
        record("fixed-unitary matching at the disconnected end",
               norm(kq-w@kp@w.conj().T))
        g = invertible(n*m, .7)
        r = random_matrix(n)
        v = unitary(m)[:, 0:1]
        embedding = tensor(v, eye(n))
        xg = embedding.conj().T @ gram(g) @ embedding
        lhs = norm(hp(xg, -.5) @ r @ hp(xg, .5))
        rhs = norm(np.linalg.solve(g, tensor(eye(m), r)@g))
        record("positive compression bound, excess", max(0, lhs-rhs))


def check_belt_map():
    """Six physical spins and their copies, with ends Z and X and a four-site belt.

    Work both by direct discard/append on densities and by multiplying a single
    matrix on the discarded copies. The order of physical sites is Z,d0,d,c,c0,X.
    """
    g = invertible(4)
    u = unitary(4)
    s = he(hermitian(2), -.5)
    r = he(hermitian(2), -.5)
    sp = tensor(s, r)
    g_full = tensor(eye(4), g, eye(4))
    u_full = tensor(eye(4), u, eye(4))
    ld_outer, lc_outer = invertible(4), invertible(4)
    rf, lf = unitary(2), unitary(2)
    od, oc = hermitian(4), hermitian(4)
    for coupling, singular in product((0., 0.035), (1., .17, 1e-70, 0.)):
        # The singular case uses no inverse of the postselected operator.
        f = lf @ np.diag([1., singular]) @ (rf if singular > 1e-15 else eye(2))
        gd, gc = he(od, coupling), he(oc, coupling)
        ld = tensor(ld_outer, s) @ tensor(eye(2), gd)
        m = tensor(r, lc_outer) @ tensor(gc, eye(2)) @ tensor(eye(4), f)
        m /= np.linalg.norm(m)
        right = partial_trace(m.conj().T @ m, [2, 4], [0])
        left = partial_trace(gram(m), [2, 4], [0])

        def weight(tau):
            return partial_trace(tensor(eye(2), tau) @ gram(g), [2, 2], [0])

        q = weight(right)
        ql = weight(left)
        sqrt_q = hp(q, .5)
        gamma = s @ hp(s @ q @ s, -.5)
        w = sqrt_q @ gamma
        y = polar(sp @ g)
        t0 = y.conj().T @ g.conj().T @ tensor(hp(q, -.5) @ w, eye(2))
        d0 = y @ tensor(w.conj().T, eye(2))
        from_t0 = np.linalg.solve(sp @ g, t0 @ sp @ tensor(sqrt_q, eye(2)))
        record("central copy identity with W adjoint", norm(from_t0-d0))
        record("central copy unitarity", norm(gram(d0)-eye(4)))

        # Independently compute the rectangular row and the factored isometry.
        g_small = tensor(g, eye(4))
        blocks = (tensor(s, m) @ g_small).reshape(2, 8, 16)
        yrow = polar(blocks.reshape(2, 128)).reshape(8, 16, 2)
        yrow = yrow.transpose(1, 0, 2).reshape(128, 2)
        iso = tensor(g_small.conj().T, eye(8)) @ tensor(
            hp(q, -.5), m.conj().T.reshape(-1, 1))
        record("row factorization by W", norm(yrow-iso @ w))
        record("row complementary isometry", norm(iso.conj().T @ iso-eye(2)))

        # The column's trace effect sees M M* rather than M* M.
        column = tensor(tensor(t0, eye(4)), eye(8)) @ tensor(eye(2), m.reshape(-1, 1))
        trace_effect = column.conj().T @ column
        prescribed = w.conj().T @ hp(q, -.5) @ ql @ hp(q, -.5) @ w
        record("trace effect with left Gram", norm(trace_effect-prescribed))

        l = u_full.conj().T @ tensor(ld, m) @ g_full
        hsnorm = np.linalg.norm(l)
        l /= hsnorm
        keep = (0, 1, 2, 3, 4, 5, 6, 11)
        reference = reduction(l, [2]*12, keep)
        # Trace out the physical X and its copy. The belt copies are gone.
        unrotated = partial_trace(reference, [2]*8, [0, 1, 2, 3, 4, 6])
        rot = tensor(eye(4), u, eye(4))
        unrotated = rot @ unrotated @ rot.conj().T
        # Discard the physical c,c0 and keep Z,d0,d,copy(Z).
        outside = partial_trace(unrotated, [2]*6, [0, 1, 2, 5])
        ldq = ld @ tensor(eye(4), sqrt_q)
        from_q = reduction(ldq/hsnorm, [2]*6, [0, 1, 2, 3])
        record("exterior after initial rotation and erasure", trace_norm(outside-from_q))
        inside = reduction(m, [2]*6, [0, 1, 2, 5])
        joined = partial_trace(tensor(outside, inside), [2]*8, (0, 1, 2, 4, 5, 6, 3, 7))
        final = tensor(eye(4), u.conj().T @ t0, eye(16))
        rec = final @ joined @ final.conj().T

        # Independent calculation of the operator on the discarded copies.
        gb = tensor(eye(2), g, eye(2))
        gob = tensor(gd, gc)
        sb = tensor(eye(2), sp, eye(2))
        tb = tensor(eye(2), t0, eye(2))
        qb = tensor(eye(2), sqrt_q, eye(4))
        copy = np.linalg.solve(sb @ gob @ gb, tb @ sb @ gob @ qb)
        candidate = l @ tensor(eye(2), copy, eye(2))
        recovered_vec = u_full.conj().T @ tensor(eye(4), t0, eye(4)) @ tensor(ldq, m)/hsnorm
        record("copy pull-through, also singular filters", norm(candidate-recovered_vec))
        record("CP output with exterior and interior copies",
               trace_norm(rec-reduction(candidate, [2]*12, keep)))
        sv2 = np.linalg.svd(copy, compute_uv=False)**2
        lower = np.linalg.eigvalsh(rec-min(sv2)*reference).min()
        upper = np.linalg.eigvalsh(max(sv2)*reference-rec).min()
        record("two Loewner bounds, worst violation", max(0, -lower, -upper))
        if coupling == 0:
            record("exact model recovered density", trace_norm(rec-reference))
            record("exact model trace preservation", norm(trace_effect-eye(2)))
    check_transport_shift(t0, sp, g, d0, sqrt_q)


def check_transport_shift(t0, sp, g, d0, sqrt_q):
    full = he(hermitian(4))
    xs, ws = np.polynomial.legendre.leggauss(256)
    xs = 6*xs
    ws = 6*ws
    normp = ws @ np.exp(-np.cosh(xs))
    left = np.zeros((4, 4), complex)
    right = np.zeros_like(left)
    core = g @ d0 @ tensor(np.linalg.inv(sqrt_q), eye(2))
    for t, weight in zip(xs, ws):
        v = hp(full, -1j*t) @ hp(sp, 1j*t)
        left += (weight*np.exp(-np.cosh(t))/normp) * v @ t0 @ v.conj().T
        right += (weight*np.exp(-np.cosh(t+1j))/normp) * v @ core @ v.conj().T
    record("shifted real-time kernel", norm(np.linalg.solve(full, left @ full)-right))


def check_modular_rotation():
    """Test both modular losses, the two orderings, and the partial transpose edge."""
    da, de, dc = 2, 3, 2
    full_dim = da*de*dc
    dims = (da, de, dc)
    source = random_matrix(full_dim)
    state = density(source) * .9 + .1 * eye(full_dim)/full_dim
    x0 = partial_trace(state, dims, (0, 1))
    y0 = partial_trace(state, dims, (1, 2))
    s0 = partial_trace(state, dims, (1,))
    x, y, s = tensor(x0, eye(dc)), tensor(eye(da), y0), tensor(eye(da), s0, eye(dc))
    delta = entropy(x0)+entropy(y0)-entropy(s0)-entropy(state)
    root = hp(state, .5)

    def powers(a):
        lam, u = np.linalg.eigh(a)
        return lambda z: (u*lam**z) @ u.conj().T

    po, px, py, ps, ps0 = map(powers, (state, x, y, s, s0))
    k = hp(x0, .5) @ tensor(eye(da), hp(s0, -.5))
    l = hp(y0, .5) @ tensor(hp(s0, -.5), eye(dc))
    k = k.reshape(da, de, da, de).transpose(0, 2, 1, 3).reshape(da**2, de, de)
    l = l.reshape(de, dc, de, dc).transpose(1, 3, 0, 2).reshape(dc**2, de, de)

    def kz(z):
        return ps0(1j*z) @ k @ ps0(-1j*z)

    def rows(a):
        return a.reshape(dims+dims).transpose(0, 3, 2, 5, 1, 4).reshape(da**2*dc**2, de**2)

    def f(z):
        return np.einsum("jab,ibc,cd,led,kae->ijkl", l, kz(z), s0, l.conj(),
                         kz(z.conjugate()).conj(), optimize=True).reshape(da**2*dc**2, -1)

    def ztest(t):
        return ps(1j*t) @ px(.5) @ ps(-.5-1j*t) @ py(.5)

    def edge_arrays(t):
        kn = ps0(.5) @ kz(t).conj().transpose(0, 2, 1) @ ps0(-.5)
        first = kn[:, None] @ l[None, :] @ ps0(.5)
        second = l[None, :] @ kn[:, None] @ ps0(.5)
        return [a.reshape(da**2*dc**2, -1) for a in (first, second)]

    # The 5-index trace in f is deliberately independent of either factorization.
    for t in (-1.2, -.23, 0., .24, 1.5):
        z = ztest(t)
        neutral = rows(z.conj().T) @ rows(z).conj().T
        record("real-line crossing array", trace_norm(f(t)-neutral))
        edge = pt(f(t-.5j), da**2, dc**2)
        first, second = edge_arrays(t)
        record("transposed lower edge array", trace_norm(edge-first@second.conj().T))
        record("transposed edge norm excess", max(0., trace_norm(edge)-1.))
        # Restrict to copy(A) and physical C as in the averaged argument.
        vector = ps(1j*t) @ px(-1j*t) @ po(.5+1j*t) @ py(-1j*t)
        actual = reduction(vector, dims+dims, (3, 2))
        direct = reduction(po(.5+1j*t), dims+dims, (3, 2))
        record("opposite-side marginal", trace_norm(actual-direct))

    xs, ws = np.polynomial.legendre.leggauss(160)
    ml, imag, corr = 0., 0., 0.
    for t, weight in zip((xs+1)*3, ws*3):
        for a in [-t, t]:
            w = pi/2 * np.cosh(pi*a)**-2
            gamma = .5+1j*a
            d1 = po(gamma) - px(gamma) @ ps(-gamma) @ py(gamma)
            d2 = (py(1j*a) @ po(-1j*a)-ps(1j*a) @ px(-1j*a)) @ root
            d3 = ztest(a) - py(1j*a) @ root @ py(-1j*a)
            ml += weight*w*np.linalg.norm(d1)**2
            imag += weight*(pi/2)/np.sinh(pi*a)**2*np.linalg.norm(d2)**2
            corr += weight*w*np.linalg.norm(d3)**2
    record("integrated modular bound excess", max(0., ml-delta, imag-delta, corr-4*delta))
    record("exact partition of modular losses", ml+imag-delta)
    assert min(ml, imag, corr, delta) > 1e-5
    # Direct check of the sign and i/2 translation in the principal value formula.
    t = .39
    total = 0
    for x, weight in zip((xs+1)*5, ws*5):
        total += weight*((f(t+x-.5j)+f(t-x-.5j))/np.cosh(pi*x)
                         + 1j*(f(t+x)-f(t-x))/np.sinh(pi*x))
    record("shifted principal value formula", trace_norm(f(t)-total), 2e-9)
    print(f"Modular losses {ml:.5g}, {imag:.5g}, conditional information {delta:.5g}")


def check_receiver_moments():
    d, a, b = 4, 3, 2
    u = hermitian(d*a)
    v = hermitian(d*b)
    u /= max(norm(pt(u, d, a)), 1.)
    v /= max(norm(pt(v, d, b)), 1.)
    uu = tensor(u, eye(b))
    vv = tensor(v, eye(a)).reshape(d, b, a, d, b, a).transpose(
        0, 2, 1, 3, 5, 4).reshape(d*a*b, -1)
    record("reverse order after partial transpose on common leg",
           norm(pt(uu @ vv, d, a*b)-pt(vv, d, a*b)@pt(uu, d, a*b)))
    raw = partial_trace(vv @ uu @ uu @ vv, [d, a, b], [1, 2])
    vt = pt(v, d, b)
    one = (u @ u).reshape(d, a, d, a)
    two = (vt @ vt).reshape(d, b, d, b)
    rhs = np.einsum("iajb,icje->acbe", one, two).reshape(a*b, a*b)
    record("receiver sandwich array", norm(raw-rhs))
    marginal = density(random_matrix(a))
    w = he(hermitian(a), 1.0)
    p = np.trace(marginal@w).real
    eta = .01
    h = hp(marginal, .5)
    t = marginal + (eta/p)*h @ w @ h
    clip = h @ hp(t, -.5)
    record("clipping violations", max(
        0., norm(clip)-1., np.linalg.eigvalsh(clip @ marginal @ clip.conj().T-marginal).max(),
        norm(clip.conj().T @ w @ clip)-p/eta, np.linalg.norm((eye(a)-clip)@h)**2-eta))


def check_positive_expansion():
    # Exact finite word analogue of the continuous insertion integral.
    # A term is determined by a subset of the time slots in W W*.
    def components(subset, supports):
        left = set(subset)
        result = []
        while left:
            i = left.pop()
            part = {i}
            sites = set(supports[i])
            while True:
                add = {j for j in left if sites.intersection(supports[j])}
                if not add:
                    break
                for j in add:
                    sites |= set(supports[j])
                part |= add
                left -= add
            result.append(tuple(sorted(part)))
        return tuple(sorted(result))

    slots = [(0, 1), (2,), (1, 2), (3,)]
    ys = []
    for sites in slots:
        local = random_matrix(2**len(sites))
        local /= norm(local)
        ys.append(tensor(eye(2**sites[0]), local, eye(2**(3-sites[-1]))))
    wts = [.0005, .0003, .0006, .0004]
    w = eye(16)
    for a, b in zip(wts, ys):
        w = w @ (eye(16)+a*b)
    labels = slots + slots[::-1]
    ys = ys+[a.conj().T for a in ys[::-1]]
    wts = wts + wts[::-1]
    gas = {}
    configs = []
    for word in product([False, True], repeat=len(labels)):
        subset = tuple(i for i in range(len(word)) if word[i])
        config = components(subset, labels)
        configs.append(config)
        for p in config:
            if p in gas:
                continue
            area = sum(len(labels[i]) for i in p)
            y = eye(16)
            support = set()
            for i in p:
                y = y @ ys[i]
                support.update(labels[i])
            h = (y+y.conj().T)/2
            nu = eye(16)+np.exp(-area)*h
            a = np.exp(area)*np.prod([wts[i] for i in p])
            gas[p] = (support, nu, a)
            assert np.linalg.eigvalsh(nu).min() > .5
    assert len(set(configs)) == len(configs)
    z = np.zeros(16)
    terms = []
    for config in configs:
        positive, coefficient = eye(16), 1.
        mask = 0
        for p in config:
            supp, nu, a = gas[p]
            positive = positive @ nu
            coefficient *= a
            mask += sum(1<<i for i in supp)
        terms.append((config, mask, coefficient, positive))
        for region in range(16):
            if (mask & region) == mask:
                z[region] += (-1.)**len(config)*coefficient
    assert z.min() > 0
    reconstructed = 0
    l0 = random_matrix(16)
    total = np.trace(l0 @ gram(w) @ l0.conj().T).real
    moments = {}
    for config, mask, coefficient, positive in terms:
        term = z[15 ^ mask]*coefficient*positive
        reconstructed = reconstructed+term
        prob = np.trace(l0 @ term @ l0.conj().T).real / total
        assert prob > 0.
        for take in product([False, True], repeat=len(config)):
            designated = tuple(p for p, present in zip(config, take) if present)
            moments[designated] = moments.get(designated, 0.)+prob
    record("positive sparse expansion of a noncommuting word", norm(reconstructed-gram(w)))
    record("sparse probabilities sum to one", moments[()]-1.)
    bound = {p:2*a*np.exp(len(supp)) for p,(supp,nu,a) in gas.items()}
    excess = max(prob/np.prod([bound[p] for p in marked])-1.
                 for marked,prob in moments.items() if marked)
    record("sparse factorial moment excess", max(0., excess))


def check_random_isometry_moment():
    a = random_matrix(15, 3)
    a = a @ hp(a.conj().T @ a, -.5)
    ks = a.reshape(3, 5, 3)
    target = sum(x.conj().T @ gram(y) @ x for i,x in enumerate(ks)
                 for j,y in enumerate(ks) if i != j)
    cost, error = np.zeros((3,3), complex), np.zeros((3,3), complex)
    for phases in product([1, 1j, -1, -1j], repeat=3):
        m = np.einsum('i,ijk->jk', phases, ks)
        diff = m.conj().T @ m-eye(3)
        cost += diff @ diff/64
        w = polar(m).conj().T
        error += (m-w).conj().T @ (m-w)/64
    record("fourth-root random isometry moment", norm(cost-target))
    record("polar replacement moment excess", max(0., np.linalg.eigvalsh(error-cost).max()))


def check_ordered_product():
    """Appendix A.3 with genuine noncommuting gates and distinct evolutions."""
    for size in (3, 5, 8):
        v, w = unitary(size), unitary(size)
        gates = [invertible(size, .23) for _ in range(6)]
        for left, right in [(v, w), (w, v)]:
            a = [left @ x @ left.conj().T for x in gates]
            b = [right @ x @ right.conj().T for x in gates]
            prod = lambda seq: np.linalg.multi_dot(seq+[eye(size)]) if seq else eye(size)
            ref = np.linalg.solve(prod(b), prod(a))
            items = []
            for i in range(len(gates)):
                suffix = prod(b[i+1:])
                insert = np.linalg.solve(b[i] @ suffix, (a[i]-b[i]) @ suffix)
                native = prod(gates[i+1:])
                test = np.linalg.solve(gates[i] @ native,
                                       right.conj().T @ (a[i]-b[i]) @ right @ native)
                record("evolved suffix at native order", norm(insert-right @ test @ right.conj().T))
                items.append(eye(size)+insert)
            record("gatewise product ratio and inverse", norm(ref-prod(items)))


def check_hole_trial():
    """Compare right-action effects with the explicit transposed Kraus POVM."""
    for d in (4, 8):
        g = invertible(d, .87)
        p = 0.5/norm(np.linalg.inv(g))**2
        success = sqrt(p)*np.linalg.inv(g)
        fail = hp(eye(d)-gram(success), .5)
        op, op2 = success.T, fail.T
        record("trial POVM completeness on the copy",
               norm(op.conj().T@op+op2.conj().T@op2-eye(d)))
        least = np.linalg.eigvalsh(op.conj().T@op).min()
        record("worst-input success probability", least-.5/np.linalg.cond(g)**2)
        disconnected = invertible(d)
        rotation = unitary(d)
        connected = rotation.conj().T @ disconnected @ g
        measured = tensor(eye(d), op) @ connected.reshape(-1)
        record("disconnected branch after successful copy operation",
               norm(rotation@measured.reshape(d, d)/sqrt(p)-disconnected))
        full = (measured[:, None] @ measured.conj()[None, :])
        failed = tensor(eye(d), op2) @ connected.reshape(-1)
        full += failed[:, None] @ failed.conj()[None, :]
        record("unconditional physical trial marginal",
               trace_norm(partial_trace(full, (d, d), (0,))-gram(connected)))


def check_core_reweighting():
    """An exactly classical correlation between branches exposes an erroneous reweighting."""
    p = np.array([.41, .59])
    target = np.diag(p)
    d = np.diag([1., .01])
    new_law = p*(d.diagonal()**2)
    new_law /= new_law.sum()
    assert trace_norm(np.diag(new_law)-target) > 1.
    actual = np.zeros_like(target)
    for i in range(2):
        marginal = np.diag(np.eye(2)[i])
        conditioned = tensor(marginal, marginal)
        modified = tensor(d, np.eye(2)) @ conditioned @ tensor(d, np.eye(2))
        actual += p[i]*partial_trace(modified/modified.trace(), (2, 2), (1,))
    record("exterior invariant under fixed old probabilities", trace_norm(actual-target))
    # For nonproduct branches test the conditional inequality, even with rare outcomes.
    for d in (2, 4):
        s = density(random_matrix(d*d))
        k = invertible(d, .7)
        end = partial_trace(s, [d, d], [1])
        defect = trace_norm(s-tensor(partial_trace(s, [d, d], [0]), end))
        post = tensor(k, eye(d)) @ s @ tensor(k.conj().T, eye(d))
        after = partial_trace(post/post.trace(), [d, d], [1])
        record("normalized core change inequality, excess",
               max(0., trace_norm(end-after)-np.linalg.cond(k)**2*defect))


if __name__ == "__main__":
    np.seterr(divide="raise", invalid="raise", over="raise")
    check_log_polar_ode()
    check_square_root_flow()
    check_weight_matching()
    check_belt_map()
    check_modular_rotation()
    check_receiver_moments()
    check_positive_expansion()
    check_random_isometry_moment()
    check_ordered_product()
    check_hole_trial()
    check_core_reweighting()
    for task, err in observed.items():
        print(f"{err:10.3e}  {task}")
    print(f"PASS  {len(observed)} finite-dimensional checks, seed {SEED}")
