"""Tests of the alternate information-contraction argument.

These small matrices check identities, including singular row supports and
arbitrarily oriented exterior insertions. They cannot measure an asymptotic rate.
"""
import numpy as np
from check_algebra import (
    eye, gram, tensor, random_matrix, hermitian, invertible, unitary, he, hp, norm,
    density, entropy, partial_trace, log_gram, filter_op, record, observed, polar, fd4,
)


def orthogonal_projection(m, v):
    """Real orthogonal projection of v onto Hermitian multiples of m."""
    lam, q = np.linalg.eigh(gram(m))
    # Singular cases have a very well separated numerical kernel in these tests.
    lam = np.where(lam > 1.e-11*lam[-1], lam, 0.)
    raw = v @ m.conj().T
    rhs = q.conj().T @ (raw+raw.conj().T) @ q
    den = lam[:, None]+lam[None, :]
    ell = np.zeros_like(rhs)
    np.divide(rhs, den, where=(den > 0), out=ell)
    return (q @ ell @ q.conj().T) @ m


def iv_projection(m, v):
    return 1j*orthogonal_projection(m, -1j*v)


def real_inner(x, y):
    return np.vdot(x, y).real


def test_quadratic_projection():
    for d, r in ((3, 4), (5, 3), (5, 5)):
        m, v = random_matrix(d, r), random_matrix(d, r)
        p = orthogonal_projection(m, v)
        record("projection idempotence", norm(orthogonal_projection(m, p)-p))
        for _ in range(4):
            h = hermitian(d)
            record("real projection orthogonality", real_inner(v-p, h@m))
        z = random_matrix(d)
        p = orthogonal_projection(m, z @ m)
        w = gram(m)
        lam, q = np.linalg.eigh(w)
        supp = q[:, lam > 1.e-11*lam[-1]]
        proj = gram(supp)
        wp = supp.conj().T @ w @ supp
        zp = supp.conj().T @ z @ supp
        off = (eye(d)-proj) @ z @ m
        value = h_metric(wp, zp) + real_inner(off, off)
        record("tanh and sech formula including row complement", real_inner(p,p)-value)


def h_metric(w, z):
    x = z @ hp(w, .5)
    log = log_gram(hp(w, .5))
    s = filter_op(log, x, lambda a: np.tanh(a/2))
    r = filter_op(log, x.conj().T, lambda a: 1/np.cosh(a/2))
    return .5*(real_inner(x,x)-real_inner(x,s)+real_inner(x,r))


def kraus_row_transfer(l, site, n):
    # Introduce a physical register for the copy at site and freeze its old column at 0.
    values = []
    for i in range(2):
        link = eye(2)[:, i:i+1] @ eye(2)[0:1, :]
        a = tensor(eye(2**site), link, eye(2**(n-1-site)))
        values.append(l @ a @ np.linalg.inv(l))
    return np.stack(values, axis=1).reshape(2**(n+1), 2**n)


def test_postselection_support(n):
    """Check the support calculation with and without separated cones.

    The negative control n=4 has overlapping cones. The positive control n=8
    has enough room for two layers of spreading in each direction.
    """
    dim = 2**n
    belt = dim//4
    s = tensor(*(he(hermitian(2),-.4) for _ in range(n)))
    end = tensor(invertible(4,.3),eye(dim//16),invertible(4,.3))
    layer = tensor(eye(2), *(invertible(4,.18) for _ in range((n-2)//2)), eye(2))
    if n == 8:
        seam = tensor(eye(4),invertible(4,.12),invertible(4,.12),eye(4))
    else:
        seam = eye(dim)
    l = s @ end @ layer @ seam
    mz = kraus_row_transfer(l,0,n).reshape(2,2*belt,2,dim).transpose(0,2,1,3).reshape(2*dim,dim)
    mx = kraus_row_transfer(l,n-1,n)
    # The data operation touches 0 and 1 via mz. Track the cone of LL*.
    edges = [(0,1),(n-2,n-1)]
    odd_pairs = [(k,k+1) for k in range(1,n-1,2)]
    even_pairs = [(k,k+1) for k in range(2,n-2,2)]
    reach={0,1}
    for pairs in (edges,odd_pairs,even_pairs,even_pairs,odd_pairs,edges):
        for pair in pairs:
            if reach.intersection(pair):
                reach.update(pair)
    assert (n==4 and reach==set(range(4))) or (n==8 and reach==set(range(5)))
    print(f"{n} spins, exact circuit cone uses {len(reach)} sites")
    for post in (eye(2),np.diag([1.,0.])):
        w = tensor(eye(dim),post) @ mx
        wlocal = w[:8,:4]
        record("local transfer on inner row", norm(w-tensor(eye(dim//4),wlocal)))
        ko = random_matrix(6,4).reshape(2,3,4)
        kn = random_matrix(6,4).reshape(2,3,4)
        lpost = l @ tensor(eye(dim//2),post.T)

        def exterior_rows(k):
            return np.stack([tensor(k[:,i],eye(dim//2))@mz for i in range(3)])

        def full_matrix(k):
            rows = np.stack([w @ a @ l for a in exterior_rows(k)])
            expanded = rows.transpose(1,0,2).reshape(2*dim,3,2,belt,2)
            compact = expanded[:,:,0,:,0].reshape(2*dim,3*belt)
            # Site order (exterior, physical belt, X, exterior copy, belt copy, X copy).
            direct = np.einsum("hgac,abxcdy->hbxygd", k.reshape(2,3,2,2),
                               lpost.reshape(2,belt,2,2,belt,2), optimize=True).reshape(2*dim,3*belt)
            record("two exterior realizations of the same vector",norm(compact-direct))
            return compact

        m, v = full_matrix(ko), full_matrix(kn)
        cm, cv = exterior_rows(ko) @ l, exterior_rows(kn) @ l
        rho = sum(gram(x) for x in cm)
        cross = sum(y @ x.conj().T for x,y in zip(cm,cv))
        # Use the rectangular pseudoinverse. Forming the inverse of the
        # Gram matrix would square the condition number of the input.
        z = np.hstack(cv) @ np.linalg.pinv(np.hstack(cm), rcond=1e-12)
        record("tangent prior to appending the inside", norm(cross-z@rho),2e-8)
        extent = 2**(2 if n==4 else len(reach))
        z1 = z.reshape(extent,dim//extent,extent,dim//extent)
        zout = np.einsum("aibi->ab", z1)/(dim//extent)
        local_error = norm(z-tensor(zout,eye(dim//extent)))
        if n==4:
            assert local_error>1.e-3
            print(f"Overlapping-cone control, two-site truncation error {local_error:.5f}")
            continue
        record("exterior insertion has exact bounded support",local_error,3e-8)
        zz = tensor(z,eye(2))
        record("paired tangent factors through exterior", norm(v@m.conj().T-zz@gram(m)),3e-8)
        record("tangent weighted norm excess", max(0.,np.linalg.norm(zz@m)-np.linalg.norm(v)))
        mr = m.reshape(2*belt,4,3*belt).transpose(0,2,1).reshape(2*belt,12*belt)
        vr = v.reshape(2*belt,4,3*belt).transpose(0,2,1).reshape(2*belt,12*belt)
        zr = tensor(zout,eye(2*belt//extent))
        record("traced tangent factors through exterior", norm(vr@mr.conj().T-zr@gram(mr)),3e-8)
        p, q = orthogonal_projection(m,v), orthogonal_projection(mr,vr)
        assert real_inner(p,p) >= real_inner(q,q)-1e-8
        record("same weighted norm before and after tracing T",
               np.linalg.norm(zr@mr)-np.linalg.norm(zz@m),2e-8)


def h_scalar(rho, sigma, t):
    p, u = np.linalg.eigh(rho)
    q, v = np.linalg.eigh(sigma)
    weight = abs(u.conj().T @ v)**2
    return np.sum(weight * p[:, None]**2 / (p[:, None]+t*q[None,:])).real


def test_flag_integral():
    dims = (2, 2, 2)
    ah, tdim = 4, 2
    rho = density(invertible(8,.6))
    ht = partial_trace(rho,dims,(1,2))
    a_h = partial_trace(rho,dims,(0,1))
    h = partial_trace(rho,dims,(1,))
    sigma = tensor(eye(2)/2.,ht)
    sigma_ah = tensor(eye(2)/2.,h)
    expected = entropy(ht)+entropy(a_h)-entropy(h)-entropy(rho)
    p = tensor(np.array([[0.,1.],[1.,0.]]),eye(8))
    xs, ws = np.polynomial.legendre.leggauss(512)
    # t=exp(y), dt/t=dy. Keep a range that resolves the tails in ordinary precision.
    total = 0.
    for idx,(y,weight) in enumerate(zip(35*xs,35*ws)):
        t = np.exp(y)
        d = h_scalar(rho,sigma,t)-h_scalar(a_h,sigma_ah,t)
        total += weight*d
        if -6 < y < 6 and idx % 3 == 0:
            m = tensor(np.diag([1.,0.]),hp(rho,.5))+tensor(np.diag([0.,1.]),hp(sigma,.5)*np.sqrt(t))
            m = m/np.sqrt(1+t)
            v = p @ m
            big = iv_projection(m,v)
            small = iv_projection(m.reshape(2*ah,tdim*16), v.reshape(2*ah,tdim*16)).reshape(16,16)
            delta = big-small
            record("quadratic information integrand",(1+t)*real_inner(delta,delta)/4-d)
            rem = v-big
            record("Hermitian complementary representative",norm(rem@m.conj().T-m@rem.conj().T))
    record("conditional information integral with finite tails",expected-total,2e-10)


def petz(rho, kraus):
    tau = sum(k@rho@k.conj().T for k in kraus)
    js = [hp(rho,.5) @ k.conj().T @ hp(tau,-.5) for k in kraus]
    return tau, js


def test_compressed_interior():
    # A proper subspace of two output spins is the full interior. Keep one spin.
    dout, din = 3, 3
    enc = unitary(4)[:,:din].reshape(2,2,din)
    enc = [enc[:,i,:] for i in range(2)]
    nops = [tensor(eye(dout),a) for a in enc]
    piece_o = density(invertible(dout,.55))
    piece_i = density(invertible(din,.6))
    z = invertible(dout,.65)
    full_z = tensor(z,eye(din))
    red_z = tensor(z,eye(2))
    rho0 = tensor(piece_o,piece_i)
    tau0,j0 = petz(rho0,nops)
    h = hermitian(dout*din)
    for eps in (0.,.015,.4):
        rho = density(he(h,eps)@hp(rho0,.5))
        tau, j = petz(rho,nops)
        rhoz = full_z @ rho @ full_z.conj().T
        tauz,j_after = petz(rhoz,nops)
        record("commuting trace and exterior filter",norm(tauz-red_z@tau@red_z.conj().T))
        x = red_z @ hp(tau,.5)
        X = full_z @ hp(rho,.5)
        def lift(a, blocks):
            return sum(k.conj().T @ a @ b.conj().T for k,b in zip(nops,blocks))
        def adjoint(a,blocks):
            return sum(k @ a @ b for k,b in zip(nops,blocks))
        record("Petz lift of a weighted exterior vector", norm(lift(x,j)-X))
        record("Petz adjoint on the supported vector", norm(adjoint(X,j)-x))
        record("Petz lift after changing the exterior",norm(lift(hp(tauz,.5),j_after)-hp(rhoz,.5)))
        b = random_matrix(tau.shape[0])
        record("contractivity of the compressed lift",max(0.,np.linalg.norm(lift(b,j))-np.linalg.norm(b)))
        record("Lipschitz bound for the compressed lift",max(0.,
            np.linalg.norm(lift(b,j)-lift(b,j0)) - norm(np.vstack(j)-np.vstack(j0))*np.linalg.norm(b)))
        for rho1, cone in [(rho,full_z),(tau,red_z)]:
            sigma, jfilter = petz(rho1,[cone])
            X1 = cone @ hp(rho1,.5)
            for v in (-1.21, .65, .83):
                a1 = hp(rho1,1j*v) @ hp(sigma,-1j*v)
                b1 = hp(sigma,1j*v) @ jfilter[0].conj().T @ hp(rho1,-1j*v)
                y = hp(rho1,1j*v) @ X1 @ hp(rho1,-1j*v)
                record("two exterior unitaries for modular evolution", norm(a1 @ hp(sigma,.5) @ b1-y))
        if eps==0:
            record("exterior independence of interior Petz isometry",norm(np.vstack(j0)-np.vstack(j_after)))
            record("disconnected quadratic loss", h_metric(rho,full_z)-h_metric(tau,red_z))
            for u in (-.93,0.,.9):
                for a,b in [(x,X),(x.conj().T,X.conj().T)]:
                    y = hp(tau,1j*u) @ a @ hp(tau,-1j*u)
                    Y = hp(rho,1j*u) @ b @ hp(rho,-1j*u)
                    record("common lift for both modular orbits",norm(lift(y,j0)-Y))


def test_residual_transfer():
    """Move the same flag through an arbitrary isometry with two quantum histories."""
    v = unitary(8)[:, :2].reshape(2, 2, 2, 2)
    for rank in (2, 8):
        state = density(random_matrix(8, rank))
        replaced = tensor(eye(2)/2, partial_trace(state, (2,2,2), (1,2)))
        for t in (.01, .7, 1., 9., 100.):
            a = tensor(np.diag([1.,0.]),state) + t*tensor(np.diag([0.,1.]),replaced)
            lam, q = np.linalg.eigh(a/(1+t))
            m = q*np.sqrt(np.where(lam>1.e-12, lam, 0.))
            flip = tensor(np.array([[0.,1.],[1.,0.]]),eye(8))
            def step(x):
                raw = np.einsum("dtek,hkg->hdteg", v,x.reshape(8,2,16))
                return raw.reshape(32,32)
            def residual(vec,field):
                return iv_projection(vec,field)-iv_projection(
                    vec.reshape(-1,2*vec.shape[1]),field.reshape(-1,2*vec.shape[1])).reshape(vec.shape)
            before = residual(m,flip@m)
            new = step(m)
            direct = residual(new,step(flip@m))
            propagated = residual(new,step(before))
            record("projection intertwining across a channel step",norm(direct-propagated),1.e-9)
            record("projection one-step nonincrease, excess",
                   max(0.,np.linalg.norm(direct)-np.linalg.norm(before)),1.e-9)


def test_local_square_variation():
    """Compare the differentiated isolated square and its restored matrix.

    The local square has two spins and its exterior one spin. The derivative
    acts on one Hermitian term. The test uses a manufactured smooth pair of
    relative errors and generic constant boundary factors.
    """
    h, dv = 2*hermitian(4), hermitian(4)
    left, right = hermitian(4), random_matrix(4)
    out = invertible(2)
    cut_u, cut_g = unitary(8), invertible(8,.55)
    def z(u):
        return he(left, .03j*np.sin(u))
    def e(u):
        return eye(4)+.02*(np.cos(u)*right+np.sin(u)*right.conj().T)
    def mat(u):
        local = z(u) @ he(h+u*dv,-.5) @ e(u)
        return cut_u.conj().T @ tensor(local,out) @ cut_g
    for u in (-.6, .0, .35, 1.):
        h0 = h+u*dv
        # A valid two-sided derivative of the exact root via divided differences.
        root = he(h0,-.5)
        eig, vec = np.linalg.eigh(h0)
        delta = eig[:,None]-eig[None,:]
        weights = -.5*np.ones((4,4))
        near = abs(delta)<1e-8
        weights[~near] = (-np.expm1(.5*delta[~near]))/delta[~near]
        f = vec @ (weights*(vec.conj().T@dv@vec)) @ vec.conj().T
        # Include a nonzero, anti-Hermitian gauge on the left.
        j = .17j*hermitian(4)
        f = f + np.linalg.solve(root,j@root)
        dz = .03j*np.cos(u)*left@z(u)
        de = .02*(-np.sin(u)*right+np.cos(u)*right.conj().T)
        a1 = (dz-z(u)@j)@z(u).conj().T
        b1 = np.linalg.solve(e(u),f@e(u)+de)
        a = cut_u.conj().T @ tensor(a1,eye(2)) @ cut_u
        b = np.linalg.solve(cut_g,tensor(b1,eye(2))@cut_g)
        record("isolated derivative anti-Hermiticity",norm(a+a.conj().T))
        record("restored derivative with fixed boundary factors",
               norm(fd4(lambda t: mat(u+t))-a@mat(u)-mat(u)@b),1.e-9)


def test_processed_purification():
    # The matrix M can have a nonscalar right polar unitary.
    l = invertible(8,.62)
    k = tensor(eye(2),invertible(4,.75))
    m = k@l
    m /= np.linalg.norm(m)
    tau = gram(m)
    y = polar(m)
    record("actual processed vector from polar isometry",norm(hp(tau,.5)@y.conj().T-m))
    # Append by canonical recovery and compare the rectangular row construction.
    kraus = [tensor(eye(2),eye(4)[i:i+1,:]) for i in range(4)]
    marginal, js = petz(tau,kraus)
    row = np.hstack([a@m for a in kraus])
    via_polar = tensor(eye(4),y.conj().T)@polar(row)
    record("processed Petz isometry from the rectangular polar",
           norm(via_polar-np.vstack(js)))
    # The actual vector is stationary for a pair of alternating half steps.
    cy = m.reshape(2,4,2,4).transpose(1,3,0,2).reshape(16,2,2)
    lam = sum(a.conj().T@a for a in cy)
    kapp = sum(gram(a) for a in cy)
    vs = cy@hp(lam,-.5)
    ws = cy.conj().transpose(0,2,1)@hp(kapp,-.5)
    returned = sum(a @ kapp @ a.conj().T for a in ws)
    record("stationary odd half step",norm(sum(a@lam@a.conj().T for a in vs)-kapp))
    record("stationary even half step",norm(returned-lam))
    record("physical memory after a full odd emission",norm(kapp-marginal))


if __name__ == "__main__":
    test_quadratic_projection()
    test_postselection_support(4)
    test_postselection_support(8)
    test_flag_integral()
    test_compressed_interior()
    test_residual_transfer()
    test_local_square_variation()
    test_processed_purification()
    for name,value in observed.items():
        print(f"{value:10.3e}  {name}")
    print(f"PASS  {len(observed)} response identities")
