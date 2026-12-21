"""Independent dense checks for the rescaled resolvent and the thermal column."""
import numpy as np
from numpy.linalg import norm, inv
from scipy.linalg import expm, polar, logm
from numpy.polynomial.legendre import leggauss
from pressure_strip import rand, herm, power
from ensemble_repair import adj


def integral():
    worst1, worst2, mine = 0., 0., 1.
    pts, weights = leggauss(30)
    for n in [2, 5, 9]:
        for _ in range(4):
            H = herm(n)*4
            D = expm(.25*rand(n)/np.sqrt(n))
            B = adj(D)@D
            root = expm(-H/2)
            evals,u = np.linalg.eigh(H)
            q = np.zeros_like(D)
            l = q.copy()
            eye = np.eye(n)
            for center in np.arange(-71.,73.,2):
                for x,w in zip(pts,weights):
                    t = center+x
                    f = (u*(1+np.exp(evals+t))**(-.5))@adj(u)
                    g = (u*(1+np.exp(-evals-t))**(-.5))@adj(u)
                    mat = eye+f@(B-eye)@f
                    mine = min(mine,min(np.linalg.eigvalsh(mat)))
                    invm = inv(mat)
                    q += w/np.pi*D@f@invm@g
                    l += w*g@(eye-invm)@g
            worst1 = max(worst1, norm(q-polar(D@root)[0],2))
            worst2 = max(worst2, norm(l-H-logm(root@B@root),2))
    assert max(worst1,worst2) < 1.e-9 and mine > .01
    print(f"Polar integral residual {worst1:.3g}, log difference {worst2:.3g}")
    print(f"Smallest observed preconditioned eigenvalue {mine:.6f}")


def product_polar():
    worst, rel, hist = 0., 0., []
    for n,r in [(6,2),(9,5),(15,4)]:
        init = polar(rand(n,r))[0]
        items = [expm(.3*rand(n)/np.sqrt(n)) for _ in range(7)]
        l = init
        prev = init
        v = [init.copy() for _ in range(6)]
        for d in items:
            left = l@adj(l)
            a,sv,_ = np.linalg.svd(l, full_matrices=False)
            root = (a*sv)@adj(a)
            for i in range(6):
                t = 10.**(-2*(i+1))
                # Avoid conditioning a numerical eigensolver at the null space.
                y = t*np.eye(n)+(a*(np.sqrt(sv**2+t**2)-t))@adj(a)
                v[i] = polar(d@y)[0]@v[i]
            prev = polar(d@root)[0]@prev
            l = d@l
            worst = max(worst,norm(polar(l)[0]-prev,2))
            rel = max(rel,norm(root@root-left,2))
        hist.append([norm(polar(l)[0]-w,2) for w in v])
    errors = np.max(hist,axis=0)
    assert max(worst,rel,errors[-1]) < 1.e-9
    print(f"Rectangular product polar residual {worst:.3g}")
    print("Regularized polar errors", *(f"{e:.3g}" for e in errors))


def column():
    worst, gram_error, ratio_error = 0., 0., 0.
    for _ in range(45):
        dc = 2
        dd = 3
        lift = lambda a: np.kron(a,np.eye(dc))
        inc = lambda mat: np.kron(np.eye(dd),mat.reshape(-1,1))
        up = expm(1j*herm(dc*dd))
        vd = expm(1j*herm(dd))
        vc = expm(1j*herm(dc))
        v = np.kron(vd,vc)
        wd = expm(1j*herm(dd))
        wc = expm(1j*herm(dc))
        w = np.kron(wd,wc)
        sd = expm(herm(dd)/2)
        sc = expm(herm(dc)/2)
        s0 = np.kron(sd,sc)
        g = expm(.2*rand(dc*dd))
        z = expm(.13j*herm(dc))
        e = expm(.11*rand(dc))
        m = z@expm(-herm(dc)/2)@e
        m /= norm(m)
        q = np.trace((np.kron(np.eye(dd),adj(m)@m)@g@adj(g)).reshape(dd,dc,dd,dc),axis1=1,axis2=3)
        f = lift(adj(g))@inc(adj(m))@sd
        j = polar(f)[0]
        gram_error = max(gram_error,norm(sd@q@sd-adj(f)@f))
        y = polar(adj(g)@s0)[0]
        t0 = adj(y)@adj(g)@np.kron(sd@power(sd@q@sd,-.5),np.eye(dc))
        left = lift(adj(up)@v@w@t0@adj(w)@adj(v))@inc(m)
        B = adj(vc)@z@inv(adj(e))
        D = adj(g)@np.kron(np.eye(dd),adj(wc)@B)@inv(adj(g))
        right = lift(adj(up)@v@w@adj(y))@np.kron(D,(z@e).T)@j@adj(wd)@adj(vd)
        worst = max(worst,norm(left-right,2))
        # Algebraic factorization of the square polar with noncommuting right errors.
        sd = expm(herm(5))
        sa = expm(herm(5))
        cell = expm(herm(5))
        ud,ua = expm(1j*herm(5)),expm(1j*herm(5))
        ed,ea = expm(.04*rand(5)),expm(.04*rand(5))
        vd,va = inv(cell)@ud@sd,inv(cell)@ua@sa
        ratio = inv(vd@ed)@va@ea
        r = ea@inv(ratio)@inv(ed)@ratio
        other = polar(adj(r)@sa)[0]@adj(ua)@ud
        ratio_error = max(ratio_error,norm(polar(adj(ratio)@sd)[0]-other))
    assert max(worst,gram_error,ratio_error) < 1.e-10
    print(f"Thermal transfer identity {worst:.3g}, reference Gram {gram_error:.3g}")
    print(f"Thermal square polar identity {ratio_error:.3g}")


if __name__ == "__main__":
    integral()
    product_polar()
    column()
