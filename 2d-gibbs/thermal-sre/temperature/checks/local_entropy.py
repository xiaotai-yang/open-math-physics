"""Small examples of the local log and recovery inequalities.
These checks do not assume or validate the additional response bound.
"""
import numpy as np
from scipy.linalg import expm
from numpy.linalg import norm, eigvalsh
from pressure_strip import fc, power, sub, entropy, rel, trdist, herm, density, rand, cmi


def logm(a):
    return fc(a, np.log)


def pos(a):
    s, u = np.linalg.eigh((a+a.conj().T)/2)
    return (u * s.clip(0.)) @ u.conj().T


def fixed_margin():
    maxerr, prop = 0., []
    for _ in range(20):
        sig = expm(-1.5*herm(16))
        sig /= np.trace(sig)
        om = sub(sig,[0,1,2])
        f = sub(om,[1,2])
        theta = np.kron(np.eye(2)/2,f)
        # A random admissible extension, with exactly the same F.
        y = density(8)
        b = np.kron(np.eye(2),power(f,.5)@power(sub(y,[1,2]),-.5))
        y = b@y@b.conj().T
        for t in [.01,.5,1.]:
            x = t*y+(1-t)*om
            delta = trdist(x,om)
            maxerr = max(maxerr, abs(np.trace((x-om)@logm(theta))),
                         norm(sub(x,[1,2])-f))
            for u in (-1,1):
                yp = pos(u*(x-om))/delta
                q = np.trace(yp@yp@power(theta,-1)).real
                assert q <= 16/delta**2 + 1.e-10
                r = .2
                q2 = np.trace(power(theta,1+r)@power(om,-r)).real
                e = np.trace(yp@(logm(theta)-logm(om))).real
                assert r*e <= np.log(q)+np.log(q2)+1.e-9
                assert -e <= np.log(q)+1.e-9
            # The next ratio is descriptive only.
            prop.append(rel(x,om)/(delta*(1+np.log(2/delta))))
    assert maxerr < 1.e-10
    print(f"Fixed-complement constraints residual {maxerr:.3g}")
    print(f"Largest relative entropy divided by delta*(1+log(2/delta)) {max(prop):.5f}")


def recovery():
    # One qubit in each of U,J,T,W. The state now has generic noncommuting terms.
    i = np.eye(2)
    eye4 = np.eye(4)
    tr = np.trace
    errs, slacks, responses = [], [], []
    for _ in range(32):
        u,j,t = herm(4),herm(4),herm(4)
        k = np.kron(u,eye4)+np.kron(np.kron(i,j),i)+np.kron(eye4,t)
        sig = expm(-2*k)
        sig /= tr(sig)
        j,t = 2*j,2*t
        jc = np.kron(j,i)+np.kron(i,t)
        s0 = sub(sig, [1,2,3])
        sj, st, sw = sub(s0,[0,1]), sub(s0,[1]), sub(s0,[1,2])
        e, h = np.kron(i,power(st,-.5)),np.kron(i,power(sw,.5))
        def rec(x):
            return h@np.kron(e@x@e,i)@h
        def adj(a):
            return e@sub(h@a@h,[0,1])@e
        obs = jc+np.kron(i,logm(sw))
        response = np.kron(i,logm(st))+j-adj(obs)
        test = density(4)
        x = .7*sj+.3*test
        y=rec(x)
        errs.extend([norm(sub(y,[0])-sub(x,[0])),abs(tr(x@adj(obs))-tr(y@obs)),
                     norm(sub(rec(sj),[1,2])-sw)])
        change = entropy(y)-entropy(s0)-tr(jc@(y-s0)).real
        prediction = (entropy(x)-entropy(sj)+cmi(s0,[0],[1],[2])
                      +tr((x-sj)@(response-j)).real
                      -tr(np.kron(j,i)@(rec(sj)-s0)).real)
        diff = change-prediction
        slacks.append(diff)
        rhs = rel(x, np.kron(i/2,st))-rel(y,np.kron(i/2,sw))
        errs.append(abs(diff-rhs))
        responses.append(abs(np.trace(np.kron(j,i)@(rec(sj)-s0))))
    print(f"Recovery, adjoint and exact entropy-loss identity residual {max(errs):.3g}")
    print(f"Least relative entropy slack {min(slacks):.6f}")
    print(f"Largest reference energy correction {max(responses):.6f}")
    assert max(errs)<1.e-10 and min(slacks)>=-1.e-11


if __name__=="__main__":
    fixed_margin()
    recovery()
