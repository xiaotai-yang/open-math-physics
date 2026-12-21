"""Dense tests for the single-output PPT estimate and receiver-list operation.

The channel being tested is the forging channel of Granha Jeronimo, Wu and Xu
(arXiv:2612.22902). The first-variation and conditional-score forms appear in
Appendix E of the Gibbs-width draft. Run with Python 3 and NumPy.
"""
from math import sqrt
import numpy as np
from check_algebra import (
    eye, gram, tensor, random_matrix, hermitian, invertible, norm, pt, entropy,
    density, partial_trace, record, observed,
)


def log_derivative(s, y):
    lam, u = np.linalg.eigh(s)
    assert min(lam)>0
    d = lam[:,None]-lam[None,:]
    h = np.empty_like(d)
    distinct = abs(d)>1e-11
    np.divide(np.log(lam[:,None])-np.log(lam[None,:]), d, where=distinct, out=h)
    h[~distinct] = (2/(lam[:,None]+lam[None,:]))[~distinct]
    return u @ (h*(u.conj().T@y@u)) @ u.conj().T


def forge_matrix(template, nc):
    """Return array [input row,input column,output row,output column]."""
    nb = len(template)//nc
    s = partial_trace(template,[nb,nc],(1,))
    out = np.zeros((nc,nc,nb,nb),complex)
    for i in range(nc):
        for j in range(nc):
            matrix_unit = eye(nc)[:,i:i+1]@eye(nc)[j:j+1,:]
            t = log_derivative(s,matrix_unit)
            z = template @ tensor(eye(nb),t)
            out[i,j] = partial_trace(z,[nb,nc],(0,)).T
    choi = out.transpose(0,2,1,3).reshape(nb*nc,nb*nc)
    record("forging Choi positivity, excess",max(0.,-np.linalg.eigvalsh(choi)[0]))
    record("forging trace preservation",norm(partial_trace(choi,[nc,nb],(0,))-eye(nc)))
    dest = partial_trace(template,[nb,nc],(0,))
    record("transpose on the reference marginal",
           norm(np.einsum("ij,ijkl->kl",s,out)-dest.T))
    return out


def centered_test(w, h, n, m):
    r = partial_trace(w,[n,m],(0,))
    s = partial_trace(w,[n,m],(1,))
    return np.trace(h@(w-tensor(r,s))).real


def compare(omega,na,nb,nc):
    ab = partial_trace(omega,[na,nb,nc],(0,1))
    ac = partial_trace(omega,[na,nb,nc],(0,2))
    bc = partial_trace(omega,[na,nb,nc],(1,2))
    c = partial_trace(omega,[na,nb,nc],(2,))
    conditional = entropy(ac)+entropy(bc)-entropy(c)-entropy(omega)
    chan = forge_matrix(bc,nc)
    forged = np.einsum("aibj,ijkl->akbl",ac.reshape(na,nc,na,nc),chan).reshape(na*nb,na*nb)
    h = hermitian(na*nb)
    h = h/max(1.,norm(pt(h,na,nb)))
    ht = pt(h,na,nb).T
    diff = np.trace(h@ab-ht@forged).real
    record("centered score uses the same signed difference",
           diff-centered_test(ab,h,na,nb)+centered_test(forged,ht,na,nb))
    record("PPT score bound, excess", max(0.,abs(diff)-sqrt(2*max(0.,conditional))))

    # Noncommuting, full and rank-deficient X,Y. Identity factors are explicit.
    e,u = np.linalg.eigh(tensor(eye(nb),c))
    y,v = np.linalg.eigh(bc)
    y = np.where(y<1e-12,0.,y)
    overlaps = u.conj().T@v
    lift_ac = tensor(ac,eye(nb)).reshape(na,nc,nb,na,nc,nb).transpose(
        0,2,1,3,5,4).reshape(na*nb*nc,-1)
    h0 = tensor(h,eye(nc))
    identity = eye(len(omega))
    xs,ws = np.polynomial.legendre.leggauss(384)
    action, grad_norm, q = 0.,0.,0.
    for angle,weight in zip(34*xs,34*ws):
        t = np.exp(angle)
        den = y[None,:]+t*e[:,None]
        w = u@(overlaps*(y[None,:]/den))@v.conj().T
        dw = u@(overlaps*(-e[:,None]*y[None,:]/den**2))@v.conj().T
        full = tensor(eye(na),w)
        direction = h0 @ tensor(eye(na),dw)
        deriv = 2*(np.trace(direction@omega@(full-identity).conj().T)
                   + t*np.trace(lift_ac @ direction @ full.conj().T)).real
        action += weight*t*deriv
        grad_norm += weight*t*t*(np.trace(dw@bc@dw.conj().T)
                      +t*np.trace(tensor(eye(nb),c)@dw@dw.conj().T)).real
        q += weight*t*np.trace(lift_ac@h0@full@full.conj().T).real
    record("first variation integrated against dt",action-diff,2e-9)
    record("derivative square has integral one half",grad_norm-.5,2e-9)
    record("forged expectation from the integrated minimizer",q-np.trace(ht@forged).real,2e-9)


def permute_receivers(w, order):
    n = len(order)
    positions = [0]+[1+i for i in order]
    return w.reshape([2]*(2*n+2)).transpose(positions+[i+n+1 for i in positions]).reshape(w.shape)


def list_increase():
    # Four exchangeable qubits as receivers, one reference qubit.
    import itertools
    state = density(random_matrix(32,6))
    state = sum(permute_receivers(state,p) for p in itertools.permutations(range(4)))/24.
    # Two disjoint one-site inputs, each sent to three receivers using one template.
    chan = forge_matrix(partial_trace(state,[2]*5,(2,3,4,1)),2)
    c1 = forge_matrix(partial_trace(state,[2]*5,(2,1)),2)
    for i,j in itertools.product(range(2),repeat=2):
        for t in range(3):
            y = partial_trace(chan[i,j],[2]*3,(t,))
            record("single output of a list agrees with its own channel",norm(y-c1[i,j]))
    reduced = partial_trace(state,[2]*5,(0,1,2))
    two = np.einsum('aijbkl,ikmn,jlrs->amrbns',reduced.reshape([2]*6),
                    chan,chan,optimize=True).reshape(128,128)
    assert abs(np.trace(two)-1.)<1.e-12
    assert min(np.linalg.eigvalsh(two))>-1e-12
    first = partial_trace(two,[2]*7,(0,1))
    for position in range(1,7):
        record("individual outputs of disjoint list channels",
               norm(partial_trace(two,[2]*7,(0,position))-first))
    baseline=partial_trace(state,[2]*5,(0,1))
    record("transposed receiver marginal under list enlargement",norm(
        partial_trace(first,(2,2),(1,))-partial_trace(baseline,(2,2),(1,)).T))
    def info(w,n):
        return entropy(partial_trace(w,[2]*n,(0,))) + entropy(
            partial_trace(w,[2]*n,tuple(range(1,n))))-entropy(w)
    record("total reference information monotonicity, excess",
           max(0.,info(two,7)-info(state,5)))


if __name__ == "__main__":
    np.seterr(divide="raise", invalid="raise", over="raise")
    for dims in [(2,2,2),(2,3,2),(3,2,2)]:
        n = int(np.prod(dims))
        compare(density(invertible(n,.43)),*dims)
        compare(density(random_matrix(n,2)),*dims)
    list_increase()
    for label,error in observed.items():
        print(f"{error:10.3e}  {label}")
    print(f"PASS  {len(observed)} receiver and variation checks")
