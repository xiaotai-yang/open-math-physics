"""Check the simultaneous-column argument on general complex spin interactions.
This tests finite algebra only, not the asymptotic constants in the estimates.
"""
import numpy as np
from math import prod


def thermal_root(n, rng, beta):
    def local(sites):
        # A generic Hermitian matrix on the indicated neighboring sites.
        d = 2**len(sites)
        raw = rng.normal(size=(d,d)) + 1j*rng.normal(size=(d,d))
        term = raw + raw.conj().T
        term /= np.linalg.norm(term, 2)
        rest = [j for j in range(n) if j not in sites]
        obj = np.kron(term, np.eye(2**len(rest))).reshape([2]*2*n)
        p = list(np.argsort(list(sites)+rest))
        return obj.transpose(p+[i+n for i in p]).reshape(2**n,2**n)
    terms = [local([j]) for j in range(n)]
    # Two snake rows with a vertical edge in each column.
    w = n//2
    terms += [local([j,j+1]) for j in range(n-1) if j != w-1]
    terms += [local([j,n-1-j]) for j in range(w)]
    assert np.linalg.norm(terms[0]@terms[n]-terms[n]@terms[0]) > 1e-6
    eig, vecs = np.linalg.eigh(sum(terms))
    x = np.exp(-beta*(eig - eig.min())/2)
    return (vecs*(x/np.linalg.norm(x)))@vecs.conj().T


def sequential(v, n, r):
    # Rows of B[j] are actual suffix vectors, with B[0] the target itself.
    B = [v[None, :]]
    k = int(np.ceil(np.log2(r)))
    for j in range(1,n):
        _, s, right = np.linalg.svd(v.reshape(2**j, -1),full_matrices=False)
        assert np.linalg.norm(s[r:]) < 1e-10
        B.append(right[:min(r,np.sum(s>1e-12))])
    state = np.zeros_like(v)
    state[0] = 1
    for j in range(n):
        if n-j <= k+1:
            block = B[j].T
        else:
            # Encode next input label under each emitted letter.
            coeff = B[j].reshape(len(B[j]), 2, -1) @ B[j+1].conj().T
            block = np.zeros((2, 2**k, len(B[j])),complex)
            block[:, :len(B[j+1]), :] = coeff.transpose(1,2,0)
            block = block.reshape(2**(k+1),-1)
        assert np.linalg.norm(block.conj().T@block-np.eye(block.shape[1])) < 1e-9
        # A (k+1)-spin input has its k-spin label followed by a blank bit.
        final = n-j <= k+1
        indices = np.arange(block.shape[1])*(2 if n-j >= k+1 else 1)
        rest = [i for i in range(block.shape[0]) if i not in indices]
        complete = np.linalg.qr(block,mode='complete')[0]
        unitary = np.empty_like(complete)
        unitary[:,indices] = block
        unitary[:,rest] = complete[:,block.shape[1]:]
        assert np.linalg.norm(unitary.conj().T@unitary-np.eye(len(unitary)))<1e-9
        state = (unitary @ state.reshape((2**j, len(unitary),-1))).ravel()
        if final:
            break
    err = np.linalg.norm(state-v)
    assert err<1e-9
    return err


def verify(F, n, r):
    squared = np.zeros(n-1)
    tails = np.zeros(n-1)
    probs = np.linalg.norm(F,axis=0)**2
    output = np.zeros_like(F)
    maxerr = 0.
    for j in range(1,n):
        d, e = 2**j, 2**(n-j)
        re = F.reshape(d,e,d,e).transpose(0,2,1,3).reshape(d*d,e*e)
        sig = np.linalg.svd(re,compute_uv=False)
        tails[j-1] = sig[r:]@sig[r:]
    for z, p in enumerate(probs):
        v = F[:,z]/np.sqrt(p)
        u = v.copy()
        budget = 0.
        for j in range(n-1,0,-1):
            d = 2**j
            l, sig, _ = np.linalg.svd(v.reshape(d,-1),full_matrices=False)
            squared[j-1] += p*sig[r:]@sig[r:]
            budget += np.linalg.norm(sig[r:])
            proj = l[:,:r] @ l[:,:r].conj().T
            u = (proj @ u.reshape(d,-1)).ravel()
        assert np.linalg.norm(u-v) <= budget+1e-10
        u /= np.linalg.norm(u)
        assert np.linalg.norm(u-v) <= 2*budget+1e-10
        output[:,z] = np.sqrt(p)*u
        maxerr = max(maxerr, sequential(u, n, r))
    assert (squared <= tails + 1e-10).all()
    err = np.abs(np.linalg.eigvalsh(F@F.conj().T-output@output.conj().T)).sum()/2
    assert err <= 2*np.sqrt(squared).sum()+1e-10
    return err,maxerr


def controls(rng):
    # Determinant-one commutator identity in composite spin dimensions too.
    for q in range(2,12):
        for _ in range(12):
            P = np.linalg.qr(rng.normal(size=(q,q))+1j*rng.normal(size=(q,q)))[0]
            phases = np.exp(1j*rng.uniform(-np.pi,np.pi,q))
            phases[-1] = np.conj(prod(phases[:-1]))
            D = np.diag(np.cumprod(phases))
            C = np.roll(np.eye(q),1,axis=0)
            first = P@D@P.conj().T
            second = P@C@P.conj().T
            first /= np.linalg.det(first)**(1/q)
            second /= np.linalg.det(second)**(1/q)
            value = first@second@first.conj().T@second.conj().T
            assert np.linalg.norm(value-(P*phases)@P.conj().T)<1e-11
    print("Balanced control identity verified in 120 cases, q=2,...,11.")


if __name__ == '__main__':
    rng = np.random.default_rng(20261220)
    controls(rng)
    for n in (4,6,8):
        for beta in (0.2,1.5,6.0):
            F = thermal_root(n, rng, beta)
            for r in (1,2,3,4):
                err, synth = verify(F,n,r)
                print(f"n={n} beta={beta:4.1f} r={r} distance={err:.6g} max synthesis error={synth:.2g}")
    print("All weighted column inequalities, rank constraints and moving-register tests passed.")
