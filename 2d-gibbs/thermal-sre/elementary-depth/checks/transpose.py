"""PPT star identity and a negative control for the extra PPT hypothesis."""
from collections import defaultdict
import numpy as np
from ports import rand_u
from thermal import kron,rand_h
from scipy.linalg import expm
def ptr(x,d=2):
    return x.reshape(d,d,d,d).transpose(2,1,0,3).reshape(d*d,d*d)

def merge(ports):
    n=len(ports)
    order=list(range(0,2*n,2))+list(range(1,2*n,2))
    return kron(*ports).reshape((2,)*(4*n)).transpose(order+[i+2*n for i in order]).reshape([2**n]*4)

def contract(a,lst):
    return np.einsum('ca,abcd->bd',a,merge(lst))

def checks(seed=70253):
    rng=np.random.default_rng(seed)
    res=defaultdict(list)
    def test(tag,x,tol=1.e-10):
        v=float(np.max(abs(x)))
        res[tag].append(v);assert v<tol,(tag,v)
    eta=.09
    for n in [2,3,4]:
        for _ in range(12):
            a=expm(rand_h(2**n,rng)*1.6)
            x=expm(rand_h(2**n,rng)*1.2)
            # The matrices are near products after partial transpose and PPT.
            s=[kron(expm(.41*rand_h(2,rng)),expm(.51*rand_h(2,rng))) for i in range(n)]
            w=[v+.98*eta*np.linalg.eigvalsh(v)[0]*ptr(rand_h(4,rng)) for v in s]
            assert min(np.linalg.eigvalsh(v)[0] for v in w)>0
            t=contract(a,w)
            r=contract(a.T,[ptr(v) for v in w])
            surrogate=contract(a,s)
            test("white transpose identity",t-r)
            test("star lower order",min(0.,np.linalg.eigvalsh(t-(1-eta)**n*surrogate)[0]))
            test("star upper order",min(0.,np.linalg.eigvalsh((1+eta)**n*surrogate-t)[0]))
            # Recover the effective tester by probing with matrix units.
            z=np.zeros((4,4),complex)
            for i in range(4):
                for j in range(4):
                    e=np.zeros_like(z)
                    e[i,j]=1.
                    z[j,i]=np.trace(x@contract(a,[e]+w[1:]))
            test("probe positivity",min(0.,np.linalg.eigvalsh(z)[0]))
            test("probe PPT",min(0.,np.linalg.eigvalsh(ptr(z))[0]))
            test("induced probe evaluates star",np.trace(z@w[0])-np.trace(x@t))
    # If the other edge is maximally entangled the remaining tester need not be PPT.
    psi=np.eye(2).ravel()/np.sqrt(2)
    bell=np.outer(psi,psi)
    z=np.zeros((4,4),complex)
    for i in range(4):
        for j in range(4):
            e=np.zeros_like(z);e[i,j]=1.
            z[j,i]=np.trace(bell@contract(bell,[e,bell+.01*np.eye(4)]))
    control=np.linalg.eigvalsh(ptr(z))[0]
    assert control<-.1
    # Check the formula for the moments of one random maximally entangled projector.
    for d in range(2,12):
        u=rand_u(d,rng)
        v=u.ravel()/np.sqrt(d)
        t=ptr(np.outer(v,v.conj()),d=d)
        test("maximally entangled transpose",t@t-np.eye(d*d)/d**2)
    return res,float(control)
if __name__=="__main__":
    a,w=checks()
    for k,v in a.items():print(f"{k:<36s} n={len(v):4d} max={max(v):.3g}")
    print("Total",sum(len(v) for v in a.values()))
    print("Negative eigenvalue without the PPT hypothesis",w)
