"""Small examples for the fixed-conditioning argument."""
from itertools import product
import numpy as np
from identities import adj,check,matrix,mul,polar
from scale_identities import exponential_antihermitian


def oriented_gate(op,j,n=4):
    return np.kron(np.eye(2**j),np.kron(op,np.eye(2**(n-2-j))))


def square_step():
    n=4; size=2**n
    p=np.diag([1.,0.,0.,0.]); q=np.eye(4)-p
    word=np.eye(size,dtype=complex)[:,0]
    mats=[matrix(4) for _ in range(4)]
    sites=[0,2,1,0]
    def build(chosen,eps):
        b=[];t=[];w=[]
        for i,(mat,j) in enumerate(zip(mats,sites)):
            d=eps*mat if i in chosen else 0.*mat
            s=-q@d@p+p@adj(d)@q
            b.append(oriented_gate(np.eye(4)-d-s,j,n))
            t.append(oriented_gate(np.eye(4)+d,j,n))
            w.append(oriented_gate(exponential_antihermitian(s),j,n))
        b,t,w=[mul(x,size) for x in (b,t,w)]
        joint=b@t@w
        check(w@adj(w),np.eye(size))
        lam=adj(word)@b@word
        check(b@word,lam*word)
        check(np.linalg.solve(t,word),lam*w@np.linalg.solve(joint,word))
        return joint
    previous=None
    for ell in range(5):
        eps=.04/2**ell
        values={}
        for mask in product((0,1),repeat=4):
            inds=tuple(i for i,t in enumerate(mask) if t)
            values[inds]=build(inds,eps)
        largest=0.
        for inds,u in values.items():
            for j in inds:
                r=u@np.linalg.inv(values[tuple(i for i in inds if i!=j)])
                largest=max(largest,np.linalg.norm(r-np.eye(size),2))
        if previous is not None and largest>previous*.28:
            raise ArithmeticError("No quadratic suppression of the local ratios.")
        previous=largest
        # The differences at degrees zero and one are independent of the other factors.
        ratios=[]
        for k in range(4):
            ratios.append(values[tuple(range(k+1))]@np.linalg.inv(values[tuple(range(k))]))
        check(mul(ratios[::-1],size),values[tuple(range(4))])
    print("Quadratic cancellation checked on 80 ordered products and 160 single-factor ratios.")


def mirrored_copy():
    for nf in (2,3,5):
        for n in (2,3):
            u=polar(matrix(n))[0]
            eye=np.eye(n,dtype=complex)
            swap=np.eye(n*n).reshape(n,n,n,n).transpose(1,0,2,3).reshape(n*n,n*n)
            total=np.eye(nf*n*n,dtype=complex)
            e=np.eye(nf)
            for j in range(nf):
                k=(j+1)%nf
                c=np.outer(e[k],e[j])
                gen=np.kron(c,u)-np.kron(c.T,adj(u))
                step=exponential_antihermitian(gen*np.pi/2)
                undo=exponential_antihermitian((c.T-c)*np.pi/2)
                step=np.kron(np.kron(undo,eye)@step,eye)
                cs=np.eye(nf*n*n)+np.kron(np.outer(e[k],e[k]),swap-np.eye(n*n))
                total=cs@step@cs@total
            check(total,np.kron(e,np.kron(u,adj(u))))
    print("Two-copy unitary identity checked on all flag sectors in dimensions 2, 3 and 5.")


if __name__=="__main__":
    square_step()
    mirrored_copy()
