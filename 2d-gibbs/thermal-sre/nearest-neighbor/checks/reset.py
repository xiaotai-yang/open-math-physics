"""Checks for the local reset and for turning the resulting laws into a uniform digit."""
import numpy as np
from fractions import Fraction
from itertools import product
from identities import adj,check,matrix,vector,polar


def congruence(t,rho):
    return t@rho@adj(t)


def depolarize(rho,q):
    n=len(rho)//q
    return np.kron(np.eye(q)/q,np.trace(rho.reshape(q,n,q,n),axis1=0,axis2=2))


def verify_reset():
    # D acts on the first cell, G on its boundary and the neighboring cell.
    for q in (2,3):
        dims=[q,2,2]
        n=int(np.prod(dims))
        for _ in range(10):
            d0=np.kron(np.eye(2*q)+.55*matrix(2*q),np.eye(2))
            g0=np.kron(np.eye(q),np.eye(4)+.47*matrix(4))
            center=np.kron(np.eye(q),np.eye(4)+.11*matrix(4))
            h=polar(matrix(n))[0]@(np.eye(n)+.07*matrix(n))
            v=g0@d0@center
            rho=congruence(v,np.eye(n))
            d=g0@d0@np.linalg.inv(g0)
            fixed=lambda x:congruence(d,depolarize(congruence(np.linalg.inv(d),x),q))
            check(fixed(rho),rho)
            f=np.linalg.solve(h,d)
            finv=np.linalg.inv(f)
            word=np.eye(n,dtype=complex)[:,0]
            phi=finv@word
            branches=phi.reshape(q,n//q)
            ev,unitary=np.linalg.eigh(branches@adj(branches))
            fourier=np.exp(2j*np.pi*np.outer(np.arange(q),np.arange(q))/q)/np.sqrt(q)
            basis=unitary@fourier
            norms=[]
            output=np.zeros_like(rho)
            for k in range(q):
                phi_k=adj(basis[:,k])@branches
                norms.append(np.linalg.norm(phi_k))
                j=f@np.kron(np.eye(q),phi_k[:,None])
                u,s,vh=np.linalg.svd(j,full_matrices=False)
                probabilities=s**2/np.sum(s**2)
                if min(probabilities)<1/(q*np.linalg.cond(f)**2)-1e-13:
                    raise ArithmeticError("Local spectrum lower bound failed.")
                for a in range(q):
                    y=f@np.kron(np.outer(adj(vh)[:,a],basis[:,k].conj()),np.eye(n//q))@finv@word
                    check(y/s[a],u[:,a])
                output+=j@adj(j)/q
            check(np.array(norms),np.ones(q)*np.linalg.norm(phi)/np.sqrt(q))
            check(congruence(h,output),fixed(congruence(h,np.outer(word,word.conj()))))
    print("Local reset, equal-norm branches, spectrum bound and singular columns checked in 20 cases.")


def uniform_digit():
    # Exact finite decomposition via a greedy choice of q occupied words.
    for q,p in [(2,[Fraction(2,3),Fraction(1,3)]),
                (3,[Fraction(1,2),Fraction(1,3),Fraction(1,6)])]:
        law=[a*b for a,b in product(p,repeat=2)]
        residual=law.copy()
        out=[Fraction(0) for _ in law]
        total=0
        while sum(residual)>0:
            mass=sum(residual)
            ordered=sorted(range(len(law)),key=residual.__getitem__,reverse=True)
            group=ordered[:q]
            # Weight t maintains cap (mass-t)/q for every untouched atom.
            t=min(q*min(residual[j] for j in group),mass-q*residual[ordered[q]])
            if t<=0:
                # More than q maximizers can occur below the cap, but none at the cap.
                raise ArithmeticError("Uniform-digit decomposition stalled.")
            for j in group:
                out[j]+=t/q
                residual[j]-=t/q
            total+=t
            if max(residual)>sum(residual)/q or min(residual)<0:
                raise ArithmeticError("Remaining law violates the uniform cap.")
        if out!=law or total!=1:
            raise ArithmeticError("Uniform digit has the wrong marginal.")
    print("Exact uniform-digit decompositions checked for two independent binary and ternary laws.")


if __name__=="__main__":
    verify_reset()
    uniform_digit()
