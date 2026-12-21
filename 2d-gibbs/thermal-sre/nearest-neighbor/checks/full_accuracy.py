"""Checks for the label-based workspace and polynomial with a rank-one term."""
from itertools import product
import numpy as np

from identities import adj, check, matrix, vector
from scale_identities import tensor, hermitian
from circuit_cost import matrix_exp


def projector(v):
    return np.outer(v, v.conj())


def one_site(g, i, n):
    return tensor(g if j == i else np.eye(2) for j in range(n))


def prefix():
    n=5
    size=2**n
    identity=np.eye(size)
    tests=[one_site(np.diag([1.,0.]),j,n) for j in range(n)]
    for trial in range(8):
        sites=(0,2,1,3,0,2)
        gates=[np.kron(np.eye(2**j),
                       np.kron(np.eye(4)+.017*matrix(4),np.eye(2**(n-j-2))))
               for j in sites]
        t=identity
        for g in gates:
            t=g@t
        u=np.linalg.solve(t,identity[:,0])
        u=u/np.linalg.norm(u)
        order=np.roll(np.arange(n),trial%n)
        p=identity
        b=np.zeros_like(t)
        for i in order:
            support={int(i)}
            cone=identity
            for k in range(len(sites)-1,-1,-1):
                gate_set={sites[k],sites[k]+1}
                if gate_set & support:
                    cone=cone@gates[k]
                    support |= gate_set
            q=identity-tests[i]
            row=q@cone
            check(row@u,np.zeros(size))
            b-=p@(row-q)
            p=p@tests[i]
        check((identity-b)@u,p@u)
        for r in (1,2,3,7):
            f=sum(np.linalg.matrix_power(b,j)@p for j in range(r))
            tail=np.linalg.matrix_power(b,r)
            check((f+tail)@u,u)
            # A different tail which agrees on u but changes every other column.
            noisy=(identity-projector(u))@matrix(size)@(identity-projector(u))
            corrected=f+tail+noisy*np.linalg.norm(tail,2)
            check(corrected@u,u)
            result=np.linalg.matrix_power(corrected,12)@identity[:,0]
            check(projector(result/np.linalg.norm(result)),projector(u),2e-10)
    print("First-violation equations and 32 powers with an altered complementary action checked.")


def measurement():
    # Three overlapping noncommuting traceless terms on a four-site line.
    x=np.array([[0.,1.],[1.,0.]])
    z=np.diag([1.,-1.])
    i=np.eye(2)
    terms=[tensor([x,x,i,i]),tensor([i,z,z,i]),tensor([i,i,x,x])]
    coeff=np.array([.7,-.8,.55])
    k=sum(a*q for a,q in zip(coeff,terms))
    ident=np.eye(16)
    keep=[]
    for choices in product((0,1),repeat=3):
        keep.append([j for j in range(3) if choices[j] and
                     all(not choices[l] for l in range(3) if abs(l-j)==1)])
    rates=np.array([sum(j in u for u in keep)/len(keep) for j in range(3)])
    c=.04
    marginals=[]
    prop=[]
    for j,(a,b) in enumerate(zip(coeff,terms)):
        u=.5*ident-c*a*b/rates[j]
        if min(np.linalg.eigvalsh(u))<0 or max(np.linalg.eigvalsh(u))>1:
            raise ArithmeticError("Invalid mean projection.")
        check(np.trace(u),8.)
        marginals.append(u)
        # For a Pauli word this comes from a mixture of its two rank-eight
        # spectral projections. The remaining sites have fair output letters.
        p=.5-c*a/rates[j]
        check(u,p*(ident+b)/2+(1-p)*(ident-b)/2)
        prop.append(p)
    avg=sum(sum([marginals[j]-.5*ident for j in u],start=np.zeros_like(ident))
            for u in keep)/len(keep)
    check(avg,-c*k)
    for t in (.003,.02,.15):
        mgf=np.zeros_like(k)
        for u in keep:
            for signs in product((1,-1),repeat=len(u)):
                prob=np.prod([prop[j] if s==1 else 1-prop[j] for j,s in zip(u,signs)])
                centered=sum([s*terms[j]/2 for j,s in zip(u,signs)],start=np.zeros_like(k))
                mgf+=prob*np.cosh(t/2)**(4-len(u))*matrix_exp(-t*centered)/len(keep)
        a=matrix_exp(-t*c*k/2)
        bound=np.log(max(np.linalg.eigvalsh(hermitian(a@mgf@a))))/(4*t*t)
        if bound>1 or bound<0:
            raise ArithmeticError("Unexpected sample congruence cost.")
    print("Random disjoint energy measurement, its linear term and three exponential moments checked.")


def schatten_split():
    # A and B have different dimensions. Crossings fail to commute with either bulk.
    for a,b in ((2,3),(4,3),(2,5)):
        ka=np.kron(hermitian(matrix(a)),np.eye(b))
        kb=np.kron(np.eye(a),hermitian(matrix(b)))
        both=ka+kb
        k=both+.3*hermitian(matrix(a*b))
        for z in (.03,.17,.5,.73):
            c=matrix_exp(-z*k/2)@matrix_exp(z*both/2)
            left=matrix_exp(-k/2)@matrix_exp(z*ka/2)
            right=matrix_exp(-(1-z)*k/2)@c@matrix_exp(-z*kb/2)
            check(left,right)
            bound=np.linalg.norm(c,2)**2*np.trace(matrix_exp(-k)).real**(1-z)*np.trace(matrix_exp(-kb)).real**z
            if np.linalg.norm(left)**2>bound+1e-10:
                raise ArithmeticError("Schatten bound failed.")
    print("Energy tilt factor order and the Schatten bound checked on 12 noncommuting examples.")


if __name__=="__main__":
    for f in (prefix,measurement,schatten_split):
        f()
