"""Arb enclosures of the postselection probability for an open chain.
Run with python-flint 0.9.0. All final quantities are recomputed for fixed
mode vectors using ball arithmetic. The power method only chooses test vectors.
"""
import sys
from flint import arb,arb_mat,ctx
ctx.threads=2

def col(a):
    return arb_mat(len(a),1,a)

def test(t,m,gap,steps=35,precision=None):
    n=2*m+gap
    assert n%2==0
    ctx.prec=precision or 4*t+240
    pi=arb.pi()
    w=[pi*j/(n+1) for j in range(1,n+1)]
    occ=[1/(1+(a.cos()*t).exp()) for a in w]
    sinpi=[(pi*i/(n+1)).sin() for i in range(2*n+2)]
    # U = left m rows of the normalized sine matrix. Bell partner on reversed right.
    U=arb_mat(m,n,[sinpi[(i*j)%(2*n+2)] for i in range(1,m+1) for j in range(1,n+1)])
    UD=arb_mat(m,n,[U[i,j]*occ[j] for i in range(m) for j in range(n)])
    V=arb_mat(m,n,[U[i,j]*(-1)**(i+j) for i in range(m) for j in range(n)])
    D=(UD*U.transpose())*2/(n+1)
    R=(UD*V.transpose())*2/(n+1)
    check=(UD*V.transpose()-V*UD.transpose())
    assert all(a.contains(0) for a in check)
    # Ignore radii when choosing f. The check uses the same f in all quantities.
    T=D.mid().solve(R.mid()).mid()
    f=col([0]*(m-1)+[1])
    for _ in range(steps):
        f=(T*f).mid()
        f=(f/((f.transpose()*f)[0,0].sqrt())).mid()
    den=(f.transpose()*f)[0,0]
    p=(f.transpose()*D*f)[0,0]/den
    z=(f.transpose()*R*f)[0,0]/den
    r=(f.transpose()*(V*arb_mat(m,n,[V[i,j]*occ[j] for i in range(m) for j in range(n)]).transpose())*f)[0,0]*2/(n+1)/den
    assert (r+p-1).contains(0)
    # By reflection and sublattice symmetry, r = 1-p (used to avoid cancellation).
    d=z*z
    u=(p*(1-p)-d)**2
    pr=4*u+2*d
    fid=(u+2*d)/pr
    assert pr>0 and u>0 and 0<fid<1
    return [t,m,gap,round((gap+1)/t,3),abs(z)/p,p,pr,fid]
if __name__=='__main__':
    print('t, width, gap, r/t, |z|/p, p, success probability, Bell fidelity',flush=True)
    for t,m,gap in [(12,12,2),(24,24,4),(40,48,8),(64,72,20),(96,100,36),(160,128,66)]:
        x=test(t,m,gap)
        print(*[a.str(10) if hasattr(a,'str') else a for a in x], flush=True)
