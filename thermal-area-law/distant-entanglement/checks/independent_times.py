"""Finite identities used in independent-time interpolation.
All random tests are reproducible. No numerical check certifies the asymptotic estimates.
"""
from itertools import product
import numpy as np
rng=np.random.default_rng(430120)
def random_matrix(n):
    return rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
def herm(n):
    U=random_matrix(n); return (U+U.conj().T)/(2*np.sqrt(n))
def expo(H,x=1):
    w,v=np.linalg.eigh(H)
    return (v*np.exp(x*w))@v.conj().T
def check(x,y,err=1e-8):
    np.testing.assert_allclose(x,y,atol=err,rtol=err)
def kron(*A):
    out=np.array([[1.]])
    for x in A: out=np.kron(out,x)
    return out
def power(rho,x):
    w,v=np.linalg.eigh(rho)
    return (v*np.exp(x*np.log(w)))@v.conj().T
def rotate(rho,A,t):
    return power(rho,-1j*t) @ A @ power(rho,1j*t)

def time_formula(rho, acts, S, signs,t):
    left=right=np.eye(len(rho))
    for i,(s,ti) in enumerate(zip(signs,t)):
        O=rotate(rho,acts[i],ti)
        if s==1:left=left@O
        else:right=O@right
    return left,right,np.trace(rho@left@S@right)
def pt(a,dims,mask):
    q=len(dims); o=np.arange(2*q)
    for i in mask:o[i],o[q+i]=o[q+i],o[i]
    return a.reshape((*dims,*dims)).transpose(*o).reshape(a.shape)

maxerr=0.
for k in range(35):
    H=herm(8); b=.7
    rho=expo(H,-b);rho/=np.trace(rho)
    test=[random_matrix(2) for _ in range(3)]
    I=np.eye(2)
    X=[kron(test[0].T,I,I),kron(I,test[1].T,I)]
    S=kron(I,I,test[2])
    for s in product((1,-1),repeat=2):
        signs=np.array(s)
        _,_,f=time_formula(rho,X,S,s,[0,0])
        check(f,np.trace(rho@pt(kron(*test),(2,2,2),[0,1])))
        t=rng.normal(size=2)
        for x in [.0,.15,.5]:
            y=rng.uniform(-.4,.4)
            val=time_formula(rho,X,S,s,t-1j*signs*(x+1j*y))[-1]
            P,N,_=time_formula(rho,X,S,s,t+signs*y)
            ref=np.trace(power(rho,1-2*x)@P@power(rho,x)@S@power(rho,x)@N)
            check(val,ref)
            if x==.5:
                w=power(rho,.5).ravel()
                check(val,np.vdot(w,np.kron(S,(N@P).T)@w))
            maxerr=max(maxerr,abs(val-ref))
    # The local time shift, with H0=H_I + H_Ic.
    hi=kron(herm(2),I,I); he=kron(I,herm(4)); h0=hi+he
    s=rng.uniform(-.2,.2); u=.17
    E=expo(hi,-s); Ei=expo(hi,s)
    B=Ei@expo(H,-s)@expo(he,s)
    Bi=expo(he,-s)@expo(H,s)@E
    check(rotate(rho,X[0],u+1j*s/b), E@B@expo(he,-s)@rotate(rho,X[0],u)@expo(he,s)@Bi@Ei)
    D=expo(H,b)@expo(h0,-b)@Ei@expo(h0,b)@expo(H,-b)@E
    check(Ei@rho@E,rho@D)
print('420 independent-time continuations, 140 zero-time and 140 mirror contractions passed.')
print('Maximum complex continuation residual',maxerr)
print('35 small imaginary displacements and boundary ratio identities passed.')

# Paired normal derivative vs. integration-by-parts formula at high even p.
t,weights=np.polynomial.legendre.leggauss(160)
for _ in range(45):
    p=int(rng.choice([4,6,10,16]))
    coeff=rng.normal(size=6)+1j*rng.normal(size=6)
    delta=1e-3*(rng.normal(size=6)+1j*rng.normal(size=6))
    def vals(c):
        return (1-t*t)*np.polyval(c,t),(1-t*t)*np.polyval(np.polyder(c),t)-2*t*np.polyval(c,t)
    g,gp=vals(coeff); f,fp=vals(coeff+delta)
    def B(x): return np.conj(x)*np.abs(x)**(p-2)
    dBf=np.conj(fp)*np.abs(f)**(p-2)+(p-2)*np.conj(f)*np.abs(f)**(p-4)*np.real(np.conj(f)*fp)
    lhs=np.sum(weights*(B(g)*gp-B(f)*fp)); rhs=np.sum(weights*((B(g)-B(f))*gp-dBf*(g-f)))
    check(lhs,rhs,2e-7)
print('45 paired normal-derivative integrals passed.')

# Compare a word after the center removal to its direct noncommuting product.
def direct(letters,center):
    ans=np.eye(len(center))
    for i in letters: ans=ans@i
    return ans@center
def move_to_center(prefix,moving,tail,center):
    if not tail: return direct(prefix,moving@center)
    nextword,remaining=tail[0],tail[1:]
    return move_to_center(prefix+[nextword],moving,remaining,center)+move_to_center(prefix,moving@nextword-nextword@moving,remaining,center)
for n in range(2,10):
    ops=[random_matrix(5)/3 for _ in range(n)]; center=random_matrix(5)
    for i in range(n):check(move_to_center(ops[:i],ops[i],ops[i+1:],center),direct(ops,center))
print('44 noncommuting recursions for moving a word to the center passed.')
