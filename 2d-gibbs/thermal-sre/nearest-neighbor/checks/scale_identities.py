"""Small deterministic matrix tests for Appendices E--G.

Run from the draft folder with python3 -B checks/scale_identities.py.
No resource asymptotics or physical input hypotheses are certified here.
"""
from itertools import product
from math import factorial, pi
import numpy as np

from identities import adj, check, matrix, mul, polar, kernel, vector


def hermitian(a):
    return (a+adj(a))/2


def positive_power(a, p):
    s, u = np.linalg.eigh(hermitian(a))
    if min(s) <= 0:
        raise ArithmeticError("Nonpositive density in test")
    return (u * s**p) @ adj(u)


def tensor(seq):
    a = np.array([[1.+0.j]])
    for b in seq:
        a = np.kron(a, b)
    return a


def exponential_antihermitian(a):
    check(a, -adj(a))
    eig, u = np.linalg.eigh(-1j*a)
    return (u*np.exp(1j*eig)) @ adj(u)


def letter(a, j, n):
    return tensor(a if k == j else np.eye(2) for k in range(n))


def code_moments():
    # Four uniform positions. C is the even parity code, D is 0000,1111.
    # The two message bits carry the external bit and a cold-site syndrome.
    enc = np.zeros((16,4),dtype=complex)
    for i, v in enumerate([0,3,5,6]):
        enc[[v,15-v],i] = 1/np.sqrt(2)
    check(adj(enc)@enc, np.eye(4))
    p = [.17, .25]
    cold = [np.diag([1-x,x]) for x in p]
    tau = tensor(cold+[np.eye(2)/2]*4)
    j = np.zeros((64,2),dtype=complex)
    for a,b in product(range(2), repeat=2):
        s = 2*a+b
        for label in range(2):
            j[s*16:(s+1)*16,label] = np.sqrt(cold[0][a,a]*cold[1][b,b])*enc[:,2*label+(a^b)]
    check(adj(j)@j,np.eye(2))
    for u,v in product(np.eye(2),repeat=2):
        unit = np.outer(u,v)
        for site in range(6):
            w = letter(unit, site, 6)
            check(adj(j)@w@j, np.trace(w@tau)*np.eye(2))
    # Phase twirl of the cold sites and uniform shift/phase of the four others.
    for col in j.T:
        joined = col.reshape(4,16)
        averaged = 0
        for a,b in product(range(16),repeat=2):
            order = np.arange(16)^a
            sign = np.array([(-1)**(int(b&i).bit_count()) for i in range(16)])
            v = joined[:,order]*sign
            averaged = averaged + np.einsum('ij,ik->ijk',v,v.conj())
        check(averaged/256, np.einsum('ijik->ijk',tau.reshape(4,16,4,16)))
    # Changed sites vary with the input label. All first-order terms of
    # the column Gram cancel if the one-site density is normalized.
    changes=[]
    for i in (3,5):
        sigma = np.eye(2)/2
        d = np.array([[0.,1.],[1.,0.]])
        d = positive_power(sigma+.025*d,.5) @ positive_power(sigma,-.5)-np.eye(2)
        changes.append(letter(d,i,6))
    a = np.column_stack([(np.eye(64)+changes[i])@j[:,i] for i in range(2)])
    gram = adj(a)@a-np.eye(2)
    check(np.diag(gram),np.zeros(2))
    check(gram[0,1],adj(j[:,0])@adj(changes[0])@changes[1]@j[:,1])
    if abs(gram[0,1])<1e-12:
        raise ArithmeticError("Expected a genuine two-site remainder.")
    print("All 24 single-site matrix units, hot Weyl twirl and label-dependent tilt checked.")


def lifted_columns():
    # Three old labels, each with a 6-dimensional uniform index.
    p=np.array([.01,.31,.68])
    data=np.kron(np.diag(p),np.eye(6)/6)
    j=np.zeros((18,2),dtype=complex)
    for i in range(3):
        for k in range(2):
            j[6*i+2*i+k,k]=np.sqrt(p[i])
    for i in range(3):
        a=np.kron(np.diag(np.eye(3)[i]),np.eye(6))
        check(adj(j)@a@j,np.trace(a@data)*np.eye(2))
    target=np.diag([.03,.27,.70])
    perturb=hermitian(matrix(3))
    perturb=perturb-np.trace(perturb)*np.eye(3)/3
    target=target+.0005*perturb
    sigma=np.diag([.03,.27,.70])
    s=positive_power(sigma,.5)
    si=positive_power(sigma,-.5)
    d=target@np.linalg.inv(sigma)-np.eye(3)
    check(d@sigma,sigma@adj(d))
    b=s@positive_power(si@target@si,.5)@si
    check(b@b,np.eye(3)+d)
    check(b@sigma@adj(b),target)
    series=np.eye(3)
    c=1.
    for k in range(1,16):
        c*= (1.5-k)/k
        series=series+c*np.linalg.matrix_power(d,k)
    check(series,b)
    if np.linalg.norm(d-adj(d))<1.e-6:
        raise ArithmeticError("The relative perturbation should not be Hermitian.")
    # Select a label-dependent left factor and twirl the old index.
    v=[]
    for lab in range(2):
        rel = 1+np.array([.02,-.01,.03])*(-1)**lab
        lifted = np.kron(np.diag(np.sqrt(rel)),np.eye(6))
        vl = lifted@j[:,lab]
        v.append(vl)
        avg=np.zeros((18,18),dtype=complex)
        for a,b0 in product(range(6),repeat=2):
            w = vl.reshape(3,6)[:,(np.arange(6)+a)%6]*np.exp(2j*pi*b0*np.arange(6)/6)
            avg += np.outer(w,w.conj())/36
        check(avg,np.kron(np.diag(p*rel),np.eye(6)/6))
    check(adj(v[0]) @ v[1],0.)
    print("Earlier label compression, output covariance and the nonsymmetric square root checked.")


def extension():
    n,k=17,4
    eye=np.eye(n)
    a=np.linalg.qr(matrix(n))[0][:,:k]
    z=np.linalg.qr((eye-a@adj(a))@matrix(n)[:,:2*k])[0]
    b=z[:,:k]
    c=z[:,k:2*k]
    def perturb(x):
        return polar(x+.01*matrix(n)[:,:k])[0]
    a,b=map(perturb,[a,b])
    def shift(x):
        return (eye-x@adj(x))@c@positive_power(np.eye(k)-adj(c)@x@adj(x)@c,-.5)
    ca,cb=map(shift,[a,b])
    d=cb@adj(ca)+(eye-cb@adj(cb))@(eye-ca@adj(ca))
    check(d-eye,(cb-ca)@adj(ca)-cb@adj(cb-ca)@(eye-ca@adj(ca)))
    u=polar(d)[0]
    check(u@ca,cb)
    def rotate(a,b):
        return exponential_antihermitian((b@adj(a)-a@adj(b))*(pi/2))
    v=rotate(cb,b)@u@rotate(a,ca)
    check(v@a,b)
    check(adj(v)@v,eye)
    print("Three-part extension through the spare subspace verified.")


def paired_sweeps():
    n=3
    eye=np.eye(n,dtype=complex)
    units = [np.outer(a,b) for a,b in product(np.eye(n),repeat=2) if not np.array_equal(a,b)]
    for i in range(n-1):
        a,b = np.eye(n)[i:i+2]
        units.append(np.outer(a+b,a-b))
    z=.08*matrix(n)
    c=np.trace(z)/n
    coefficients=np.linalg.lstsq(np.array(units).reshape(len(units),-1).T,(z-c*eye).ravel(),rcond=None)[0]
    summands=[a*y for a,y in zip(coefficients,units)]
    check(c*eye+sum(summands),z)
    for a in summands:
        check(a@a,np.zeros_like(a))
    def step(d):
        v=[eye+.5*d*m for m in summands]
        return np.exp(c*d)*mul(v+v[::-1],n)
    def sweep(h,inverse):
        times=list(1-np.exp(-h*np.arange(301)))+[1.]
        ds=np.diff(times)
        if inverse:
            ds=-ds[::-1]
        return mul([step(d) for d in ds],n)
    p=4
    hs=[.21*np.sin(pi*j/(2*p)) for j in range(1,2*p)]
    sweeps=mul([sweep(v,i%2) for i,v in enumerate(hs)],n)
    opposite=mul([sweep(v,(i+1)%2) for i,v in enumerate(hs)][::-1],n)
    check(sweeps@opposite,eye)
    true=sum(np.linalg.matrix_power(z,k)/factorial(k) for k in range(18))
    check(sweeps,true,2e-9)
    # Noncommuting polynomial factors and formal inversion. Variable is h^2.
    for p in range(2,9):
        base=[eye]+[matrix(n) for _ in range(1,p)]
        inv=[eye]
        for k in range(1,p):
            inv.append(-sum(base[j]@inv[k-j] for j in range(1,k+1)))
        out=[eye]+[0.*eye for _ in range(1,p)]
        for j in range(1,2*p):
            b=base if j%2 else inv
            r=np.sin(pi*j/(2*p))**2
            out=[sum(out[k-l]@b[l]*r**l for l in range(k+1)) for k in range(p)]
        for a in out[1:]:
            check(a,0.*eye,1e-10)
    print("Square-zero split, finite grid inverse and alternating coefficients through p=8 checked.")


def finite_defect():
    n=9
    I=np.eye(n)
    for m in range(1,9):
        a=.22*hermitian(matrix(n))
        p=sum(np.linalg.matrix_power(-1j*a,j)/factorial(j) for j in range(m+1))
        v=sum(np.linalg.matrix_power(a,j+k)*((-1j)**j*1j**k)/(factorial(j)*factorial(k))
              for j,k in product(range(m+1),repeat=2) if j+k>m)
        check(p@adj(p)-I,v)
        t=1.5*p-.5*p@adj(p)@p
        check(I-t@adj(t),v@v@(4*I-p@adj(p))/4)
        if np.linalg.norm(t,2)>1+1e-12:
            raise ArithmeticError("Cubic output is not a contraction.")
    print("Taylor cancellation and the exact defect of the cubic block checked for eight degrees.")


def direct_projection():
    n=10
    I=np.eye(n)
    for rank in range(n+1):
        p=I[:,:rank]
        q=I-p@adj(p)
        for trial in range(6):
            gates=[polar(matrix(n))[0]@(I-.004*hermitian(matrix(n)))/1.004 for _ in range(4)]
            t0=mul(gates,n)
            factors=[]
            unitaries=[]
            for i,g in enumerate(gates):
                e=I-g@adj(g)
                prefix=mul(gates[:i],n)
                factors.append(I-prefix@e@np.linalg.inv(prefix))
                u=adj(g)@positive_power(I-e,-.5)
                unitaries.append(u)
                check(u@positive_power(I-e,-.5),np.linalg.inv(g))
                check(u@adj(u),I)
            check(t0@adj(t0),mul(factors[::-1],n))
            t=t0@(I+.003*matrix(n))
            direct=I-adj(t)@q@np.linalg.inv(q@t@adj(t)@q+I-q)@q@t
            check(direct,kernel(np.linalg.solve(t,p)))
            r=q@(I-t@adj(t))@q
            series=sum(np.linalg.matrix_power(r,k) for k in range(14))
            check(direct,I-adj(t)@q@series@q@t)
            g=mul(unitaries[::-1],n)
            check(np.linalg.inv(t)@adj(g)@g,np.linalg.inv(t))
    print("Ordered defect product and full projection checked for 66 cases, including ranks 0 and 10.")


if __name__ == "__main__":
    for test in (code_moments, lifted_columns, extension, paired_sweeps, finite_defect, direct_projection):
        test()
