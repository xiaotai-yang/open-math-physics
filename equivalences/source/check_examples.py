"""Reproducible finite checks for the quantum Gibbs sampling notes.

Use Python 3.10+ with NumPy and SciPy. These tests check identities and
small configurations. They give no asymptotic error, mixing or gap bounds.
"""
import collections
import itertools
from functools import reduce
import operator
import numpy as np
from scipy.linalg import eigh
from scipy.special import ndtr


def check(name, value, tol=1e-10):
    assert abs(value) < tol, (name, value, tol)
    print(f"{name:<68s}  {abs(value):.3e}")

def rank(rows):
    basis = {}
    for r in rows:
        while r:
            i = r.bit_length() - 1
            if i not in basis:
                basis[i] = r
                break
            r ^= basis[i]
    return len(basis)

def linear_solution(eqs):
    basis = {}
    for row, bit in eqs:
        while row:
            i = row.bit_length()-1
            if i not in basis:
                basis[i] = (row,bit)
                break
            row ^= basis[i][0]
            bit ^= basis[i][1]
        if not row and bit:
            return None
    solution = 0
    for i,(row,bit) in sorted(basis.items()):
        if (row & solution).bit_count()%2 != bit:
            solution ^= 1<<i
    return solution

def geometry_check():
    # Independent cubical coboundary matrices, fixed faces deleted.
    def add(v,i): return tuple(x + (j==i) for j,x in enumerate(v))
    total = 0
    for dims in itertools.product(range(1,5),repeat=3):
        for fix in [set(),{0},{0,dims[2]}]:
            def cells(axes):
                return itertools.product(*(range(n+(i not in axes)) for i,n in enumerate(dims)))
            edges = [(v,i) for i in range(3) for v in cells([i]) if i==2 or v[2] not in fix]
            faces = [(v,i,j) for i in range(3) for j in range(i+1,3) for v in cells([i,j])
                     if j==2 or v[2] not in fix]
            E = {e:1<<i for i,e in enumerate(edges)}
            P = {f:1<<i for i,f in enumerate(faces)}
            def e(v,i):return E.get((v,i),0)
            def p(v,i,j):return P.get((v,i,j),0)
            d1 = [e(v,i)^e(v,j)^e(add(v,i),j)^e(add(v,j),i) for v,i,j in faces]
            d2 = [reduce(operator.xor,[p(v,i,j)^p(add(v,3-i-j),i,j)
                                      for i,j in [(0,1),(0,2),(1,2)]]) for v in cells([0,1,2])]
            # d2 d1=0 and Im(d1)=ker(d2)
            for row in d2:
                assert not reduce(operator.xor,(r for k,r in enumerate(d1) if (row>>k)&1),0)
            assert rank(d2)+rank(d1)==len(P)
            # Kernel count for vertex gradients and the hidden bit
            vfree = len([v for v in cells([]) if v[2] not in fix])
            assert len(E)-rank(d1)==vfree-(not fix)+(len(fix)==2)
            if not fix:
                a, b = dims[0]//2, dims[1]//2
                b_col = linear_solution([(r,int(i==0 and j==1 and v[0]==a and v[1]==b))
                                         for r,(v,i,j) in zip(d1,faces)])
                assert b_col is not None
                for z in range(dims[2]+1):
                    loop = 0
                    for u in range(dims[0]):
                        loop ^= e((u,0,z),0)^e((u,dims[1],z),0)
                    for u in range(dims[1]):
                        loop ^= e((0,u,z),1)^e((dims[0],u,z),1)
                    assert (loop & b_col).bit_count()%2 == 1
            if len(fix)==2:
                vpaths = [sum(e((x,y,z),2) for z in range(dims[2]))
                          for x in [0,dims[0]] for y in [0,dims[1]]]
                assert rank(d1+[vpaths[0]])==rank(d1)+1
                assert all(rank(d1+[vpaths[0]^l])==rank(d1) for l in vpaths)
            total += 1
    print(f"Gauge ranks, gradients, flux columns and fixed-face paths        {total:8d} boxes")

def sheet_check():
    # One 2 x 2 plaquette and a private spin on each edge.
    v = np.asarray(list(itertools.product([1.,-1.],repeat=8)))
    ij = [(0,1),(0,2),(1,3),(2,3)]
    def D(v,J):
        K=np.arccosh(np.exp(2*J))/2
        return -sum(J*v[:,i]*v[:,j]+K*v[:,4+k]*(v[:,i]-v[:,j])
                    for k,(i,j) in enumerate(ij))
    for J in [0.2,1.3,10]:
        h=D(v,J); wt=np.exp(-h-h.max());wt/=wt.sum()
        check(f"Decorated square primary law at J={J}",np.max(abs(wt.reshape(-1,16).sum(1)-1/16)))
    # The filtered rate is a Gaussian integral evaluated by completing the square.
    def rate(x):
        return 2*(ndtr(-x-0.5)+np.exp(-x)*ndtr(x-0.5))
    h=D(v,0.45)
    q=np.zeros((256,256))
    for i in range(8):
        j=np.arange(256)^(1<<i)
        q[np.arange(256),j]=rate(h[j]-h)
    q-=np.diag(q.sum(1))
    wt=np.exp(-h);wt/=wt.sum()
    check("Diagonal CKG detailed balance",np.max(abs(wt[:,None]*q-q.T*wt)))
    check("Row sum",np.max(abs(q.sum(1))))
    ev=eigh((-np.sqrt(wt)[:,None]*q)/np.sqrt(wt),eigvals_only=True)
    check("Trivial eigenvalue",ev[0])
    assert ev[1] > 0
    print(f"Example diagonal gap for J=0.45 (one finite square only)               {ev[1]:.6f}")

def transverse_sheet_check():
    # Assemble the CKG parent independently in the energy basis on a 2 x 2 cut.
    n=4
    dim=1<<n
    idx=np.arange(dim)
    eye=np.eye(dim)
    z=[np.diag(1.-2*((idx>>a)&1)) for a in range(n)]
    x=[eye[idx^(1<<a)] for a in range(n)]
    bonds=[(0,1),(0,2),(1,3),(2,3)]
    d=-.78*sum(z[i]@z[j] for i,j in bonds)-.22*sum(x)
    m=sum(z)
    assert np.linalg.norm(m@d-d@m)>.1
    e,u=eigh(d)
    p=np.exp(-e)
    p/=p.sum()
    m=u.T@m@u
    psi=np.diag(np.sqrt(p)).ravel()
    y=(m@np.diag(np.sqrt(p))).ravel()
    check("Transverse sheet, centered magnetization",np.vdot(psi,y))
    var=np.vdot(y,y).real
    nu=e[:,None]-e[None,:]
    a,b=nu[:,:,None,None],nu[None,None,:,:]
    middle=(a+b)/2
    kernel=np.exp(-(a-b)**2/8)*(ndtr(-.5-middle)+np.exp(-middle)*ndtr(middle-.5))
    w=.5*kernel/np.cosh((a-b)/4)
    gain=kernel*np.exp(middle/2)
    parent=np.zeros((dim*dim,)*2,complex)
    for seed in x+z+[1j*xx@zz for xx,zz in zip(x,z)]:
        v=u.T@seed@u
        drift=np.einsum("ijil,ij,il->jl",w,v.conj(),v)
        jump=np.einsum("ijkl,ij,kl->jlik",gain,v.conj(),v).reshape(dim*dim,dim*dim)
        term=np.kron(drift,eye)+np.kron(eye,drift.T)-jump
        parent+=term
        assert np.linalg.norm(term@psi)<1.e-10
    check("Transverse sheet, Hermitian parent",np.linalg.norm(parent-parent.conj().T))
    check("Transverse sheet, stationary vector",np.linalg.norm(parent@psi))
    left=np.kron(m,eye)
    current=parent@left-left@parent
    energy=np.vdot(y,parent@y).real
    check("Magnetization double commutator",2*energy-np.vdot(psi,(left@current-current@left)@psi))
    gap=eigh(parent,eigvals_only=True)[1]
    assert 0 < gap <= energy/var+1.e-10
    print(f"Transverse sheet, one finite gap and its variational upper bound   {gap:.6f} <= {energy/var:.6f}")
    # The susceptibility is the logarithmic-mean quadratic form.
    diff=p[:,None]-p[None,:]
    mean=np.divide(-diff,nu,out=np.broadcast_to(p[:,None],nu.shape).copy(),where=abs(nu)>1.e-9)
    susceptibility=np.sum(mean*np.abs(m)**2)
    comm=np.sum((p[None,:]-p[:,None])*nu*np.abs(m)**2)
    assert -1e-9 <= var-susceptibility <= .5*comm+1e-9
    print(f"Transverse sheet, variance minus susceptibility                     {var-susceptibility:.6f}")

def transverse_parity_check():
    # Two plaquettes with a common edge and one redundant parity equation.
    # Check that the diagonal correction g(F) depends only on the syndrome,
    # even across different target vectors and their affine sectors.
    n=7
    support=[0b0001111,0b1111000]
    support.append(support[0]^support[1])
    idx=np.arange(1<<n)
    labels=np.array([sum((((int(i)&mask).bit_count()&1)<<k)
                         for k,mask in enumerate(support)) for i in idx])
    eye=np.eye(1<<n)
    flips=sum(eye[idx^(1<<a)] for a in range(n))
    all_logs=collections.defaultdict(list)
    matrices=[]
    for target in range(8):
        f=labels^target
        en=np.array([1.5*int(t).bit_count() for t in f])
        h=np.diag(en)-.12*flips
        assert np.linalg.norm(np.diag(en)@flips-flips@np.diag(en))>0
        e,u=eigh(h)
        thermal=(u*np.exp(-e))@u.T
        matrices.append(thermal)
        for synd,logg in zip(f,np.log(np.diag(thermal))+en):
            all_logs[synd].append(logg)
    check("Transverse parity, common correction on each formal syndrome",
          max(np.ptp(v) for v in all_logs.values()))
    for j in (1,8,32):
        perm=idx^j
        check(f"Transverse parity, conjugacy for spin-flip mask {j}",
              np.max(abs(matrices[0][np.ix_(perm,perm)]-matrices[labels[j]])))

def field_check():
    xs=np.array([1.,-1.])
    emax=0.
    for t in np.linspace(0,10,31):
        u=np.arccosh(np.exp(t))
        E=(1-xs[:,None])*(t-u*xs)/2
        emax=max(emax,np.max(np.abs(np.exp(-E).sum(1)-2)))
    check("Terminal field cancellation, 31 values",emax)

def merge_check():
    # Every legal merge sequence has exactly the same terminal partition.
    points=[(x,0) for x in [0,1,3,4,7,11,12,16,17]]
    def dist(i,j):
        return max(abs(x-y) for x,y in zip(points[i],points[j]))
    def length(P):
        return 1+max(dist(i,j) for i in P for j in P)
    from functools import lru_cache
    @lru_cache(None)
    def outcomes(parts):
        res=set()
        for n,P in enumerate(parts):
            for m in range(n):
                Q=parts[m]
                if min(dist(i,j) for i in P for j in Q)<=min(length(P),length(Q)):
                    nxt=[R for R in parts if R!=P and R!=Q]+[tuple(sorted(P+Q))]
                    res.update(outcomes(tuple(sorted(nxt))))
        return res or {parts}
    for k in range(1,1<<len(points)):
        assert len(outcomes(tuple((i,) for i in range(len(points)) if k>>i&1)))==1
    print(f"Agglomeration, all merge orders over nine indexed positions     {2**len(points)-1:8d} subsets")

def checks_of_privacy():
    # A small test circuit over F_2. Choose two positions to observe
    # at arbitrary split, accumulator or result wires in the addition test.
    # Logical inputs are not individual wires in this test.
    s=4; p=4
    equations=[]
    def bit(a,h): return 1<<(a*p+h)
    def xor(bits): return reduce(operator.xor,bits,0)
    # Two high-valued logical rows with s shares per row.
    A=[xor(bit(a,h) for h in range(p)) for a in range(2*s)]
    bucket=[xor(bit(a,h) for a in range(2*s)) for h in range(p)]
    equations.extend([(xor(A[:s]),1),(xor(A[s:]),1),(xor(bucket),0)])
    wires=set(A+bucket)
    for a in range(2*s):
        wires.update(bit(a,h) for h in range(p))
        wires.update(xor(bit(a,h) for h in range(t)) for t in range(1,p+1))
    for h in range(p):
        wires.update(xor(bit(a,h) for a in range(t)) for t in range(1,2*s+1))
        wires.add(xor(bucket[:h+1]))
    nw=0
    for u,v in itertools.combinations(wires,2):
        assert linear_solution(equations+[(u,0),(v,0)]) is not None
        nw+=1
    print(f"Two prescribed wires can be zero in a small parity test         {nw:8d} pairs")
    # Decoding of the linear terminal relation and the released-guard variant.
    count=0
    for b in range(3,9):
        edges=list(itertools.combinations(range(b),2))
        for rows in itertools.product([0,1],repeat=b):
            bad=sum(rows[i]!=rows[j] for i,j in edges)
            if bad<=1:
                assert len(set(rows))==1
            # one independent released guard per test
            g=[rows[i]^rows[j] for i,j in edges]
            assert all((rows[i]^rows[j]^t)==0 for t,(i,j) in zip(g,edges))
            count+=1
    print(f"Pairwise row tests and released guard corrections                {count:8d} words")

def seam_check():
    # Superset of unclean seams on a 7 x 8 parent grid. Each transverse
    # cut can hit the odd seams, the even ones, or neither. A thin strip
    # suppresses all transverse ports and keeps its inward contact.
    n,m=7,8
    worst=0
    for L,R,B,T in itertools.product([-1,0,1,2],repeat=4):
        g=collections.defaultdict(set)
        def link(a,b):
            g[a].add(b);g[b].add(a)
        for i,j in itertools.product(range(n),range(m)):
            if i+1<n and not ((j==0 and B==2) or (j==m-1 and T==2)):
                if ((i==0 and L==2) or (i==n-2 and R==2)
                    or (j==0 and B==i%2) or (j==m-1 and T==i%2)):
                    link((i,j),(i+1,j))
            if j+1<m and not ((i==0 and L==2) or (i==n-1 and R==2)):
                if ((j==0 and B==2) or (j==m-2 and T==2)
                    or (i==0 and L==j%2) or (i==n-1 and R==j%2)):
                    link((i,j),(i,j+1))
        for a in list(g):
            d={a};todo=[a]
            while todo:
                for b in g[todo.pop()]-d:
                    d.add(b);todo.append(b)
            worst=max(worst,len(d))
    assert worst<=6
    print(f"Unclean seams, 256 clipped edge types, largest component          {worst:8d} parents")

if __name__=="__main__":
    geometry_check()
    sheet_check()
    transverse_sheet_check()
    transverse_parity_check()
    field_check()
    merge_check()
    checks_of_privacy()
    seam_check()

