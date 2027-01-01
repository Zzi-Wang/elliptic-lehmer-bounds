"""Exact algebraic stress checks on projected-equation bookkeeping.
Finite-field and integer matrix identities here are not arithmetic-geometry proofs.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, lcm
from random import Random
from pathlib import Path
from hashlib import sha256

random=Random(314159265)

def require(t,m):
    if not t:
        raise ArithmeticError(m)

def det(M):
    """Bareiss, with row pivoting, for integer matrices only."""
    M=[list(r) for r in M]
    n=len(M)
    if not n: return 1
    den=sgn=1
    for i in range(n-1):
        if not M[i][i]:
            j=next((j for j in range(i+1,n) if M[j][i]),None)
            if j is None: return 0
            M[i],M[j]=M[j],M[i]
            sgn=-sgn
        pivot=M[i][i]
        for a in range(i+1,n):
            for b in range(i+1,n):
                num=M[a][b]*pivot-M[a][i]*M[i][b]
                require(num%den==0,"nonintegral elimination")
                M[a][b]=num//den
        den=pivot
    return sgn*M[-1][-1]

def matmul(A,B):
    cols=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in A]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def check_frames():
    tot=0
    max_index=0
    for b in range(1,9):
        for k in range(1,b+1):
            for _ in range(24):
                while True:
                    U=[[random.randrange(-8,9) for j in range(b)] for i in range(k)]
                    def minor(J):
                        return [[row[j] for j in J] for row in U]
                    piv=max(combinations(range(b),k),key=lambda J: abs(det(minor(J))))
                    U0=minor(piv)
                    h=det(U0)
                    if h: break
                order=list(piv)+[j for j in range(b) if j not in piv]
                # Cramer's rule U0^{-1} U.
                T=eye(b)
                for j in range(k,b):
                    for i in range(k):
                        J=list(piv)
                        J[i]=order[j]
                        T[i][j]=Q(det(minor(J)),h)
                require(matmul(U0,T[:k])==minor(order),"exact row representation")
                require(max(abs(v) for row in T for v in row)<=1,"maximal minor failed")
                m=lcm(*(v.denominator for row in T for v in row))
                F=[[int(m*(2*int(i==j)-T[i][j])) for j in range(b)] for i in range(b)]
                require(matmul(T,F)==[[m*v for v in row] for row in eye(b)],"cover pullback")
                require(det(F)==m**b,"degree of torus cover")
                max_index=max(max_index,m)
                tot+=1
    print(f"pivot frames        {tot} matrices in dimensions 1..8, max clearing integer {max_index}")

def projections():
    count=0
    for n in range(2,45):
        for h in range(n):
            for d in range(h+1,n):
                # Relative ambient ratio after contracting h full directions.
                f=Q(factorial(n-h)*factorial(d),factorial(n)*factorial(d-h))
                require(f*n**(n-d)>=1,"bad factorial quotient")
                m=1+((h+3*d+5*n)%7)
                r=d
                # E_i/X on the quotient and on the full preimage.
                den=Q(factorial(r),factorial(r-h))*m**h
                num=Q(factorial(r-1),factorial(r-h-1))*m**h
                require(num/den==Q(r-h,r),"directional norm scaling")
                count+=1
    print(f"degree projection   {count} factorial and directional-norm comparisons")

def newton():
    # The norm of a two-variable Laurent polynomial under a monomial isogeny.
    # All examples have cyclic determinants dividing 120. Work mod 241 so
    # all kernel characters appear in the finite field. Pull the norm back.
    prime=241
    primitive=next(u for u in range(2,prime) if all(pow(u,240//j,prime)!=1 for j in (2,3,5)))
    cases=[
        [(0,0),(3,0),(0,2),(1,1)],
        [(0,0),(2,0),(0,2),(2,2),(1,1)],
        [(0,0),(1,3),(3,1),(1,1)],
        [(0,0),(2,1),(1,3),(1,2)],
        [(0,0),(1,2),(4,0),(2,1)],
        [(0,0),(3,2),(0,4),(1,1)]
    ]
    count=0
    for A in cases:
        diff=[(x-y,z-t) for (x,z),(y,t) in product(A,A)]
        mat=max(combinations(diff,2),key=lambda rows:abs(det(rows)))
        index=abs(det(mat))
        require(index>1 and 240%index==0, "bad test determinant")
        zeta=pow(primitive,240//index,prime)
        ker=[(x,y) for x,y in product(range(index),repeat=2)
             if all((a*x+b*y)%index==0 for a,b in mat)]
        require(len(ker)==index, "kernel size")
        for _ in range(5):
            coeff=[random.randrange(1,prime) for pt in A]
            f={(0,0):1}
            for x,y in ker:
                g={}
                for (i,j),c in f.items():
                    for (u,v),a in zip(A,coeff):
                        key=(i+u,j+v)
                        g[key]=(g.get(key,0)+c*a*pow(zeta,(u*x+v*y)%index,prime))%prime
                f={k:v for k,v in g.items() if v}
            def rowcoords(z):
                return (Q(det([z,mat[1]]),det(mat)), Q(det([mat[0],z]),det(mat)))
            out=[rowcoords(z) for z in f]
            require(all(v.denominator==1 for pair in out for v in pair),"support outside lattice")
            for j in range(2):
                require(max(u[j] for u in out)-min(u[j] for u in out)==index,"width multiplicity")
            for a,b in product(range(-5,6),repeat=2):
                if not a and not b: continue
                height=lambda p:a*p[0]+b*p[1]
                val=max(map(height,A))
                require(max(map(height,f))==index*val, "wrong Newton support function")
                maxima=[i for i,p in enumerate(A) if height(p)==val]
                if len(maxima)==1:
                    i=maxima[0]
                    u,v=A[i]
                    exp=sum(x*u+y*v for x,y in ker)%index
                    val2=pow(coeff[i],index,prime)*pow(zeta,exp,prime)%prime
                    require(f[index*u,index*v]==val2, "vertex coefficient error")
            count+=1
    print(f"Laurent norms       {count} exact calculations over F_241 with 120 supporting directions each")

def height_budgets():
    count=0
    for n in range(2,100):
        for D in (1,10,10**45):
            for lam in (Q(1),Q(1,n),Q(1,(2*D)**n)):
                # Evaluate the inequalities at the worst corners, not sampled varieties.
                tau=lam**2/(128*n**5*D)
                factor=4*n*D/lam**2
                require(factor*4*n**4*tau==Q(1,8),"wrong absorption")
                h=Q(1)
                coeff=factor*8*n*h/tau+(factor*n)**2*(n+1)*h
                require(Q(8,5)*coeff<=2**14*n**7*D**2/lam**4,"height loss")
                for b in (1,n//2,n-1):
                    g=n-b
                    k=b
                    K=10**4*(n+1)
                    worst=K**12*b**2*factorial(b)**2*D**(2*b)*(2*D)**(4*g)
                    require(worst<=(K*D)**(50*n),"flat height of a finite-stabilizer image")
                    require(K**10>=136*10**20*n**9,"projection threshold")
                    count+=1
    print(f"projected costs     {count} exact worst-corner rational and integer checks")

def counts():
    # Work on exponents rather than materializing the very large final weight.
    # k=16P^(240n), tau=P^(-120n), ell=k*tau, P=B0^(n+3).
    count=0
    for n in range(1,201):
        K=10**4*(n+1)
        e0=300*n*(n+3)
        require((240*n+3)*(n+3)<=e0, "child budget")
        require(210*n*(n+3)+2<=e0,"height budget")
        require(K**(2*n)>=1+16+240*n*K, "coarse log k majorant")
        require(120*n>n+1 and K>4, "basepoint-free margin")
        for cube in (K, K**2, K**7):
            # Normalize the inequality by mu*tau after using mu>=u^-10,
            # and put u=P^n. The error term is bounded by u^-238.
            u=cube**n
            require(u**28+u**38+1 < u**48,"nonabsorbable budget")
            require(2**(2*n+3)*((n+3)*n**2+100*n+4)*K**(10*n)<K**(30*n),
                    "theta determinant powers")
            count+=1
    print(f"twisted counting    {count} finite checks of elementary budgets")

if __name__=='__main__':
    check_frames()
    projections()
    newton()
    height_budgets()
    counts()
    p=Path(__file__).resolve().parents[1]/"tex"/"projected-equations.tex"
    c=p.with_name("semiabelian-small-points.tex")
    print(sha256(c.read_bytes()).hexdigest()[:16],c.name)
    print(sha256(p.read_bytes()).hexdigest()[:16],p.name)
