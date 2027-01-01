"""Reproducible finite checks for the four extension drafts (Python, NumPy, SciPy).
These are sign, normalization and stability checks, not a proof of the geometry.
Run from any directory with python -X utf8 check_bogomolov_extensions.py.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, factorial, gamma, log, pi, sqrt
from pathlib import Path
from hashlib import sha256

import numpy as np
from scipy.integrate import quad
from scipy.special import beta

rng = np.random.default_rng(30122026)
root = Path(__file__).resolve().parents[1]


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def relative():
    integral = gamma(0.25)**2 / sqrt(pi)
    factor = 32*(240/pi)**0.25
    require(integral < 8 and factor < 96, "heat constants")
    # a0 in units p*D*H/s^2, p/(ell*d) <= 2, m>=d>=1.
    for m in range(1, 129):
        for d in range(1, m+1):
            for u in (Q(0), Q(1)):
                val = 4*m*u + 4*(4*d+2*m*u) + Q(4, m)*(4*d+2*m*u+m*u+2*d)
                require(val <= 40*(d+m*u), "vertical primitive constant")
    for _ in range(2500):
        l = rng.integers(2, 25)
        slopes = np.sort(rng.uniform(-8, 8, l))[::-1]
        vals = np.r_[0, np.cumsum(slopes)]
        p = np.exp(vals - np.max(vals))
        p /= p.sum()
        require(p[0] * (1 + np.dot(np.arange(len(p)), p)) <= 1+2e-13,
                "coordinate deletion law")
    print(f"relative    beta integral {integral:.9f} < 8, heat coefficient {factor:.9f} < 96")
    print("deletion    2500 log-concave laws, 16512 endpoint inequalities for a0 OK")


def angular():
    # Moment transform from |a.y| to yy^t. For k>=2, a_1^2 is Beta(1/2,(k-1)/2).
    for k in range(2, 101):
        m = (k-1)/2
        c = beta(1, m)/beta(0.5, m)
        u = beta(2, m)/beta(0.5, m)
        require(abs((k+1)*u-2*c) < 1e-13 and abs((k+1)*(c-u)/(k-1)-c) < 1e-13,
                "spherical reconstruction")
    count = 0
    for k in range(1, 10):
        for _ in range(300):
            v = rng.normal(size=(3*k, k))
            c = 10.**rng.uniform(-7, 7, 3*k)
            def matrix(rows):
                return rows.T @ (rows*(c/np.linalg.norm(rows, axis=1))[:, None])
            A = matrix(v)
            x = rng.normal(size=k)
            mass = np.dot(abs(v@x), c)
            require(np.trace(A)*(x@A@x) >= mass**2*(1-1e-12), "diffusion floor")
            j = rng.integers(1,k+1)
            fast = np.zeros_like(A)
            fast[:j,:j] = matrix(v[:,:j])
            err = np.linalg.norm(A-fast, 2)
            cap = 3*np.dot(c, np.linalg.norm(v[:,j:], axis=1))
            require(err <= cap + 1e-12*np.trace(A), "slow axes")
            count += 1
    # Direct integration in log time over widely separated transition centres.
    ratios = []
    for centres in ([-900.,-1.,0.,1.,900.], [-1e4,0.,1e4], [0.], [0.,0.,0.]):
        for E in (0.1, 20., 400.):
            # Integrate piecewise over each nearest-centre interval, translated to 0.
            z = np.array(sorted(set(centres)))
            halfgaps = np.r_[np.inf, np.diff(z)/2, np.inf]
            val = 0.
            for left,right in zip(halfgaps[:-1],halfgaps[1:]):
                for d in (left,right):
                    val += min(E,d)*exp(-E/8)
                    if d > E:
                        val += 8*(exp(-E/8)-exp(-d/8))
            ratios.append(val/(32*len(centres)*exp(-E/16)))
    require(max(ratios) <= 1+1e-12, "log time")
    print(f"angular     99 sphere dimensions, {count} moment matrices, max log-time ratio {max(ratios):.6g}")


def stokes_example():
    # Local test on x+y=1 in log x = u+i theta. This is the unnormalized current.
    # The two integrals are computed by different quadratures.
    def chi(t):
        z=np.clip(t-1,0.,1.)
        return 1-z*z*(3-2*z)
    def loss(t):
        z=np.clip(t-1,0.,1.)
        return 6*z*(1-z)
    S=0.63
    def on_circle(t):
        return float(chi(abs(log(2*np.sin(t/2)))/S))
    exact = quad(on_circle, 0, pi, epsabs=1e-11, points=[
        2*np.arcsin(exp(z)/2) for z in (-2*S,-S,S) if exp(z)<2
    ])[0]/pi
    def approx(n):
        # Half domain by conjugation, with midpoint intervals. Split at u=0.
        theta = ((np.arange(n)+0.5)*pi/n)[None,:]
        unit=np.exp(1j*theta)
        total=first=second=0.
        for offset in range(0,2*n,32):
            u=((np.arange(offset,min(offset+32,2*n))+0.5-n)*(6*S/n))[:,None]
            x=np.exp(u)*unit
            v=np.log(np.abs(1-x))
            w=-x/(1-x)
            z=np.hypot(u,v)
            zu=(u+v*w.real)/z
            zt=-v*w.imag/z
            total+=np.sum(loss(z/S)*np.sign(u)*zu/(2*S))
            # Integral of d[(1-chi(z/S))u/z] wedge d[chi(z/3S) sin theta].
            ell=1-chi(z/S)
            gu=loss(z/S)/S*zu*u/z+ell*(1/z-u*zu/z**2)
            first+=np.sum(gu*chi(z/(3*S))*np.cos(theta))
            second-=np.sum(ell*zt/z*loss(z/(3*S))/(3*S)*np.sin(theta))
        return np.array([total,first,second])*(6*S/n**2)
    a=approx(768)
    b=approx(1536)
    require(abs(b[0]-exact)<2e-5 and abs(b[1]+b[2])<2e-5 and abs(b[1])>1e-4,
            "shell identity or angular Stokes sign")
    print(f"x+y=1       level {exact:.9f}, shell {b[0]:.9f}, difference {abs(b[0]-exact):.2g}")
    print(f"Stokes      two signed terms {b[1]:+.9f} {b[2]:+.9f}, residual {abs(b[1]+b[2]):.2g}")
    print(f"refinement  768 to 1536, max change {np.max(np.abs(a-b)):.2g}")


def divisors():
    # Elliptic plus one torus.
    H=1.e-6
    rho=1-2*H/1.e-4-1/8
    strip=rho-4*sqrt(H)-sqrt(512.e-4)
    require(strip>0.5 and 128>64, "elliptic strip")
    # Plane torus test.
    M=128
    eps=1e-12
    H=1e-20
    delta=12/M
    m=(sqrt(24*H)+6*H/eps+delta*(4*sqrt(eps)+4*sqrt(8*eps)))/(1-4*delta)
    bad=M**2*(12*sqrt(eps)+8*H/eps)+(2*M+1)*m
    cost=M**2*sqrt(512*H)+(2*M+1)*sqrt(8*H)
    require(m<4e-6 and bad<0.25 and cost<.01,"slope majorants")
    print(f"divisors    elliptic strip mass >= {strip:.6f}, slope majorant <= {bad:.6f}, transfer <= {cost:.6f}")
    # Surviving multisets after all boundary projections in (4.1).
    cases=0
    offdiag=0
    for b in range(1, 6):
        for g in range(1, 7):
            for l in range(g+1):
                for e in product(range(5), repeat=b):
                    if sum(e)!=g+b-l:
                        continue
                    for extra in range(-2,b):
                        # -2 symmetric base, -1 flat base, otherwise toric factor.
                        if l+(2 if extra==-2 else 1)!=g:
                            continue
                        f=[p+(j==extra) for j,p in enumerate(e)]
                        if not all(k%2==1 for k in f):
                            continue
                        cases+=1
                        require(f.count(3)==1 and f.count(1)==b-1, "unexpected monomial")
                        i=f.index(3)
                        factor=Q(factorial(g),factorial(l))
                        for val in e:
                            factor/=factorial(val)
                        if l==g-1:
                            require(extra>=0, "wrong extra factor")
                            if extra==i:
                                require(e[i]==2 and factor==Q(g,2), "diagonal coefficient")
                            else:
                                offdiag+=1
                                require(e[i]==3 and e[extra]==0 and factor==Q(g,6),
                                        "off-diagonal coefficient")
                        else:
                            require(l==g-2 and extra==-2 and factor==Q(g*(g-1),6),
                                    "quadratic correction")
    require(offdiag==240, "missing cross term")
    for r in range(1,1001):
        loss=Q(2*r+4,24*r)+Q(1,192*r**3)
        require(loss<Q(1,2) and 1+16*r**3<=17*r**3, "non-split tilt")
    print(f"boundaries  {cases} surviving exponent patterns ({offdiag} off-diagonal), g<=6 and torus rank<=5")


def theta():
    H=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]],dtype=int)
    require(np.array_equal(H@H,4*np.eye(4)),"Hadamard")
    ker=[v for v in product(range(4),repeat=4) if np.all((H@v)%4==0)]
    deck=[v for v in ker if np.all(np.array(v)%2==0)]
    shifts={tuple(np.array(v)%2) for v in ker}
    require(len(ker)==16 and len(deck)==8 and len(shifts)==2,"Hadamard characters")
    require(all((H@np.array([a,(a+2*b)%4,2*c,2*c])%2==0).all()
                for a,b,c in product(range(4),range(2),range(2))),"torsion half shifts")
    # Coefficients of h_0, T, log(V), log(k), and the absolute term.
    # Replace log(2) by 1 to keep the comparisons on integers.
    for n in range(1,1001):
        B=(n+3)*2**(2*n+4)
        t=2**(2*n+3)
        C0=100*(n+1)
        require(t*(n+3)<=B and t*n<=2*B, "interpolation h0 and log k")
        require(2*t+16**n<=B*C0*16**n and t<=2*B*C0,"theta and log volume")
        require(t*(4*n+4*n+2*n+3)+2*n<=B*C0,"absolute term")
    print("theta       Hadamard kernel and shifts mod 4, coefficient budgets in dimensions 1..1000")


if __name__=="__main__":
    relative()
    angular()
    stokes_example()
    divisors()
    theta()
    for name in ("codimension-gap","mixed-obstruction","semiabelian-divisors","explicit-small-points"):
        src=root/"tex"/(name+".tex")
        print(sha256(src.read_bytes()).hexdigest()[:16], src.name)
