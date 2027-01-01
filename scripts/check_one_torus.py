"""Independent model checks for the one-angle and several-weight drafts.
Uses only NumPy and the standard library. The elliptic example is analytic.
The second period model uses (25/4,-75/8) on y^2=x^3-25x.
The integrals only model the archimedean identity, not an adelic height.
"""
from fractions import Fraction as F
from math import pi, sqrt, exp, factorial
from pathlib import Path
from hashlib import sha256
import numpy as np

def require(cond, msg):
    if not cond:
        raise ArithmeticError(msg)

def theta(z):
    # theta_1(pi*z | i) and its complex derivative in z.
    s = 0j
    d = 0j
    for j in range(6):
        a = 2*(-1)**j * exp(-pi*(j+.5)**2)
        k = (2*j+1)*pi
        s = s + a*np.sin(k*z)
        d = d + a*k*np.cos(k*z)
    return s, d

def logs(z, a):
    num, dnum = theta(z-a)
    den, dden = theta(z+a)
    f = num/den
    deriv = dnum/num-dden/den
    return np.log(np.abs(f)), f/np.abs(f), deriv.real, -deriv.imag

def cutoff(v):
    y = np.clip(v-1,0.,1.)
    return 1-y**3*(10+y*(-15+6*y)), 30*y**2*(1-y)**2

# Three modes with distinct radial widths and ambient toric weights.
# (horizontal x, horizontal y, angular mode, phase, weight, b/weight, s/weight)
MODES=[(1,0,1,.27,1.,.39,.55),
       (0,1,2,.48,3/7,.23,.44),
       (2,-1,1,.79,5.,.6,.36)]

def phase(phase0, x, y, a, item):
    k, l, m, shift, wt, b, s = item
    kx, ky = 2*pi*k, 2*pi*l - 4*pi*a*m
    return phase0**m * np.exp(1j*(kx*x + ky*y + shift)), kx, ky

def algebraic_shift():
    # The x coordinate is nonintegral, so Nagell--Lutz excludes torsion.
    x,y=F(25,4),F(-75,8)
    require(y*y==x**3-25*x and x.denominator!=1,"rational point")
    nodes,weights=np.polynomial.legendre.leggauss(64)
    def integral(angle,m):
        t=(1+nodes)*angle/2
        return angle/2 * np.sum(weights / np.sqrt(1-m*np.sin(t)**2))
    # Normalize the Abel integral dx/(2y) by the real period.
    # The two substitutions are x=5/sin^2(t) and x+5=10/sin^2(t).
    a=integral(np.arcsin(sqrt(5/x)),-1)/(2*integral(pi/2,-1))
    b=integral(np.arcsin(sqrt(10/(x+5))),0.5)/(2*integral(pi/2,0.5))
    require(abs(a-b)<5e-15,"independent Abel integrals")
    return a

def tilted_elliptic(n,a):
    # E=C/(Z+iZ), s(z)=theta_1(z-a)/theta_1(z+a).
    # Its multiplier on z -> z+i is exp(4*pi*i*a), nonconstant as a varies.
    z = np.array([.17+.11j,-.24-.05j,.26+.22j])
    u0, t0, dx0, dy0 = logs(z,a)
    u1, t1, dx1, dy1 = logs(z+1j,a)
    require(np.max(np.abs(t1-np.exp(4j*pi*a)*t0))<1e-12, "holonomy")
    require(np.max(np.abs(u1-u0))<1e-12 and np.max(np.abs(dx1-dx0))<1e-10,
            "horizontal derivative is not periodic")
    y = ((np.arange(n)+.5)/n - .5)[None,:]
    # The lines x=0 and x=1/2 exhaust the unit level by reflection and
    # the maximum principle in each half cylinder (there is only one zero/pole).
    level = np.zeros(len(MODES))
    mass = 0.
    for x in [0.,.5]:
        u, ang, ux, uy = logs(x+1j*y,a)
        require(max(np.max(abs(u)),np.max(abs(uy)))<1e-11, "wrong level")
        require(np.min(np.abs(ux))>.1, "singular test level")
        mass += np.mean(abs(ux))/(2*pi)
        for j,item in enumerate(MODES):
            ph,kx,ky = phase(ang,x,y,a,item)
            k,l,m,shift,wt,b,s=item
            level[j] += np.mean(abs(ux) * (-(b*m)**2*ph.real))/(2*pi)
    require(abs(mass-1)<1e-11, "unit probability")
    # The bulk, shell and angular integration-by-parts terms use separate integrands.
    vals=np.zeros((len(MODES),4))
    for offset in range(0,n,32):
        x = ((np.arange(offset,min(offset+32,n))+.5)/n-.5)[:,None]
        u, ang, ux, uy = logs(x+1j*y,a)
        for j,item in enumerate(MODES):
            k,l,m,shift,wt,b,s=item
            ph,kx,ky=phase(ang,x,y,a,item)
            H=-(b*m)**2*ph.real
            # Here log coordinate = wt*u, angular coordinate = wt*arg(s),
            # the level degree equals wt, angular radius wt*b, strip width wt*s.
            Yx,Yy=wt*ux,wt*uy
            chi,dchi=cutoff(abs(u)/s)
            kappa=dchi/(wt*s)
            bulk=-chi*np.sign(u)*(b*m)**2*ph.imag*(kx*Yx+ky*Yy)
            shell=kappa*H*(Yx*Yx+Yy*Yy)
            exchange=(wt*b)*kappa*b*m*ph.real*(Yx*ky-Yy*kx)
            flux=kappa*(Yx*Yx+Yy*Yy)
            vals[j] += np.array([np.sum(t) for t in (bulk,shell,exchange,flux)])/(4*pi*wt*n*n)
    err1=np.max(abs(vals[:,0]+vals[:,1]-level))
    err2=np.max(abs(vals[:,1]-vals[:,2]))
    err3=np.max(abs(vals[:,3]-1))
    require(np.min(abs(vals[:,2]))>1e-5, "zero second term would not test its sign")
    print(f"theta section   {n:4d} x {n:4d}   level={err1:.3g}   Stokes={err2:.3g}   flux={err3:.3g}")
    if n>=1024:
        for j,row in enumerate(vals):
            print(f"  mode {j+1}: direct {level[j]:+.9f}, bulk {row[0]:+.9f}, "
                  f"shell {row[1]:+.9f}, exchanged {row[2]:+.9f}")
    return np.array([err1,err2,err3])

def check_times():
    # Avoid exponentiating an unbounded time ratio. Compute with logarithmic
    # scales, testing the transition on both sides, including the exact endpoint.
    cases=0
    for log_eps in [-1.,-20.,-400.,-5000.]:
        for z in [0.,2.,50.,700.,1e5]:
            for y in [0.,.25*z,.5*z,z,z+1,z+100,z+5000]:
                # R=1, log p=-z, log t=y
                b=max(0.,y-z)
                x=y-z-b
                u=log_eps-b
                s=b+u/3-x/2
                require(x<=1e-10 and u<0, "bad scaling")
                # First and second Stokes terms in (5.4) of the rank-one proof.
                require(abs((y-z+s)/2-b-u/6-x/4)<2e-9, "angular cross term")
                require(abs((y-z+log_eps)/2-s-u/6-x)<2e-9, "cutoff tail")
                require(abs(log_eps-s-2*u/3-x/2)<2e-9, "Markov tail")
                # Covariance term.
                require(abs((log_eps-y)/4-u/12-(u/6+(b-y)/4))<2e-9, "covariance")
                cases+=1
    print(f"logarithmic times   {cases} exponent comparisons, including p=exp(-100000)")

def check_costs():
    count=0
    for n in range(2,301):
        K=100*n
        for r in set((1,max(1,n//2),n-1)):
            for lam in [F(1),F(1,n-1),F(1,10**100)]:
                p0=lam**2/K**3
                H=F(1)
                h=4*r*r*p0*H/lam**2
                c=F(r,2)*h
                require(4*c<=H/8, "absorption")
                require(4*p0*(H+h/(4*p0))<=K**2*p0/lam**2/5, "scalar index constant")
                for ratio in (F(1,2),F(1),F(K**22),F(10**88)):
                    p=p0*ratio
                    t=min(F(1),p0/p)
                    S=lam**2/K**19
                    if p>p0:
                        require(S/Qpos(t*p)==F(1,K**16),"smoothing radius")
                    else:
                        require(t==1 and 64*r**3*p<=lam**2, "unscaled branch")
                    count+=1
    print(f"height budgets      {count} exact rational stress tests")

def Qpos(t):
    require(t>0,"nonpositive input")
    return t

def check_multi():
    # The coefficient extraction must work for signed responses to a test.
    rng=np.random.default_rng(301226)
    count=0
    for m in range(1,8):
        for j in range(10):
            r=m+j
            t=[F(int(x),16) for x in rng.integers(1,16,size=m)]
            E=[int(x) for x in rng.integers(1,100,size=1<<m)]
            J=[int(x) for x in rng.integers(-100,100,size=1<<m)]
            fact=[F(factorial(r),factorial(r-k)) for k in range(m+1)]
            def poly(mask,arr):
                mon=[F(1)]
                for i in range(m):
                    q=t[i]/(2 if (mask>>i)&1 else 1)
                    mon += [x*q for x in mon]
                return sum(arr[u]*x*fact[u.bit_count()] for u,x in enumerate(mon))
            signed=sum((-1)**v.bit_count()*poly(v,J) for v in range(1<<m))
            mt=F(1)
            for x in t: mt*=x
            require(signed==J[-1]*fact[m]*mt/(2**m), "box extraction sign")
            vol=poly(0,E)
            theta=fact[m]*mt*E[-1]/vol
            for i in range(m):
                require(F(E[(1<<m)-1-(1<<i)],E[-1])<=r*t[i]/theta, "energy ratio")
            count+=1
    print(f"mixed weights       {count} signed exact extractions and conditional volume comparisons")

if __name__=="__main__":
    check_times()
    check_costs()
    check_multi()
    for a in (sqrt(2)/11, algebraic_shift()):
        print(f"unitary multiplier  a={a:.15g}")
        coarse=tilted_elliptic(384,a)
        medium=tilted_elliptic(768,a)
        fine=tilted_elliptic(1536,a)
        require(max(fine)<1e-5 and max(fine)<max(coarse)/2, "mesh convergence")
    root=Path(__file__).resolve().parents[1]
    for name in ("one-torus-obstruction","extension-weights"):
        p=root/"tex"/(name+".tex")
        print(sha256(p.read_bytes()).hexdigest()[:16],p.name)
