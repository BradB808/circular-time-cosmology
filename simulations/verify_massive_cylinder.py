"""Numerical verification of the massive-scalar <T_mu_nu> on the timelike cylinder t ~ t+T.

Claims to verify:
 A. Timelike Hadamard function: G1(tau) = m Y_1(m tau)/(4 pi tau)
    - via boundary value of Wightman: G1 = (1/2pi^2) Re[(m/s) K_1(m s)], s = eps + i tau, eps->0+
    - via direct regularized mode integral
 B. Spacelike Hadamard: G1(r) = m K_1(m r)/(2 pi^2 r) via mode integral at equal times.
 C. Radial ODE identity: 4 u h'' + 8 h' + m^2 h = 0 for h(u) = m^2/(4 pi) Y_1(m sqrt(u))/(m sqrt(u))
 D. Stress sums:
    rho = (m^4/4pi) sum_{n>=1} [Y_1(z_n)/z_n - 3 Y_2(z_n)/z_n^2],  z_n = n m T
    p   = -(m^4/4pi) sum_{n>=1} Y_2(z_n)/z_n^2
    massless limits pi^2/(30 T^4), pi^2/(90 T^4)
 E. Small-mT correction: rho - rho_0 ~ m^2/(24 T^2), same for p
 F. Large-mT asymptotics: rho ~ (m^{5/2}/(2 sqrt2 pi^{3/2} T^{3/2})) sum n^{-3/2} sin(n m T - 3pi/4)
 G. End-to-end: finite-difference point-split T_tt, T_xx from the image-sum Hadamard function
    (including off-coincidence spacelike/timelike branch logic) vs closed forms.
"""
import numpy as np
from scipy.special import kv, yv, jv, y1, k1
import mpmath as mp

mp.mp.dps = 30

# ---------- A. timelike Hadamard ----------
m, tau = 1.3, 2.7
# boundary value of Laplace-transform representation
for eps in [1e-3, 1e-5, 1e-7]:
    s = mp.mpc(eps, tau)
    G1_bv = (1/(2*mp.pi**2)) * mp.re((m/s) * mp.besselk(1, m*s))
    print("A(bv) eps=%g  G1=%.12f" % (eps, G1_bv))
G1_closed = m * y1(m*tau) / (4*np.pi*tau)
print("A(closed)        G1=%.12f" % G1_closed)

# direct mode integral with exponential regulator, Richardson-extrapolate eps->0
def mode_int(eps):
    f = lambda w: mp.sqrt(w**2 - m**2) * mp.cos(w*tau) * mp.e**(-eps*w)
    return (1/(2*mp.pi**2)) * mp.quadosc(f, [m, mp.inf], period=2*mp.pi/tau)
vals = [mode_int(e) for e in [0.2, 0.1, 0.05, 0.025]]
# Richardson in eps (linear + quadratic terms): simple polynomial extrapolation to 0
import numpy.polynomial.polynomial as P
eps_arr = np.array([0.2, 0.1, 0.05, 0.025]); v = np.array([float(mp.re(x)) for x in vals])
coef = np.polyfit(eps_arr, v, 3)
print("A(mode integral extrapolated) G1=%.9f" % np.polyval(coef, 0.0))

# ---------- B. spacelike Hadamard ----------
r = 1.9
f = lambda k: k*mp.sin(k*r)/mp.sqrt(k**2+m**2)
I = mp.quadosc(f, [0, mp.inf], period=2*mp.pi/r)
G1_sp_mode = (1/(2*mp.pi**2*r)) * I   # G1 = 2 G+ = (1/2pi^2 r) * int k sin(kr)/omega
print("B mode=%.12f closed=%.12f" % (G1_sp_mode, m*k1(m*r)/(2*np.pi**2*r)))

# ---------- C. ODE identity ----------
h = lambda u: (m/(4*np.pi)) * y1(m*np.sqrt(u))/np.sqrt(u)
u0 = 4.2; du = 1e-4
hp = (h(u0+du)-h(u0-du))/(2*du)
hpp = (h(u0+du)-2*h(u0)+h(u0-du))/du**2
print("C residual:", 4*u0*hpp + 8*hp + m**2*h(u0))

# ---------- D. stress sums ----------
def rho_p(mm, T, N=2_000_000):
    n = np.arange(1, N+1, dtype=float)
    z = n*mm*T
    rho = (mm**4/(4*np.pi)) * np.sum(yv(1, z)/z - 3*yv(2, z)/z**2)
    p = -(mm**4/(4*np.pi)) * np.sum(yv(2, z)/z**2)
    return rho, p

T = 1.0
print("massless targets: rho=%.10f p=%.10f" % (np.pi**2/30, np.pi**2/90))
for mm in [0.5, 0.1, 0.02, 0.004]:
    r_, p_ = rho_p(mm, T)
    print("D mT=%-6g rho=%.10f  p=%.10f" % (mm*T, r_, p_))

# ---------- E. small-mT coefficient ----------
rho0, p0 = np.pi**2/30, np.pi**2/90
for mm in [0.1, 0.05, 0.02, 0.01]:
    r_, p_ = rho_p(mm, T, N=5_000_000)
    print("E mT=%-5g (rho-rho0)/m^2 = %.6f   (p-p0)/m^2 = %.6f   [target 1/24=%.6f]"
          % (mm, (r_-rho0)/mm**2, (p_-p0)/mm**2, 1/24))

# ---------- F. large-mT asymptotics ----------
def rho_asym(mm, T, N=200000):
    n = np.arange(1, N+1, dtype=float)
    return (mm**2.5/(2*np.sqrt(2)*np.pi**1.5*T**1.5))*np.sum(np.sin(n*mm*T-3*np.pi/4)/n**1.5)
def p_asym(mm, T, N=200000):
    n = np.arange(1, N+1, dtype=float)
    return (mm**1.5/(2*np.sqrt(2)*np.pi**1.5*T**2.5))*np.sum(np.cos(n*mm*T-3*np.pi/4)/n**2.5)
for mm in [20.0, 50.0, 200.0]:
    r_, p_ = rho_p(mm, T, N=500000)
    print("F mT=%-5g rho=%.6e asym=%.6e | p=%.6e asym=%.6e"
          % (mm, r_, rho_asym(mm, T), p_, p_asym(mm, T)))

# ---------- G. end-to-end finite-difference point splitting ----------
def G1_minkowski(dt, r, mm):
    """Minkowski-vacuum Hadamard function, both branches. interval^2 = r^2 - dt^2."""
    s2 = r**2 - dt**2
    if s2 > 0:
        s = np.sqrt(s2);  return mm*k1(mm*s)/(2*np.pi**2*s)
    else:
        t_ = np.sqrt(-s2); return mm*y1(mm*t_)/(4*np.pi*t_)

def F_imagesum(dt, r, mm, T, N=400000):
    tot = 0.0
    for n in range(1, N+1):
        tot += G1_minkowski(dt+n*T, r, mm) + G1_minkowski(dt-n*T, r, mm)
    return tot

def fd_stress(mm, T, dlt=1e-3, N=400000):
    F0 = F_imagesum(0, 0, mm, T, N)
    Ftp = F_imagesum(dlt, 0, mm, T, N); Ftm = F_imagesum(-dlt, 0, mm, T, N)
    Frp = F_imagesum(0, dlt, mm, T, N)  # radial; (d/dx)^2 at r->0: F(r) even, laplacian_3d = 3 Fxx
    d2t = (Ftp - 2*F0 + Ftm)/dlt**2
    # For spatial: F depends on r only; d2F/dx^2 at 0 = F''(r=0) = 2*(F(dlt)-F0)/dlt^2 / ... use F even in r:
    d2x = 2*(Frp - F0)/dlt**2 / 3.0 * 3.0  # placeholder, fix below
    # F(r) = F0 + (1/2) F2 r^2 + ...; d2F/dr2 = F2; and d2F/dx2 = F2/... for radial function of r=|x|,
    # d2/dx2 F(|x|) at 0 = F''(0)+... For F(r)=F0+a r^2, d2/dx2 = 2a = F''(0). So d2x = 2*(Frp-F0)/dlt^2.
    d2x = 2*(Frp - F0)/dlt**2
    phidot2 = -0.5*d2t
    dphix2 = -0.5*d2x
    phi2 = 0.5*F0
    rho_fd = 0.5*phidot2 + 1.5*dphix2 + 0.5*mm**2*phi2
    p_fd = dphix2 + 0.5*phidot2 - 1.5*dphix2 - 0.5*mm**2*phi2
    return rho_fd, p_fd, phi2

for mm in [0.7, 2.3]:
    rf, pf, phi2 = fd_stress(mm, 1.0)
    rc, pc = rho_p(mm, 1.0, N=400000)
    phi2_closed = (mm/(4*np.pi))*np.sum(y1(np.arange(1,400001)*mm)/(np.arange(1,400001)*1.0))
    print("G m=%g: rho fd=%.8f closed=%.8f | p fd=%.8f closed=%.8f | phi2 fd=%.8f closed=%.8f"
          % (mm, rf, rc, pf, pc, phi2, phi2_closed))
