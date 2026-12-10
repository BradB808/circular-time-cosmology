"""
statistical_loop.py -- numbers for "recurrence without repetition": the statistical version of the
loop, in which each aeon inherits the previous aeon's curvature perturbation through the transfer T(k)
and the crossover adds fresh power N(k):

    R_{n+1}(k) = T(k) R_n(k) + xi_n(k),   Var xi_n = N(k),   P_{n+1} = |T|^2 P_n + N.

What is computed (Planck 2018 TT,TE,EE+lowE+lensing: H0 = 67.36, Omega_m = 0.3153,
Omega_b h^2 = 0.02237, Omega_c h^2 = 0.1200, n_s = 0.9649, ln(1e10 A_s) = 3.044, T_CMB = 2.7255 K,
N_eff = 3.046, z_* = 1089.92, flat):

(1) The matter transfer function T_m(k) of Eisenstein & Hu 1998 (ApJ 496, 605), k in Mpc^-1:
    the full fit with baryons and BAO wiggles (their Eqs. 2-24) and the no-wiggle fit (Eqs. 26-31,
    shape parameter alpha_Gamma). Checks: T -> 1 as k -> 0, max_k T on 1e-5 <= k <= 10 Mpc^-1 for
    both forms, and the power of k in 1 - T between 1e-5 and 1e-4 Mpc^-1.
(2) The loop table for the comoving curvature R (the datum an earlier version of the paper assumed to
    cross; the datum that crosses is the radiation's curvature, see fade_transfer.py, and these numbers
    are kept only for comparison). R is conserved for dust + Lambda, so the intra-aeon transfer of R is T_m(k); the
    crossover multiplies it by the seam factor 1 - c2 (k dtau)^2, c2 = 3.19, dtau = 6.9e-27 Mpc
    (from seam_perturbation_numbers.py). At ten wavenumbers: T, the lap-to-lap correlation (= T),
    the fresh fraction 1 - T^2, the regeneration N/P_obs = 1 - T^2 needed for P* = P_obs, and
    ell ~ k chi_*.
(3) Background conformal times including radiation: eta_*, eta_0, eta_inf (bang to future infinity),
    chi_* = eta_0 - eta_*; the minimum of aH (largest comoving Hubble radius) k_H,min = min(aH)/c, the
    scale factor where it occurs and its ell; the causal check 2 chi_* < 2 (eta_inf + eta_*).
(4) Monte Carlo of the endless chain R_{n+1} = T R_n + sqrt(N) g_n, N = P_obs (1 - T^2), P_obs = 1,
    T in {0.05, 0.2, 0.5, 0.9, 0.99}: 20000 chains from lap -M with initial power 0 and 100, run to
    lap 0 and 200 laps beyond. Stationary variance (with MC standard error), lag-1 and lag-3
    correlations against T and T^3, and the relaxation |P_n - P*| = t^n |P_0 - P*| against the ensemble.
(5) Quantum check: 200 random rank-one loop maps K = u w^T (2x2, |w.u| < 1) with a noise covariance Y
    that satisfies the Holevo-Werner condition Y + (i/2)(Omega - K Omega K^T) >= 0 (minimum eigenvalue
    reported). Iterate V -> K V K^T + Y 400 times from the vacuum (1/2) Id and from a random state and
    compare with the closed form V* = Y + K Y K^T / (1 - lam^2), lam = w.u. Also min_e e^T Y e.
(6) Figure: (a) T(k) full and no-wiggle and 1 - T^2 with an ell scale; (b)-(d) an ILLUSTRATIVE 2D
    Gaussian random field (3000 Mpc box, 512^2, equal power per log k, smoothed at 15 Mpc) carried
    through three laps mode by mode, f_{n+1}(k) = T(k) f_n(k) + sqrt(1 - T^2) g_n(k), with T the full
    EH transfer. Pixel correlations between consecutive laps (all modes and k < 0.01 Mpc^-1) are
    printed with (i) the population value sum P T / sum P over the box's modes (keys population_corr_*,
    the infinite-volume ratio) and (ii) the mean +- sd of the same correlation over 200 fresh
    realizations (keys check_corr_*: the finite-box expectation, which the figure also shows).
    The maps are an illustration, not a test.
(7) Large scales (full EH transfer, evaluated in 40-digit mpmath arithmetic, checked against the
    double-precision code): the local exponent dln(1-T^2)/dln k at k = 1e-5, 1e-4, 4e-4, 1e-3, 2.5e-3,
    1e-2 Mpc^-1; the limit of (1-T^2)/(k/k_eq)^2 as k -> 0 (evaluated at k = 1e-6, with 1e-7 as a
    convergence check); the enhancement 1/(1-T^2) of P* = N/(1-T^2) for a scale-invariant N at the
    quadrupole scale k_2 = 2/chi_*, at 1e-3 and at the pivot 0.05 Mpc^-1, and the ratio quadrupole/pivot;
    the memory time 1/(1-T^2) in laps at k_2 and 1e-3; the required N/A_s = (1-T^2)(k/0.05)^(n_s-1)
    for P* = P_obs (Delta^2_R = A_s (k/0.05)^(n_s-1)).
(8) Growth and nonlinearity: the linear growth D(a) of flat LCDM with Omega_L = 1 - Omega_m, IGNORING
    RADIATION, from the standard integral D(a) = (5/2) Omega_m E(a) int_0^a da'/(a'E(a'))^3
    (normalised so D -> a deep in matter domination), cross-checked by integrating the growth ODE
    (also without radiation). D(1), D(inf), D(inf)/D(1). sigma_8 today from
    Delta^2_m(k,a) = (4/25)(ck/H0)^4 Omega_m^-2 D(a)^2 T(k)^2 Delta^2_R(k) with the full EH transfer
    (no massive-neutrino suppression; sanity check against Planck 2018's 0.811), and the wavenumbers
    where the linear Delta^2_m reaches 0.1 and 1 today and at future infinity (D = D(inf)).
(9) A literal circle of L aeons with single-valued classical noise: R_{n+1} = T R_n + xi_n with
    n mod L, Var xi = N = 1. Closed form P_L = N (1 + T^L)/((1 - T^2)(1 - T^L)), ratio to the
    endless-chain value P* = N/(1 - T^2) equal to (1 + T^L)/(1 - T^L). Monte Carlo: 200000
    realizations of L independent noise values each, periodic system solved exactly, for
    L in {1, 3, 10} and T in {0.5, 0.9, 0.99}. Also (1 + T)/(1 - T) (the L = 1 ratio) at k_2, 1e-3, 0.05.
(10) Causal past (lambda = 1; aeon_budget.py adds the stretch): the previous-aeon conformal time eta_ov = eta_inf + eta_* - chi_* at which the past
    light cones of two antipodal last-scattering points first overlap (each cone has radius
    eta_* in this aeon plus eta_inf - eta_ov in the previous one; overlap when that equals chi_*), the
    scale factor and redshift at eta_ov in that aeon (same background), and the condition
    eta_inf > eta_0 - 2 eta_* (equivalent to eta_ov > 0).

All random numbers come from numpy's default_rng with the fixed seed SEED below.
Every number printed comes from this run and is stored in results/statistical_loop.json.

Run:  python statistical_loop.py      Writes results/statistical_loop.json and
      figures/statistical_loop.png
"""
import json
import os
import shutil

import mpmath
import numpy as np
from scipy.integrate import quad, simpson, solve_ivp
from scipy.optimize import brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results"); FIG = os.path.join(HERE, "figures")
PAPER_FIG = os.path.join(HERE, "..", "paper", "figures")
os.makedirs(RES, exist_ok=True); os.makedirs(FIG, exist_ok=True)

SEED = 20261202

# ---------- physical constants (SI, CODATA) ----------
c_SI = 2.99792458e8          # m/s
hbar = 1.054571817e-34       # J s
G = 6.67430e-11              # m^3 kg^-1 s^-2
kB = 1.380649e-23            # J/K
Mpc = 3.0856775814913673e22  # m
c_kms = 2.99792458e5         # km/s

# ---------- Planck 2018 ----------
H0_kms = 67.36
h = H0_kms / 100.0
Om_m = 0.3153
obh2 = 0.02237
och2 = 0.1200
n_s = 0.9649
lnAs = 3.044
T_cmb = 2.7255
Neff = 3.046
z_star = 1089.92

# radiation from first principles (as in circular_time_magnitude.py)
H0_SI = H0_kms * 1e3 / Mpc
u_gamma = (np.pi**2 / 15.0) * (kB * T_cmb)**4 / (hbar * c_SI)**3
u_crit = 3.0 * H0_SI**2 * c_SI**2 / (8.0 * np.pi * G)
Om_g = u_gamma / u_crit
Om_r = Om_g * (1.0 + 0.2271 * Neff)
Om_L = 1.0 - Om_m - Om_r
DH = c_kms / H0_kms   # Hubble distance c/H0 in Mpc

# seam factor (seam_perturbation_numbers.py)
C2_SEAM = 3.19
DTAU_SEAM = 6.9e-27   # Mpc


# =====================================================================================
# (1) Eisenstein & Hu 1998 transfer functions
# =====================================================================================
def eh_parameters(obh2=obh2, och2=och2, h=h, Tcmb=T_cmb):
    om = obh2 + och2                      # Omega_0 h^2 (CDM + baryons)
    fb, fc = obh2 / om, och2 / om
    th = Tcmb / 2.7
    zeq = 2.50e4 * om * th**-4                                            # Eq. 2
    keq = 7.46e-2 * om * th**-2                                           # Eq. 3, Mpc^-1
    b1 = 0.313 * om**-0.419 * (1.0 + 0.607 * om**0.674)                   # Eq. 4
    b2 = 0.238 * om**0.223
    zd = 1291.0 * om**0.251 / (1.0 + 0.659 * om**0.828) * (1.0 + b1 * obh2**b2)
    Rfun = lambda z: 31.5 * obh2 * th**-4 * (z / 1.0e3)**-1               # Eq. 5
    Rd, Req = Rfun(zd), Rfun(zeq)
    s = (2.0 / (3.0 * keq)) * np.sqrt(6.0 / Req) * np.log(
        (np.sqrt(1.0 + Rd) + np.sqrt(Rd + Req)) / (1.0 + np.sqrt(Req)))   # Eq. 6, Mpc
    ksilk = 1.6 * obh2**0.52 * om**0.73 * (1.0 + (10.4 * om)**-0.95)      # Eq. 7
    a1 = (46.9 * om)**0.670 * (1.0 + (32.1 * om)**-0.532)                 # Eq. 11
    a2 = (12.0 * om)**0.424 * (1.0 + (45.0 * om)**-0.582)
    alpha_c = a1**(-fb) * a2**(-fb**3)
    bb1 = 0.944 / (1.0 + (458.0 * om)**-0.708)                            # Eq. 12
    bb2 = (0.395 * om)**-0.0266
    beta_c = 1.0 / (1.0 + bb1 * (fc**bb2 - 1.0))
    y = (1.0 + zeq) / (1.0 + zd)                                          # Eq. 15
    Gy = y * (-6.0 * np.sqrt(1.0 + y)
              + (2.0 + 3.0 * y) * np.log((np.sqrt(1.0 + y) + 1.0) / (np.sqrt(1.0 + y) - 1.0)))
    alpha_b = 2.07 * keq * s * (1.0 + Rd)**-0.75 * Gy                     # Eq. 14
    beta_node = 8.41 * om**0.435                                          # Eq. 23
    beta_b = 0.5 + fb + (3.0 - 2.0 * fb) * np.sqrt((17.2 * om)**2 + 1.0)  # Eq. 24
    # no-wiggle (Eqs. 26-31)
    s_nw = 44.5 * np.log(9.83 / om) / np.sqrt(1.0 + 10.0 * obh2**0.75)   # Eq. 26
    alpha_G = 1.0 - 0.328 * np.log(431.0 * om) * fb + 0.38 * np.log(22.3 * om) * fb**2  # Eq. 31
    return dict(om=om, fb=fb, fc=fc, theta=th, h=h, zeq=zeq, keq=keq, zd=zd, Rd=Rd, Req=Req, s=s,
                ksilk=ksilk, alpha_c=alpha_c, beta_c=beta_c, alpha_b=alpha_b, beta_node=beta_node,
                beta_b=beta_b, s_nw=s_nw, alpha_Gamma=alpha_G)


def _T0tilde(k, p, alpha, beta):
    q = k / (13.41 * p["keq"])                                            # Eq. 10
    C = 14.2 / alpha + 386.0 / (1.0 + 69.9 * q**1.08)                     # Eq. 20
    L = np.log(np.e + 1.8 * beta * q)
    return L / (L + C * q * q)                                            # Eq. 19


def T_eh_full(k, p):
    k = np.asarray(k, dtype=float)
    ks = k * p["s"]
    f = 1.0 / (1.0 + (ks / 5.4)**4)                                       # Eq. 18
    Tc = f * _T0tilde(k, p, 1.0, p["beta_c"]) + (1.0 - f) * _T0tilde(k, p, p["alpha_c"], p["beta_c"])  # Eq. 17
    s_tilde = p["s"] / (1.0 + (p["beta_node"] / ks)**3)**(1.0 / 3.0)       # Eq. 22
    x = k * s_tilde
    j0 = np.sinc(x / np.pi)                                               # sin(x)/x
    Tb = (_T0tilde(k, p, 1.0, 1.0) / (1.0 + (ks / 5.2)**2)
          + p["alpha_b"] / (1.0 + (p["beta_b"] / ks)**3) * np.exp(-(k / p["ksilk"])**1.4)) * j0  # Eq. 21
    return p["fb"] * Tb + p["fc"] * Tc                                    # Eq. 16


def T_eh_nowiggle(k, p):
    k = np.asarray(k, dtype=float)
    Om0h = p["om"] / p["h"]                                               # Omega_0 h
    Gam = Om0h * (p["alpha_Gamma"] + (1.0 - p["alpha_Gamma"]) / (1.0 + (0.43 * k * p["s_nw"])**4))  # Eq. 30
    q = k * p["theta"]**2 / (Gam * p["h"])                                # Eq. 28 (k in Mpc^-1)
    L0 = np.log(2.0 * np.e + 1.8 * q)                                     # Eq. 29
    C0 = 14.2 + 731.0 / (1.0 + 62.5 * q)
    return L0 / (L0 + C0 * q * q)


def seam_factor_correction(k):
    return C2_SEAM * (np.asarray(k) * DTAU_SEAM)**2


# =====================================================================================
# (3) background
# =====================================================================================
def E(a):
    return np.sqrt(Om_r / a**4 + Om_m / a**3 + Om_L)


def eta_of_a(a):
    """conformal time from the bang (radiation included), Mpc."""
    return DH * quad(lambda x: 1.0 / (x * x * E(x)), 0.0, a, limit=400, epsabs=0, epsrel=1e-12)[0]


def eta_inf():
    head = quad(lambda x: 1.0 / (x * x * E(x)), 0.0, 1.0, limit=400, epsabs=0, epsrel=1e-12)[0]
    tail = quad(lambda u: 1.0 / E(1.0 / u), 0.0, 1.0, limit=400, epsabs=0, epsrel=1e-12)[0]  # u = 1/a
    return DH * (head + tail)


def background():
    a_star = 1.0 / (1.0 + z_star)
    eta_s = eta_of_a(a_star)
    eta_0 = eta_of_a(1.0)
    eta_i = eta_inf()
    chi_s = eta_0 - eta_s
    # aH = H0 a E(a); minimise (aE)^2 = Om_r/a^2 + Om_m/a + Om_L a^2
    dfun = lambda a: -2.0 * Om_r / a**3 - Om_m / a**2 + 2.0 * Om_L * a
    a_min = brentq(dfun, 1e-3, 10.0, xtol=1e-15, rtol=1e-14)
    kH_min = a_min * E(a_min) / DH          # Mpc^-1  (min aH / c)
    kH_today = 1.0 / DH
    return dict(Om_r=Om_r, Om_g=Om_g, Om_L=Om_L, DH_Mpc=DH, a_star=a_star, eta_star_Mpc=eta_s,
                eta_0_Mpc=eta_0, eta_inf_Mpc=eta_i, chi_star_Mpc=chi_s,
                eta_inf_minus_eta_0_Mpc=eta_i - eta_0, a_at_min_aH=a_min, z_at_min_aH=1.0 / a_min - 1.0,
                kH_min_per_Mpc=kH_min, ell_kH_min=kH_min * chi_s, kH_today_per_Mpc=kH_today,
                causal_lhs_2chi_star_Mpc=2.0 * chi_s, causal_rhs_2_eta_inf_plus_eta_star_Mpc=2.0 * (eta_i + eta_s),
                causal_check_pass=bool(2.0 * chi_s < 2.0 * (eta_i + eta_s)),
                eta_inf_over_eta_0=eta_i / eta_0)


# =====================================================================================
# (4) Monte Carlo of the endless chain
# =====================================================================================
def monte_carlo(rng, Ts=(0.05, 0.2, 0.5, 0.9, 0.99), nchain=20000, M=1000, beyond=200, P0s=(0.0, 100.0)):
    out = {}
    se_frac = np.sqrt(2.0 / nchain)
    for T in Ts:
        t = T * T
        N = 1.0 - t            # P_obs = 1
        Pstar = N / (1.0 - t)
        res_T = {"T": T, "t": t, "N": N, "P_star": Pstar, "M_laps_before_0": M}
        for P0 in P0s:
            R = np.sqrt(P0) * rng.standard_normal(nchain)
            nsteps = M + beyond
            Phist = np.empty(nsteps + 1)
            Phist[0] = np.mean(R * R)
            snaps = {}
            for j in range(1, nsteps + 1):
                R = T * R + np.sqrt(N) * rng.standard_normal(nchain)
                Phist[j] = np.mean(R * R)
                lap = j - M
                if lap in (0, 1, 3):
                    snaps[lap] = R.copy()
            j_arr = np.arange(nsteps + 1)
            pred = Pstar + t**j_arr * (P0 - Pstar)
            ok = pred > 0
            z = (Phist[ok] - pred[ok]) / (se_frac * pred[ok])
            P_lap0 = Phist[M]
            se0 = se_frac * P_lap0
            r1 = np.corrcoef(snaps[0], snaps[1])[0, 1]
            r3 = np.corrcoef(snaps[0], snaps[3])[0, 1]
            se_r1 = (1.0 - T**2) / np.sqrt(nchain)
            se_r3 = (1.0 - T**6) / np.sqrt(nchain)
            after = Phist[M:]
            z_after = (after - Pstar) / (se_frac * Pstar)
            checkpoints = [j for j in (0, 1, 2, 5, 10, 20, 50, 100, 200, 500, 1000) if j <= nsteps]
            key = "P0_%g" % P0
            res_T[key] = {
                "P_lap0": P_lap0, "P_lap0_se": se0, "P_lap0_minus_Pstar_in_se": (P_lap0 - Pstar) / se0,
                "lag1_corr": r1, "lag1_pred_T": T, "lag1_se": se_r1, "lag1_dev_in_se": (r1 - T) / se_r1,
                "lag3_corr": r3, "lag3_pred_T3": T**3, "lag3_se": se_r3, "lag3_dev_in_se": (r3 - T**3) / se_r3,
                "relax_max_abs_z_all_steps": float(np.max(np.abs(z))),
                "relax_rms_z_all_steps": float(np.sqrt(np.mean(z * z))),
                "relax_checkpoints": [{"steps_from_start": j, "P_ensemble": float(Phist[j]),
                                       "P_pred": float(pred[j]),
                                       "absdev_ensemble": float(abs(Phist[j] - Pstar)),
                                       "absdev_pred_tn": float(abs(pred[j] - Pstar))} for j in checkpoints],
                "laps_0_to_%d_max_abs_z" % beyond: float(np.max(np.abs(z_after))),
                "laps_0_to_%d_mean_P" % beyond: float(np.mean(after)),
            }
            res_T[key + "_Phist_every10"] = [float(v) for v in Phist[::10]]
        a, b = res_T["P0_0"]["P_lap0"], res_T["P0_100"]["P_lap0"]
        res_T["lap0_P_difference_between_starts"] = b - a
        res_T["lap0_P_difference_in_se"] = (b - a) / (se_frac * np.sqrt(a * a + b * b))
        res_T["laps_to_1pct_from_P0_100_pred"] = float(np.log(0.01 / 99.0) / np.log(t))
        out["T_%g" % T] = res_T
    return out


# =====================================================================================
# (5) quantum check, rank-one loop map
# =====================================================================================
OMEGA = np.array([[0.0, 1.0], [-1.0, 0.0]])


def rot(th):
    return np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])


def random_cov(rng, purity_one=False):
    """valid quantum covariance (vacuum = Id/2): (nu/2) R diag(e^r, e^-r) R^T, nu >= 1."""
    nu = 1.0 if purity_one else 1.0 + rng.exponential(1.0)
    r = rng.uniform(-2.0, 2.0)
    R = rot(rng.uniform(0, np.pi))
    return 0.5 * nu * R @ np.diag([np.exp(r), np.exp(-r)]) @ R.T


def quantum_check(rng, nex=200, niter=400):
    rows = []
    for i in range(nex):
        th = rng.uniform(0, 2 * np.pi)
        uhat = np.array([np.cos(th), np.sin(th)])
        uperp = np.array([-np.sin(th), np.cos(th)])
        mag = np.exp(rng.uniform(-1.0, 1.0))
        u = mag * uhat
        lam = rng.uniform(-0.95, 0.95)
        w = (lam / mag) * uhat + rng.normal(0.0, 1.0) * uperp
        K = np.outer(u, w)
        lam_chk = w @ u
        Y = random_cov(rng, purity_one=(i % 4 == 0))   # every 4th example on the CP boundary
        Hm = Y + 0.5j * (OMEGA - K @ OMEGA @ K.T)
        min_eig_cp = np.min(np.linalg.eigvalsh(Hm))
        Vstar = Y + K @ Y @ K.T / (1.0 - lam_chk**2)
        fp_resid = np.max(np.abs(K @ Vstar @ K.T + Y - Vstar))
        devs = []
        for V0 in (0.5 * np.eye(2), random_cov(rng)):
            V = V0.copy()
            for _ in range(niter):
                V = K @ V @ K.T + Y
            devs.append(np.max(np.abs(V - Vstar)))
        rows.append(dict(lam=lam_chk, min_eig_cp=min_eig_cp, fp_resid=fp_resid, dev_vac=devs[0], dev_rand=devs[1],
                         min_quadrature_noise=np.min(np.linalg.eigvalsh(Y)), detY=np.linalg.det(Y),
                         KOK_max=np.max(np.abs(K @ OMEGA @ K.T)),
                         Vstar_uncertainty_min_eig=np.min(np.linalg.eigvalsh(Vstar + 0.5j * OMEGA)),
                         Kmax=np.max(np.abs(K))))
    g = lambda key, f: float(f([r[key] for r in rows]))
    return dict(n_examples=nex, n_iter=niter,
                max_abs_lam=g("lam", lambda a: np.max(np.abs(a))),
                min_eig_HW_condition=g("min_eig_cp", np.min),
                max_fixed_point_residual=g("fp_resid", np.max),
                max_dev_from_vacuum=g("dev_vac", np.max),
                max_dev_from_random_state=g("dev_rand", np.max),
                max_dev_overall=float(max(max(r["dev_vac"], r["dev_rand"]) for r in rows)),
                min_over_examples_min_e_eTYe=g("min_quadrature_noise", np.min),
                min_detY=g("detY", np.min),
                max_abs_K_Omega_KT=g("KOK_max", np.max),
                min_eig_Vstar_uncertainty=g("Vstar_uncertainty_min_eig", np.min),
                max_abs_K_entry=g("Kmax", np.max),
                n_examples_on_CP_boundary=int(sum(1 for i in range(nex) if i % 4 == 0)))


# =====================================================================================
# (6) illustrative 2D field
# =====================================================================================
def illustrative_field(rng, p, Lbox=3000.0, Ngrid=512, Rs=15.0, klow=0.01, n_check=200):
    kx = 2.0 * np.pi * np.fft.fftfreq(Ngrid, d=Lbox / Ngrid)
    KX, KY = np.meshgrid(kx, kx, indexing="ij")
    kk = np.sqrt(KX**2 + KY**2)
    A = np.zeros_like(kk)
    nz = kk > 0
    A[nz] = (1.0 / kk[nz]) * np.exp(-0.5 * (kk[nz] * Rs)**2)  # sqrt(P), P ~ k^-2 (equal power per ln k in 2D)
    Tk = np.ones_like(kk)
    Tk[nz] = T_eh_full(kk[nz], p)
    noise = lambda: np.fft.fft2(rng.standard_normal((Ngrid, Ngrid)))
    fk = [A * noise()]
    for _ in range(2):
        fk.append(Tk * fk[-1] + np.sqrt(1.0 - Tk**2) * A * noise())
    maps = [np.fft.ifft2(f).real for f in fk]
    imag_max = max(float(np.max(np.abs(np.fft.ifft2(f).imag))) for f in fk)
    low = kk < klow
    lmaps = [np.fft.ifft2(np.where(low, f, 0.0)).real for f in fk]
    corr = lambda x, y: float(np.corrcoef(x.ravel(), y.ravel())[0, 1])
    w = A**2
    exp_all = float(np.sum(w * Tk) / np.sum(w))
    exp_low = float(np.sum((w * Tk)[low]) / np.sum(w[low]))
    res = dict(box_Mpc=Lbox, grid=Ngrid, smoothing_Mpc=Rs, k_lowpass_per_Mpc=klow,
               k_fundamental_per_Mpc=float(2 * np.pi / Lbox), k_nyquist_per_Mpc=float(np.pi * Ngrid / Lbox),
               n_modes_lowpass_excl_k0=int(np.sum(low & nz)),
               corr_lap_n_n1=corr(maps[0], maps[1]), corr_lap_n1_n2=corr(maps[1], maps[2]),
               corr_lap_n_n2=corr(maps[0], maps[2]),
               corr_low_n_n1=corr(lmaps[0], lmaps[1]), corr_low_n1_n2=corr(lmaps[1], lmaps[2]),
               corr_low_n_n2=corr(lmaps[0], lmaps[2]),
               population_corr_consecutive_all=exp_all, population_corr_consecutive_low=exp_low,
               population_corr_two_laps_all=float(np.sum(w * Tk**2) / np.sum(w)),
               population_corr_two_laps_low=float(np.sum((w * Tk**2)[low]) / np.sum(w[low])),
               max_imag_part=imag_max,
               var_ratio_lap_n1_over_n=float(maps[1].var() / maps[0].var()),
               var_ratio_lap_n2_over_n=float(maps[2].var() / maps[0].var()))
    # realization scatter of a single map pair: repeat one lap step on fresh realizations
    ca, cl = [], []
    for _ in range(n_check):
        f0 = A * noise()
        f1 = Tk * f0 + np.sqrt(1.0 - Tk**2) * A * noise()
        ca.append(corr(np.fft.ifft2(f0).real, np.fft.ifft2(f1).real))
        cl.append(corr(np.fft.ifft2(np.where(low, f0, 0.0)).real, np.fft.ifft2(np.where(low, f1, 0.0)).real))
    res.update(n_check_realizations=n_check,
               check_corr_all_mean=float(np.mean(ca)), check_corr_all_std=float(np.std(ca, ddof=1)),
               check_corr_low_mean=float(np.mean(cl)), check_corr_low_std=float(np.std(cl, ddof=1)))
    return maps, res


# =====================================================================================
# (7) large scales: high-precision EH full transfer
# =====================================================================================
def T_eh_full_mp(k, p):
    """the same EH98 full fit as T_eh_full, in mpmath arithmetic (for 1 - T^2 at tiny k)."""
    mpf = mpmath.mpf
    k = mpf(k)
    P = {key: mpf(v) for key, v in p.items()}
    fb = P["fb"]; fc = 1 - fb                     # exactly 1 - f_b, so T -> 1 without rounding offset

    def T0(alpha, beta):
        q = k / (mpf("13.41") * P["keq"])
        C = mpf("14.2") / alpha + 386 / (1 + mpf("69.9") * q**mpf("1.08"))
        L = mpmath.log(mpmath.e + mpf("1.8") * beta * q)
        return L / (L + C * q * q)

    ks = k * P["s"]
    f = 1 / (1 + (ks / mpf("5.4"))**4)
    Tc = f * T0(1, P["beta_c"]) + (1 - f) * T0(P["alpha_c"], P["beta_c"])
    s_t = P["s"] / (1 + (P["beta_node"] / ks)**3)**(mpf(1) / 3)
    x = k * s_t
    Tb = (T0(1, 1) / (1 + (ks / mpf("5.2"))**2)
          + P["alpha_b"] / (1 + (P["beta_b"] / ks)**3) * mpmath.exp(-(k / P["ksilk"])**mpf("1.4"))) * (mpmath.sin(x) / x)
    return fb * Tb + fc * Tc


def large_scales(p, chi):
    mpmath.mp.dps = 40
    one_m_T2 = lambda k: 1 - T_eh_full_mp(k, p)**2
    ks_exp = (1e-5, 1e-4, 4e-4, 1e-3, 2.5e-3, 1e-2)
    expo = {}
    for k in ks_exp:
        d = mpmath.diff(lambda lnk: mpmath.log(one_m_T2(mpmath.exp(lnk))), mpmath.log(k))
        expo["%g" % k] = float(d)
    # double-precision check of the exponent (central difference, step 1%)
    loc2 = lambda k: float((np.log(1 - T_eh_full(k * 1.01, p)**2) - np.log(1 - T_eh_full(k / 1.01, p)**2))
                           / (2 * np.log(1.01)))
    expo_dbl = {"%g" % k: loc2(k) for k in ks_exp}
    keq = p["keq"]
    lim6 = float(one_m_T2(1e-6) / (mpmath.mpf(1e-6) / keq)**2)
    lim7 = float(one_m_T2(1e-7) / (mpmath.mpf(1e-7) / keq)**2)
    lim6_dbl = float((1 - T_eh_full(1e-6, p)**2) / (1e-6 / keq)**2)
    k2 = 2.0 / chi
    As = np.exp(lnAs) / 1e10
    kpiv = 0.05
    pts = {"k2": k2, "1e-3": 1e-3, "pivot_0.05": kpiv}
    enh = {}
    for name, k in pts.items():
        omt2 = float(one_m_T2(k))
        enh[name] = dict(k_per_Mpc=k, T=float(T_eh_full_mp(k, p)), one_minus_T2=omt2, enhancement_1_over_1mT2=1.0 / omt2)
    ratio_q_p = enh["k2"]["enhancement_1_over_1mT2"] / enh["pivot_0.05"]["enhancement_1_over_1mT2"]
    memory = {"k2": enh["k2"]["enhancement_1_over_1mT2"], "1e-3": enh["1e-3"]["enhancement_1_over_1mT2"]}
    req = {}
    for name, k in (("k2", k2), ("1e-4", 1e-4), ("1e-3", 1e-3)):
        omt2 = float(one_m_T2(k))
        req[name] = dict(k_per_Mpc=k, N_over_DeltaR2=omt2, N_over_As=omt2 * (k / kpiv)**(n_s - 1.0))
    return dict(k_eq_per_Mpc=keq, k2_per_Mpc=k2, A_s=As, k_pivot_per_Mpc=kpiv,
                local_exponent_dln_1mT2_dlnk=expo, local_exponent_double_precision_check=expo_dbl,
                limit_1mT2_over_k_keq_sq_at_1em6=lim6, limit_1mT2_over_k_keq_sq_at_1em7=lim7,
                limit_at_1em6_double_precision=lim6_dbl,
                enhancement=enh, enhancement_ratio_quadrupole_over_pivot=ratio_q_p,
                memory_time_laps=memory, required_N=req)


# =====================================================================================
# (8) growth and nonlinearity
# =====================================================================================
OM_L_NORAD = 1.0 - Om_m      # flat, radiation ignored for the growth integral


def E_norad(a):
    return np.sqrt(Om_m / a**3 + OM_L_NORAD)


def D_growth(a):
    """D(a) = (5/2) Om_m E(a) int_0^a da'/(a'E)^3, no radiation; D -> a in matter domination."""
    integ = lambda x: 1.0 / (x * E_norad(x))**3
    if np.isinf(a):
        I = quad(integ, 0.0, 1.0, limit=400, epsabs=0, epsrel=1e-12)[0] + \
            quad(lambda u: integ(1.0 / u) / u**2, 0.0, 1.0, limit=400, epsabs=0, epsrel=1e-12)[0]
        return 2.5 * Om_m * np.sqrt(OM_L_NORAD) * I
    I = quad(integ, 0.0, a, limit=400, epsabs=0, epsrel=1e-12)[0]
    return 2.5 * Om_m * E_norad(a) * I


def growth_ode_check(a_end=(1.0, 1e3)):
    """D'' + (2 + dlnE/dlna) D' - (3/2) Om_m(a) D = 0 in x = ln a, no radiation, from a = 1e-6 with D = a."""
    def rhs(x, y):
        a = np.exp(x)
        E2 = Om_m / a**3 + OM_L_NORAD
        dlnE = -1.5 * Om_m / a**3 / E2
        Omm_a = Om_m / a**3 / E2
        return [y[1], -(2.0 + dlnE) * y[1] + 1.5 * Omm_a * y[0]]
    a0 = 1e-6
    sol = solve_ivp(rhs, (np.log(a0), np.log(max(a_end))), [a0, a0], t_eval=np.log(a_end),
                    rtol=1e-11, atol=1e-16, method="DOP853")
    return dict(zip(a_end, sol.y[0]))


def tophat(x):
    return 3.0 * (np.sin(x) - x * np.cos(x)) / x**3


def growth_and_nonlinearity(p):
    D1 = D_growth(1.0)
    Dinf = D_growth(np.inf)
    ode = growth_ode_check()
    As = np.exp(lnAs) / 1e10
    lnk = np.linspace(np.log(1e-6), np.log(1e3), 400001)
    kk = np.exp(lnk)
    base = (4.0 / 25.0) * (kk * DH)**4 / Om_m**2 * T_eh_full(kk, p)**2 * As * (kk / 0.05)**(n_s - 1.0)  # / D^2
    R8 = 8.0 / h
    s8sq = simpson(base * D1**2 * tophat(kk * R8)**2, x=lnk)
    sigma8 = float(np.sqrt(s8sq))
    Delta2 = lambda k, D: (4.0 / 25.0) * (k * DH)**4 / Om_m**2 * float(T_eh_full(k, p))**2 * As * (k / 0.05)**(n_s - 1.0) * D * D
    crossings = {}
    kg = np.logspace(-4, 2, 60001)
    bg_ = (4.0 / 25.0) * (kg * DH)**4 / Om_m**2 * T_eh_full(kg, p)**2 * As * (kg / 0.05)**(n_s - 1.0)
    for lab, D in (("today", D1), ("future_infinity", Dinf)):
        for target in (0.1, 1.0):
            v = bg_ * D * D - target
            idx = np.where(np.sign(v[:-1]) != np.sign(v[1:]))[0]
            i = idx[0]
            kr = brentq(lambda lk: Delta2(np.exp(lk), D) - target, np.log(kg[i]), np.log(kg[i + 1]), xtol=1e-14)
            crossings["%s_Delta2_%g" % (lab, target)] = dict(k_per_Mpc=float(np.exp(kr)), k_h_per_Mpc=float(np.exp(kr) / h),
                                                           n_sign_changes_1em4_to_1e2=int(idx.size))
    return dict(method="integral D = (5/2) Om_m E int da/(aE)^3, flat LCDM, radiation ignored (Omega_L = 1 - Omega_m)",
                Omega_L_used=OM_L_NORAD, D_1=D1, D_inf=Dinf, D_inf_over_D_1=Dinf / D1,
                ode_check_D_1=float(ode[1.0]), ode_check_D_a1e3=float(ode[1e3]),
                ode_rel_diff_D_1=float(ode[1.0] / D1 - 1.0), ode_rel_diff_a1e3_vs_D_inf=float(ode[1e3] / Dinf - 1.0),
                D_at_a1e3_integral=D_growth(1e3),
                A_s=As, R8_Mpc=R8, sigma8_today=sigma8, sigma8_Planck2018=0.811,
                sigma8_ratio_to_Planck=sigma8 / 0.811, sigma8_future_infinity=sigma8 * Dinf / D1,
                nonlinear_wavenumbers=crossings)


# =====================================================================================
# (9) a literal circle of L aeons
# =====================================================================================
def circle_of_aeons(rng, Ls=(1, 3, 10), Ts=(0.5, 0.9, 0.99), nreal=200000, N=1.0):
    out = {}
    for L in Ls:
        for T in Ts:
            A = np.eye(L)
            for n in range(L):
                A[n, (n - 1) % L] -= T              # R_n - T R_{n-1} = xi_{n-1}, indices mod L
            xi = np.sqrt(N) * rng.standard_normal((L, nreal))
            R = np.linalg.solve(A, xi)
            resid = float(np.max(np.abs(A @ R - xi)))
            per_real = np.mean(R * R, axis=0)
            P_mc = float(np.mean(per_real))
            se = float(np.std(per_real, ddof=1) / np.sqrt(nreal))
            P_cf = N * (1.0 + T**L) / ((1.0 - T * T) * (1.0 - T**L))
            Pstar = N / (1.0 - T * T)
            out["L%d_T%g" % (L, T)] = dict(L=L, T=T, N=N, P_closed_form=P_cf, P_MC=P_mc, P_MC_se=se,
                                            MC_dev_in_se=(P_mc - P_cf) / se, P_star_endless=Pstar,
                                            ratio_closed_form_to_Pstar=P_cf / Pstar, ratio_MC_to_Pstar=P_mc / Pstar,
                                            ratio_formula_1pTL_over_1mTL=(1.0 + T**L) / (1.0 - T**L),
                                            max_solve_residual=resid, n_realizations=nreal)
    return out


# =====================================================================================
# (10) causal past
# =====================================================================================
def causal_past(bg):
    eta_s, eta_0, eta_i, chi = bg["eta_star_Mpc"], bg["eta_0_Mpc"], bg["eta_inf_Mpc"], bg["chi_star_Mpc"]
    eta_ov = eta_i + eta_s - chi
    res = dict(eta_overlap_prev_aeon_Mpc=eta_ov, eta_overlap_over_eta_inf=eta_ov / eta_i,
               lookback_into_prev_aeon_eta_inf_minus_eta_ov_Mpc=eta_i - eta_ov,
               condition_lhs_eta_inf_Mpc=eta_i, condition_rhs_eta_0_minus_2eta_star_Mpc=eta_0 - 2.0 * eta_s,
               condition_margin_Mpc=eta_i - (eta_0 - 2.0 * eta_s),
               condition_pass=bool(eta_i > eta_0 - 2.0 * eta_s))
    if eta_ov > 0:
        a_ov = brentq(lambda a: eta_of_a(a) - eta_ov, 1e-8, 1e4, xtol=1e-15, rtol=1e-13)
        res.update(a_overlap_prev_aeon=a_ov, z_overlap_prev_aeon=1.0 / a_ov - 1.0,
                   eta_check_Mpc=eta_of_a(a_ov))
    return res


# =====================================================================================
def main():
    rng = np.random.default_rng(SEED)
    out = {"seed": SEED, "inputs": dict(H0_kms=H0_kms, Om_m=Om_m, obh2=obh2, och2=och2, n_s=n_s, ln1e10As=lnAs,
                                        T_cmb=T_cmb, Neff=Neff, z_star=z_star, c2_seam=C2_SEAM, dtau_seam_Mpc=DTAU_SEAM)}

    # ---------------- (1) ----------------
    p = eh_parameters()
    print("# (1) Eisenstein & Hu 1998 parameters")
    for key in ("om", "fb", "zeq", "keq", "zd", "Rd", "Req", "s", "ksilk", "alpha_c", "beta_c", "alpha_b",
                "beta_node", "beta_b", "s_nw", "alpha_Gamma"):
        print("  %-12s %.6g" % (key, p[key]))
    print("  note: EH uses Omega_0 h^2 = obh2 + och2 = %.5f; background Omega_m h^2 = %.5f (Planck incl. nu)"
          % (p["om"], Om_m * h * h))
    kgrid = np.logspace(-5, 1, 200001)
    Tf, Tn = T_eh_full(kgrid, p), T_eh_nowiggle(kgrid, p)
    ksmall = np.array([1e-7, 1e-6, 1e-5])
    one_minus_small_f = 1.0 - T_eh_full(ksmall, p)
    one_minus_small_n = 1.0 - T_eh_nowiggle(ksmall, p)
    kfit = np.logspace(-5, -4, 41)
    slope_f, icpt_f = np.polyfit(np.log(kfit), np.log(1.0 - T_eh_full(kfit, p)), 1)
    slope_n, icpt_n = np.polyfit(np.log(kfit), np.log(1.0 - T_eh_nowiggle(kfit, p)), 1)
    res_f = np.max(np.abs(np.log(1.0 - T_eh_full(kfit, p)) - (slope_f * np.log(kfit) + icpt_f)))
    # local slopes at the ends of the fit window
    loc = lambda f, k: (np.log(1 - f(k * 1.01, p)) - np.log(1 - f(k / 1.01, p))) / (2 * np.log(1.01))
    ratio = Tf / Tn
    band = (kgrid >= 0.01) & (kgrid <= 0.5)
    mono = bool(np.all(np.diff(Tn) < 0))
    nincr_full = int(np.sum(np.diff(Tf) > 0))
    s1 = dict(max_T_full=float(np.max(Tf)), k_at_max_T_full=float(kgrid[np.argmax(Tf)]),
              max_T_nowiggle=float(np.max(Tn)), k_at_max_T_nowiggle=float(kgrid[np.argmax(Tn)]),
              T_full_le_1_everywhere=bool(np.all(Tf <= 1.0)), T_nw_le_1_everywhere=bool(np.all(Tn <= 1.0)),
              min_T_full=float(np.min(Tf)), min_T_nowiggle=float(np.min(Tn)),
              one_minus_T_full_at_k_1em7_1em6_1em5=[float(v) for v in one_minus_small_f],
              one_minus_T_nw_at_k_1em7_1em6_1em5=[float(v) for v in one_minus_small_n],
              slope_one_minus_T_full_1em5_to_1em4=float(slope_f), slope_one_minus_T_nw_1em5_to_1em4=float(slope_n),
              fit_max_log_residual_full=float(res_f),
              local_slope_full_at_1em5=float(loc(T_eh_full, 1e-5)), local_slope_full_at_1em4=float(loc(T_eh_full, 1e-4)),
              local_slope_nw_at_1em5=float(loc(T_eh_nowiggle, 1e-5)), local_slope_nw_at_1em4=float(loc(T_eh_nowiggle, 1e-4)),
              wiggle_ratio_full_over_nw_max_0p01_0p5=float(np.max(ratio[band])),
              wiggle_ratio_full_over_nw_min_0p01_0p5=float(np.min(ratio[band])),
              nowiggle_monotone_decreasing=mono, n_increasing_steps_full_grid=nincr_full,
              sound_horizon_eq6_Mpc=p["s"], sound_horizon_eq26_Mpc=p["s_nw"],
              n_grid_points=int(kgrid.size))
    print("  max T full      = %.15f at k = %.3e   (T<=1 everywhere: %s)"
          % (s1["max_T_full"], s1["k_at_max_T_full"], s1["T_full_le_1_everywhere"]))
    print("  max T no-wiggle = %.15f at k = %.3e   (T<=1 everywhere: %s)"
          % (s1["max_T_nowiggle"], s1["k_at_max_T_nowiggle"], s1["T_nw_le_1_everywhere"]))
    print("  1-T full at k=1e-7,1e-6,1e-5: %s" % ", ".join("%.4e" % v for v in one_minus_small_f))
    print("  1-T nw   at k=1e-7,1e-6,1e-5: %s" % ", ".join("%.4e" % v for v in one_minus_small_n))
    print("  power of k in 1-T (fit 1e-5..1e-4): full %.4f, no-wiggle %.4f (max log resid full %.2e)"
          % (slope_f, slope_n, res_f))
    print("  local slope full at 1e-5 / 1e-4: %.4f / %.4f ; no-wiggle %.4f / %.4f"
          % (s1["local_slope_full_at_1em5"], s1["local_slope_full_at_1em4"],
             s1["local_slope_nw_at_1em5"], s1["local_slope_nw_at_1em4"]))
    print("  full/no-wiggle ratio on 0.01..0.5 Mpc^-1: min %.4f max %.4f"
          % (s1["wiggle_ratio_full_over_nw_min_0p01_0p5"], s1["wiggle_ratio_full_over_nw_max_0p01_0p5"]))
    print("  no-wiggle monotone decreasing: %s ; full: %d increasing steps on the grid (BAO)" % (mono, nincr_full))
    print("  sound horizon: Eq.6 %.3f Mpc, Eq.26 %.3f Mpc" % (p["s"], p["s_nw"]))
    out["eh_parameters"] = {k_: float(v) for k_, v in p.items()}
    out["transfer_checks"] = s1

    # ---------------- (3) background (needed for ell) ----------------
    bg = background()
    print("# (3) background conformal times (radiation included)")
    for key in ("Om_r", "Om_L", "eta_star_Mpc", "eta_0_Mpc", "eta_inf_Mpc", "chi_star_Mpc", "eta_inf_minus_eta_0_Mpc",
                "eta_inf_over_eta_0", "a_at_min_aH", "z_at_min_aH", "kH_min_per_Mpc", "ell_kH_min", "kH_today_per_Mpc",
                "causal_lhs_2chi_star_Mpc", "causal_rhs_2_eta_inf_plus_eta_star_Mpc", "causal_check_pass"):
        print("  %-40s %s" % (key, ("%.6g" % bg[key]) if not isinstance(bg[key], bool) else bg[key]))
    out["background"] = bg
    chi = bg["chi_star_Mpc"]

    # ---------------- (2) table ----------------
    print("# (2) loop table (full EH transfer; seam correction c2 (k dtau)^2 separately)")
    print("  %-9s %-10s %-10s %-10s %-10s %-9s %-10s" % ("k[1/Mpc]", "T", "corr", "1-T^2", "N/P_obs", "ell", "seam corr"))
    table = []
    for k in (1e-4, 2e-4, 1e-3, 2e-3, 5e-3, 1e-2, 2e-2, 0.05, 0.1, 0.2):
        T = float(T_eh_full(k, p)); Tnw = float(T_eh_nowiggle(k, p)); sc = float(seam_factor_correction(k))
        row = dict(k_per_Mpc=k, T_full=T, T_nowiggle=Tnw, lap_correlation=T, fresh_fraction=1 - T * T,
                   N_over_Pobs=1 - T * T, ell=k * chi, seam_correction=sc, T_loop_including_seam=T * (1 - sc))
        table.append(row)
        print("  %-9.0e %-10.6f %-10.6f %-10.4e %-10.4e %-9.2f %-10.2e" % (k, T, T, 1 - T * T, 1 - T * T, k * chi, sc))
    out["loop_table"] = table

    # ---------------- (4) Monte Carlo ----------------
    print("# (4) Monte Carlo of the endless chain (20000 chains, P_obs = 1)")
    mc = monte_carlo(rng)
    for key, r in mc.items():
        for P0 in ("P0_0", "P0_100"):
            q = r[P0]
            print("  T=%-5g %-7s P(lap0)=%.4f +- %.4f (dev %.2f se) | lag1 %.4f vs T %.4f (%.2f se) | lag3 %.4f vs T^3 %.5f (%.2f se)"
                  " | relax max|z| %.2f rms %.2f | laps 0..200 max|z| %.2f mean P %.4f"
                  % (r["T"], P0, q["P_lap0"], q["P_lap0_se"], q["P_lap0_minus_Pstar_in_se"], q["lag1_corr"], r["T"],
                     q["lag1_dev_in_se"], q["lag3_corr"], r["T"]**3, q["lag3_dev_in_se"], q["relax_max_abs_z_all_steps"],
                     q["relax_rms_z_all_steps"], q["laps_0_to_200_max_abs_z"], q["laps_0_to_200_mean_P"]))
        print("          lap-0 power difference (start 100 minus start 0) = %.4f (%.2f se); predicted laps to 1%% from P0=100: %.1f"
              % (r["lap0_P_difference_between_starts"], r["lap0_P_difference_in_se"], r["laps_to_1pct_from_P0_100_pred"]))
        cps = r["P0_100"]["relax_checkpoints"]
        print("          relaxation from P0=100, |P_n - P*| ensemble vs t^n|P0-P*|: "
              + "; ".join("n=%d %.4g/%.4g" % (c_["steps_from_start"], c_["absdev_ensemble"], c_["absdev_pred_tn"])
                          for c_ in cps[:7]))
    out["monte_carlo"] = mc

    # ---------------- (5) quantum ----------------
    print("# (5) quantum check, rank-one loop maps")
    qc = quantum_check(rng)
    for key, v in qc.items():
        print("  %-36s %.6g" % (key, v))
    out["quantum_check"] = qc

    # ---------------- (6) figure ----------------
    print("# (6) illustrative 2D field (illustration, not a test)")
    maps, fr = illustrative_field(rng, p)
    for key, v in fr.items():
        print("  %-36s %.6g" % (key, v))
    out["illustration_2d"] = fr
    out["illustration_2d_notes"] = (
        "population_corr_* = sum P T / sum P over the box's modes (infinite-volume ratio); "
        "check_corr_*_mean +- check_corr_*_std = mean +- sd over n_check_realizations fresh realizations "
        "(the finite-box expectation); corr_lap_* / corr_low_* = the single realization in the figure.")

    # ---------------- (7) large scales ----------------
    print("# (7) large scales (full EH, 40-digit mpmath; double-precision check in brackets)")
    ls = large_scales(p, chi)
    print("  local exponent dln(1-T^2)/dln k:")
    for kk_, v in ls["local_exponent_dln_1mT2_dlnk"].items():
        print("    k = %-7s %.6f   [double %.6f]" % (kk_, v, ls["local_exponent_double_precision_check"][kk_]))
    print("  (1-T^2)/(k/k_eq)^2 at k=1e-6: %.6f ; at 1e-7: %.6f ; double at 1e-6: %.6f   (k_eq = %.6g Mpc^-1)"
          % (ls["limit_1mT2_over_k_keq_sq_at_1em6"], ls["limit_1mT2_over_k_keq_sq_at_1em7"],
             ls["limit_at_1em6_double_precision"], ls["k_eq_per_Mpc"]))
    for name, e in ls["enhancement"].items():
        print("  %-11s k = %.5e  T = %.8f  1-T^2 = %.5e  enhancement 1/(1-T^2) = %.6g"
              % (name, e["k_per_Mpc"], e["T"], e["one_minus_T2"], e["enhancement_1_over_1mT2"]))
    print("  enhancement ratio quadrupole / pivot = %.6g" % ls["enhancement_ratio_quadrupole_over_pivot"])
    print("  memory time 1/(1-T^2) [laps]: k_2 %.6g ; k = 1e-3 %.6g" % (ls["memory_time_laps"]["k2"], ls["memory_time_laps"]["1e-3"]))
    print("  A_s = %.6e" % ls["A_s"])
    for name, r in ls["required_N"].items():
        print("  required N for P*=P_obs at %-5s (k = %.5e): N/Delta^2_R = %.5e, N/A_s = %.5e"
              % (name, r["k_per_Mpc"], r["N_over_DeltaR2"], r["N_over_As"]))
    out["large_scales"] = ls

    # ---------------- (8) growth ----------------
    print("# (8) growth and nonlinearity (%s)" % "growth integral, radiation ignored")
    gr = growth_and_nonlinearity(p)
    for key in ("Omega_L_used", "D_1", "D_inf", "D_inf_over_D_1", "D_at_a1e3_integral", "ode_check_D_1", "ode_check_D_a1e3",
                "ode_rel_diff_D_1", "ode_rel_diff_a1e3_vs_D_inf", "A_s", "R8_Mpc", "sigma8_today", "sigma8_Planck2018",
                "sigma8_ratio_to_Planck", "sigma8_future_infinity"):
        print("  %-30s %.8g" % (key, gr[key]))
    for key, r in gr["nonlinear_wavenumbers"].items():
        print("  %-28s k = %.5f Mpc^-1 = %.5f h/Mpc  (sign changes on 1e-4..1e2: %d)"
              % (key, r["k_per_Mpc"], r["k_h_per_Mpc"], r["n_sign_changes_1em4_to_1e2"]))
    out["growth"] = gr

    # ---------------- (9) circle of L aeons ----------------
    print("# (9) literal circle of L aeons, N = 1, 200000 realizations")
    ca_ = circle_of_aeons(rng)
    for key, r in ca_.items():
        print("  L=%-3d T=%-5g closed %.6f  MC %.6f +- %.6f (%.2f se)  P* %.4f  ratio closed/P* %.6f  MC/P* %.6f  solve resid %.1e"
              % (r["L"], r["T"], r["P_closed_form"], r["P_MC"], r["P_MC_se"], r["MC_dev_in_se"], r["P_star_endless"],
                 r["ratio_closed_form_to_Pstar"], r["ratio_MC_to_Pstar"], r["max_solve_residual"]))
    l1 = {}
    for name, e in ls["enhancement"].items():
        T_ = e["T"]
        l1[name] = dict(k_per_Mpc=e["k_per_Mpc"], T=T_, ratio_L1_1pT_over_1mT=(1.0 + T_) / (1.0 - T_))
        print("  L=1 ratio (1+T)/(1-T) at %-11s (k = %.5e, T = %.8f): %.6g" % (name, e["k_per_Mpc"], T_, l1[name]["ratio_L1_1pT_over_1mT"]))
    out["circle_of_aeons"] = dict(monte_carlo=ca_, L1_ratio_at_scales=l1)

    # ---------------- (10) causal past ----------------
    print("# (10) causal past: overlap of antipodal last-scattering past light cones in the previous aeon")
    cp = causal_past(bg)
    for key, v in cp.items():
        print("  %-48s %s" % (key, ("%.8g" % v) if not isinstance(v, bool) else v))
    out["causal_past"] = cp

    fig, axs = plt.subplots(2, 2, figsize=(11.5, 10.5), constrained_layout=True)
    ax = axs[0, 0]
    kp = np.logspace(-5, 1, 2000)
    Tfp, Tnp = T_eh_full(kp, p), T_eh_nowiggle(kp, p)
    ax.loglog(kp, Tfp, lw=1.8, label=r"$T_m(k)$, EH98 full (BAO)")
    ax.loglog(kp, Tnp, lw=1.4, ls="--", label=r"$T_m(k)$, EH98 no-wiggle")
    ax.loglog(kp, 1.0 - Tfp**2, lw=1.8, label=r"fresh fraction $1-T^2 = N/P_{\rm obs}$")
    ax.axvline(bg["kH_min_per_Mpc"], color="0.5", lw=0.8, ls=":")
    ax.text(bg["kH_min_per_Mpc"] * 1.15, 1e-6, r"$k_{H,\min}$", color="0.4", fontsize=9)
    ax.axvline(p["keq"], color="0.5", lw=0.8, ls=":")
    ax.text(p["keq"] * 1.15, 1e-6, r"$k_{\rm eq}$", color="0.4", fontsize=9)
    ax.set_xlim(1e-5, 10); ax.set_ylim(1e-9, 2.0)
    ax.set_xlabel(r"$k$ [Mpc$^{-1}$]"); ax.set_ylabel("transfer / fraction")
    ax.legend(fontsize=8.5, loc="lower right")
    sec = ax.secondary_xaxis("top", functions=(lambda k: k * chi, lambda l: l / chi))
    sec.set_xlabel(r"multipole $\ell \approx k\,\chi_*$  ($\chi_*$ = %.0f Mpc)" % chi)
    ax.set_title("(a) loop transfer and required regeneration", fontsize=10)
    vmax = max(np.max(np.abs(m / maps[0].std())) for m in maps)
    for i, (m, ttl) in enumerate(zip(maps, ("lap n", "lap n+1", "lap n+2"))):
        a_ = axs.flat[i + 1]
        im = a_.imshow(m.T / maps[0].std(), origin="lower", extent=[0, 3000, 0, 3000], cmap="RdBu_r",
                       vmin=-vmax, vmax=vmax)
        a_.set_title("(%s) %s" % ("bcd"[i], ttl), fontsize=10)
        a_.set_xlabel("Mpc"); a_.set_ylabel("Mpc")
    fig.colorbar(im, ax=[axs[0, 1], axs[1, 0], axs[1, 1]], shrink=0.6, label=r"field / $\sigma$(lap n)")
    axs[0, 1].text(0.02, 0.02, "ILLUSTRATION, not a test", transform=axs[0, 1].transAxes, fontsize=8,
                   bbox=dict(fc="white", alpha=0.8, lw=0))
    fig.suptitle("Recurrence without repetition: 2D Gaussian field, 3000 Mpc box, carried lap to lap by "
                 r"$f_{n+1}=T f_n+\sqrt{1-T^2}\,g_n$" "\n"
                 "ILLUSTRATION (not a test). Consecutive-lap pixel correlation in this map %.2f (all k), %.2f (k < 0.01 Mpc$^{-1}$);"
                 "\n" r"over %d realizations %.2f $\pm$ %.2f (all k), %.2f $\pm$ %.2f (k < 0.01 Mpc$^{-1}$)"
                 % (fr["corr_lap_n_n1"], fr["corr_low_n_n1"], fr["n_check_realizations"],
                    fr["check_corr_all_mean"], fr["check_corr_all_std"],
                    fr["check_corr_low_mean"], fr["check_corr_low_std"]), fontsize=10)
    figpath = os.path.join(FIG, "statistical_loop.png")
    fig.savefig(figpath, dpi=140, bbox_inches="tight")
    print("# figure saved: %s" % figpath)
    # the three-aeon illustration is no longer used in the paper, so it is not copied there

    with open(os.path.join(RES, "statistical_loop.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/statistical_loop.json")


if __name__ == "__main__":
    main()
