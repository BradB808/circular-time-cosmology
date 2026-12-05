"""
massive_cylinder_stress.py — Renormalised stress-energy tensor <T_mu_nu> for a MASSIVE
scalar field on 4D Minkowski spacetime (signature -,+,+,+) with the timelike
identification t ~ t + T ("timelike cylinder": every point lies on a CTC), in the
adapted Minkowski vacuum (method-of-images state), following the massive extension of
Tanaka & Hiscock PRD 52, 4503 (1995) with the corrected TIMELIKE branch of the
Minkowski Hadamard function.

State / prescription
--------------------
G1_cyl(x,x') = Sum_n G1_Mink(Dt + nT, Dx); renormalisation = drop n = 0.  Every image
separation at coincidence is purely timelike (tau_n = |n| T), so only the timelike
branch of the massive Minkowski Hadamard function enters:

    G1_Mink(timelike, tau) = m Y_1(m tau) / (4 pi tau)        [Bessel-Y, NOT the I_1
                                                               printed in T&H Eq. (6)]

This branch is fixed by the Wightman i-epsilon (t -> t - i eps): K_1(m s)/s continued
through s = eps + i tau gives -(pi/2) H_1^(2)(m tau) per operator ordering (A&S 9.6.4),
and the Hadamard (symmetric) combination keeps only the Y_1 part.  The i-eps
prescription is load-bearing for BRANCH SELECTION only: the resulting image sums have
an oscillatory n^{-3/2} envelope and are ABSOLUTELY convergent for every m > 0 — no
Abel/zeta summation is needed.  (This script nevertheless cross-checks an
epsilon-damped Abel sum extrapolated eps -> 0 against the plain sum, to demonstrate
prescription-independence.)

Closed forms evaluated (z_n = n m T; xi-independent by homogeneity):

    <phi^2>_ren = (m^2/(4 pi)) Sum_{n>=1} Y_1(z_n)/z_n
    rho = <T_tt> = (m^4/(4 pi)) Sum_{n>=1} [ Y_1(z_n)/z_n - 3 Y_2(z_n)/z_n^2 ]
    p   = <T_xx> = -(m^4/(4 pi)) Sum_{n>=1} Y_2(z_n)/z_n^2

Checks performed (all executed, nothing quoted from elsewhere):
  A. massless benchmark: rho -> pi^2/(30 T^4), p -> pi^2/(90 T^4) at mT = 1e-4
     (6+ significant figures), plus the small-mT correction coefficient m^2/(24 T^2).
  B. prescription check: Abel (eps-damped, Neville-extrapolated eps->0) sum agrees
     with the plain absolutely-convergent sum.
  C. independent per-image check: the timelike Hadamard value m Y_1(m tau)/(4 pi tau)
     is recovered from the regularized MODE INTEGRAL
     (1/2 pi^2) Int_m^inf dw sqrt(w^2-m^2) cos(w tau) e^{-eps w}, extrapolated eps->0,
     by plain Simpson quadrature (no Bessel identities used).  Also the A&S 9.6.4
     branch identity K_1(i x) = -(pi/2) H_1^(2)(x) is verified with mpmath, and the
     exponential blow-up of the I_1 branch printed in T&H Eq. (6) is exhibited.
  D. independent stress check: T_tt, T_xx recomputed by finite-difference
     point-splitting of the image-sum G1 (no Y_2 reduction, no Klein-Gordon identity)
     at m = 0.7 and m = 2.3, T = 1; trace identity -rho + 3p = -m^2 <phi^2>.
  E. grid of rho/rho_massless over mT in [1e-3, 1e3]; envelope measured at the
     resonances mT = 2 pi k and fitted -> exponent, compared with the analytic
     asymptote rho_env = zeta(3/2) m^{5/2} / (4 pi^{3/2} T^{3/2}).
  F. cosmological numbers for T = L0/c (L0 from circular_time_magnitude.json) with
     m = 0.05 eV (lightest neutrino scale) and m = 511 keV (electron).

Run:  python massive_cylinder_stress.py
"""

import json
import math
import os

import numpy as np
from scipy.integrate import simpson
from scipy.special import y1 as bessel_y1, yn as bessel_yn, iv as bessel_iv
import mpmath as mp

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS_JSON = os.path.join(HERE, "results", "massive_cylinder_stress.json")
FIGURE_PNG = os.path.join(HERE, "figures", "massive_cylinder_stress.png")

RHO0_COEF = math.pi**2 / 30.0   # rho_massless * T^4
P0_COEF = math.pi**2 / 90.0     # p_massless   * T^4

# physical constants (CODATA 2018)
HBAR_C_EV_M = 1.973269804e-7    # hbar*c in eV*m
J_PER_EV = 1.602176634e-19      # J per eV


# ----------------------------------------------------------------------------
# image-sum machinery (dimensionless: everything is a function of a = m*T)
# ----------------------------------------------------------------------------
def image_terms(a, nmax):
    """Per-image summands for (rho, p, phi^2) sums, n = 1..nmax, z = n a.

    rho  = (m^4/4pi) * sum t_rho ;  p = (m^4/4pi) * sum t_p ;
    phi2 = (m^2/4pi) * sum t_phi.
    """
    n = np.arange(1, nmax + 1, dtype=np.float64)
    z = n * a
    y1v = bessel_y1(z)
    y2v = bessel_yn(2, z)
    t_rho = y1v / z - 3.0 * y2v / z**2
    t_p = -y2v / z**2
    t_phi = y1v / z
    return n, t_rho, t_p, t_phi


def window_sum(terms, a):
    """Sum an absolutely-convergent oscillatory series by averaging the partial sums
    over a trailing window spanning several oscillation periods (period in n is
    2 pi / a).  Returns (value, drift_error_estimate)."""
    csum = np.cumsum(terms)
    nmax = csum.size
    period = int(math.ceil(2.0 * math.pi / a))
    w = int(min(nmax // 2, max(4 * period, 2000)))
    w = max(w, 10)
    win = csum[-w:]
    val = float(win.mean())
    drift = abs(float(win[w // 2:].mean()) - float(win[:w // 2].mean()))
    return val, drift


def choose_nmax(a):
    return int(max(60_000, min(2_500_000, 120.0 / a)))


def ratios_at(a, nmax=None):
    """Return dict with R_rho = rho/rho_massless, R_p = p/p_massless, phi2*T^2,
    and drift-error estimates, at mT = a (units T = 1, m = a)."""
    if nmax is None:
        nmax = choose_nmax(a)
    _, t_rho, t_p, t_phi = image_terms(a, nmax)
    S_rho, e_rho = window_sum(t_rho, a)
    S_p, e_p = window_sum(t_p, a)
    S_phi, e_phi = window_sum(t_phi, a)
    pref = a**4 / (4.0 * math.pi)          # m^4/(4 pi) with T = 1
    rho = pref * S_rho
    p = pref * S_p
    phi2 = a**2 / (4.0 * math.pi) * S_phi  # m^2/(4 pi)
    return {
        "a": a, "nmax": nmax,
        "rho": rho, "p": p, "phi2": phi2,
        "R_rho": rho / RHO0_COEF, "R_p": p / P0_COEF,
        "err_R_rho": pref * e_rho / RHO0_COEF,
        "err_R_p": pref * e_p / P0_COEF,
    }


def stress_closed(m, T, nmax=2_000_000):
    """Dimensionful rho, p, <phi^2> from the closed-form image sums."""
    a = m * T
    _, t_rho, t_p, t_phi = image_terms(a, nmax)
    S_rho, _ = window_sum(t_rho, a)
    S_p, _ = window_sum(t_p, a)
    S_phi, _ = window_sum(t_phi, a)
    return (m**4 / (4 * math.pi) * S_rho,
            m**4 / (4 * math.pi) * S_p,
            m**2 / (4 * math.pi) * S_phi)


# ----------------------------------------------------------------------------
# Abel (epsilon-damped) prescription, Neville-extrapolated eps -> 0
# ----------------------------------------------------------------------------
def neville_at_zero(xs, ys):
    ys = [float(v) for v in ys]
    xs = list(xs)
    k = len(xs)
    for j in range(1, k):
        for i in range(k - j):
            ys[i] = (ys[i] * (0.0 - xs[i + j]) - ys[i + 1] * (0.0 - xs[i])) / (xs[i] - xs[i + j])
    return ys[0]


def abel_ratios_at(a, eps0=0.02, levels=6):
    eps_list = [eps0 / 2**j for j in range(levels)]
    nmax = int(45.0 / eps_list[-1]) + 1
    n, t_rho, t_p, _ = image_terms(a, nmax)
    S_rho_vals, S_p_vals = [], []
    for eps in eps_list:
        damp = np.exp(-eps * n)
        S_rho_vals.append(float(np.sum(t_rho * damp)))
        S_p_vals.append(float(np.sum(t_p * damp)))
    S_rho = neville_at_zero(eps_list, S_rho_vals)
    S_p = neville_at_zero(eps_list, S_p_vals)
    pref = a**4 / (4.0 * math.pi)
    return pref * S_rho / RHO0_COEF, pref * S_p / P0_COEF


# ----------------------------------------------------------------------------
# independent per-image check: mode integral for the timelike Hadamard function
# ----------------------------------------------------------------------------
def mode_integral_timelike(m, tau, eps_list=None, h=0.004):
    """(1/2pi^2) Int_m^inf dw sqrt(w^2-m^2) cos(w tau) e^{-eps w}, Simpson quadrature,
    Neville extrapolation eps -> 0.  Pure quadrature: no Bessel functions used."""
    if eps_list is None:
        eps_list = [0.4 / 2**j for j in range(6)]
    vals = []
    for eps in eps_list:
        W = 60.0 / eps
        npts = int(W / h) // 2 * 2 + 1
        w = np.linspace(m, m + W, npts)
        f = np.sqrt(np.maximum(w * w - m * m, 0.0)) * np.cos(w * tau) * np.exp(-eps * w)
        vals.append(simpson(f, x=w) / (2.0 * math.pi**2))
    return neville_at_zero(eps_list, vals), vals


# ----------------------------------------------------------------------------
# independent stress check: finite-difference point-splitting of the image sum
# ----------------------------------------------------------------------------
def g_image(tau, m):
    """Timelike-branch Minkowski Hadamard function G1(tau) = m Y_1(m tau)/(4 pi tau)."""
    z = m * tau
    return m * bessel_y1(z) / (4.0 * math.pi * tau)


def stress_fd(m, T, h=0.01, nmax=2_000_000):
    """rho, p, phi2 by numerical second derivatives of the point-split image sum:
        F(Dt, Dx) = Sum_{n != 0} G1_timelike(sqrt((nT + Dt)^2 - Dx^2))
        <phi^2> = F/2 ; <phidot^2> = -1/2 F_{DtDt} ; <(d_x phi)^2> = -1/2 F_{DxDx}
        rho = 1/2 (<phidot^2> + 3 <(d_x phi)^2> + m^2 <phi^2>)   [xi-independent]
        p   = <(d_x phi)^2> + 1/2 (<phidot^2> - 3 <(d_x phi)^2> - m^2 <phi^2>)
    Second derivatives via per-term central differences with Richardson (h, 2h)."""
    a = m * T
    n = np.arange(1, nmax + 1, dtype=np.float64)
    tau0 = n * T
    g0 = g_image(tau0, m)

    def second_derivs(hh):
        # F(Dt) and F(Dx) are EVEN, so F''(0) = 2 [F(h) - F(0)] / h^2 + O(h^2);
        # the per-term brackets below sum to [F(h) - F(0)] / h^2, hence the factor 2.
        # time split: tau = nT +/- hh (the two members of the image pair n, -n)
        dd_t = (g_image(tau0 + hh, m) + g_image(tau0 - hh, m) - 2.0 * g0) / hh**2
        # space split: tau = sqrt((nT)^2 - hh^2) for both of n, -n
        dd_x = 2.0 * (g_image(np.sqrt(tau0**2 - hh**2), m) - g0) / hh**2
        St, _ = window_sum(dd_t, a)
        Sx, _ = window_sum(dd_x, a)
        return 2.0 * St, 2.0 * Sx

    St_h, Sx_h = second_derivs(h)
    St_2h, Sx_2h = second_derivs(2 * h)
    Ftt = (4.0 * St_h - St_2h) / 3.0
    Fxx = (4.0 * Sx_h - Sx_2h) / 3.0
    F0, _ = window_sum(2.0 * g0, a)

    phi2 = 0.5 * F0
    phidot2 = -0.5 * Ftt
    gradx2 = -0.5 * Fxx
    rho = 0.5 * (phidot2 + 3.0 * gradx2 + m**2 * phi2)
    p = gradx2 + 0.5 * (phidot2 - 3.0 * gradx2 - m**2 * phi2)
    return rho, p, phi2


# ----------------------------------------------------------------------------
# resonance envelope (mT = 2 pi k: all image phases aligned -> local maxima of |rho|)
# ----------------------------------------------------------------------------
def resonance_ratio(k, nmax=2_000_000):
    """|rho/rho0| at mT = 2 pi k, plain sum + analytic n^{-3/2} tail correction."""
    a = 2.0 * math.pi * k
    n, t_rho, t_p, _ = image_terms(a, nmax)
    # at exact resonance the tail terms have a fixed phase: t ~ A n^{-s}
    A_rho = float(np.mean(t_rho[-200:] * n[-200:]**1.5))
    A_p = float(np.mean(t_p[-200:] * n[-200:]**2.5))
    S_rho = float(t_rho.sum()) + A_rho * float(mp.zeta(1.5, nmax + 1))
    S_p = float(t_p.sum()) + A_p * float(mp.zeta(2.5, nmax + 1))
    pref = a**4 / (4.0 * math.pi)
    return pref * S_rho / RHO0_COEF, pref * S_p / P0_COEF


def main():
    print("# massive_cylinder_stress.py — massive scalar on the timelike cylinder t ~ t+T")
    print("# adapted Minkowski vacuum (image sum, n=0 dropped); timelike branch G1 = m Y_1(m tau)/(4 pi tau)")
    print("# rho = (m^4/4pi) Sum [Y_1(z)/z - 3 Y_2(z)/z^2],  p = -(m^4/4pi) Sum Y_2(z)/z^2,  z = n m T")
    print("# NOTE: Tanaka-Hiscock PRD 52,4503 Eq.(6) prints I_1 on the timelike branch; that branch is")
    print("#       wrong (exponentially divergent image sum) and is replaced by Y_1 (i-eps boundary value).")
    summary = {}

    # ------------------------------------------------------------------ A
    print("#")
    print("# [A] MASSLESS BENCHMARK  (targets: rho -> pi^2/30 T^4, p -> pi^2/90 T^4)")
    bench = {}
    for a in (2e-4, 1e-4):
        r = ratios_at(a)
        bench[a] = r
        print("#     mT = %-6g  rho/rho0 = %.10f   p/p0 = %.10f   (nmax=%d, drift~%.1e)"
              % (a, r["R_rho"], r["R_p"], r["nmax"], r["err_R_rho"]))
    dev_rho = abs(bench[1e-4]["R_rho"] - 1.0)
    dev_p = abs(bench[1e-4]["R_p"] - 1.0)
    print("#     |rho/rho0 - 1| = %.3e , |p/p0 - 1| = %.3e at mT = 1e-4  -> %s at 6 sig figs"
          % (dev_rho, dev_p, "PASS" if max(dev_rho, dev_p) < 1e-6 else "FAIL"))
    assert dev_rho < 1e-6 and dev_p < 1e-6, "massless benchmark FAILED"

    # small-mT correction coefficient: rho - rho0 = + m^2/(24 T^2) (and same for p)
    a_c = 0.02
    rc = ratios_at(a_c, nmax=2_500_000)
    coef_rho = (rc["R_rho"] - 1.0) * RHO0_COEF / a_c**2 * 24.0
    coef_p = (rc["R_p"] - 1.0) * P0_COEF / a_c**2 * 24.0
    print("#     small-mT correction at mT = %g: 24 T^2 (rho-rho0)/m^2 = %.5f ,"
          " 24 T^2 (p-p0)/m^2 = %.5f  [target 1, +sign = anti-thermal]" % (a_c, coef_rho, coef_p))
    assert abs(coef_rho - 1.0) < 0.01 and abs(coef_p - 1.0) < 0.01, "m^2/(24T^2) coefficient FAILED"
    summary["massless_benchmark"] = {
        "mT": 1e-4, "R_rho": bench[1e-4]["R_rho"], "R_p": bench[1e-4]["R_p"],
        "abs_dev_rho": dev_rho, "abs_dev_p": dev_p,
        "small_mT_coef_rho_target1": coef_rho, "small_mT_coef_p_target1": coef_p,
    }

    # ------------------------------------------------------------------ B
    print("#")
    print("# [B] PRESCRIPTION CHECK: plain absolutely-convergent sum vs eps-damped Abel sum (eps->0 Neville)")
    presc = {}
    for a in (0.7, 5.0, 40.0):
        r_direct = ratios_at(a, nmax=2_000_000)
        R_ab, P_ab = abel_ratios_at(a)
        rel = abs(R_ab - r_direct["R_rho"]) / abs(r_direct["R_rho"])
        relp = abs(P_ab - r_direct["R_p"]) / abs(r_direct["R_p"])
        presc[a] = {"R_rho_direct": r_direct["R_rho"], "R_rho_abel": R_ab,
                    "rel_diff_rho": rel, "rel_diff_p": relp}
        print("#     mT = %-5g rho/rho0: direct = %+.8f  abel = %+.8f  rel diff = %.1e ; p rel diff = %.1e"
              % (a, r_direct["R_rho"], R_ab, rel, relp))
        assert rel < 1e-3 and relp < 1e-3, "Abel vs direct disagreement at mT=%g" % a
    print("#     -> the i-eps prescription selects the branch only; damping does NOT change the sum. PASS")
    summary["prescription_check"] = presc

    # ------------------------------------------------------------------ C
    print("#")
    print("# [C] INDEPENDENT PER-IMAGE CHECK (mode integral, pure Simpson quadrature, no Bessel identities)")
    m_c, tau_c = 1.3, 2.7
    g_closed = float(g_image(np.array([tau_c]), m_c)[0])
    g_mode, _ = mode_integral_timelike(m_c, tau_c)
    rel_c = abs(g_mode - g_closed) / abs(g_closed)
    print("#     m=%.2f tau=%.2f :  mode integral = %.9f   closed m Y_1(m tau)/(4 pi tau) = %.9f  rel = %.1e"
          % (m_c, tau_c, g_mode, g_closed, rel_c))
    assert rel_c < 1e-3, "mode-integral cross-check FAILED"
    # A&S 9.6.4 branch identity and the T&H I_1 misprint
    x = mp.mpf("3.7")
    lhs = mp.besselk(1, mp.mpc(0, 1) * x)
    rhs = -(mp.pi / 2) * mp.hankel2(1, x)
    branch_dev = float(abs(lhs - rhs))
    print("#     A&S 9.6.4:  K_1(i x) + (pi/2) H_1^(2)(x) = %.2e at x=3.7  (branch identity holds)" % branch_dev)
    assert branch_dev < 1e-12
    i1_term = float(bessel_iv(1, 10 * 5.0))  # I_1(n m T) at n=10, mT=5, as T&H Eq.(6) would give
    print("#     T&H printed I_1 branch would give per-image factor I_1(50) = %.3e -> divergent sum (rejected)"
          % i1_term)
    summary["mode_integral_check"] = {"m": m_c, "tau": tau_c, "mode": g_mode,
                                      "closed": g_closed, "rel_diff": rel_c,
                                      "AS964_identity_dev": branch_dev}

    # ------------------------------------------------------------------ D
    print("#")
    print("# [D] INDEPENDENT STRESS CHECK: finite-difference point-splitting of the image-sum G1")
    fd_results = {}
    for m_d in (0.7, 2.3):
        rho_cl, p_cl, phi2_cl = stress_closed(m_d, 1.0)
        rho_fd, p_fd, phi2_fd = stress_fd(m_d, 1.0)
        rel_r = abs(rho_fd - rho_cl) / abs(rho_cl)
        rel_p = abs(p_fd - p_cl) / abs(p_cl)
        trace_lhs = -rho_cl + 3.0 * p_cl
        trace_rhs = -m_d**2 * phi2_cl
        trace_dev = abs(trace_lhs - trace_rhs) / max(abs(trace_rhs), 1e-30)
        print("#     m=%.1f T=1: rho closed = %+.8f  fd = %+.8f  (rel %.1e) ; p closed = %+.8f  fd = %+.8f (rel %.1e)"
              % (m_d, rho_cl, rho_fd, rel_r, p_cl, p_fd, rel_p))
        print("#              trace: -rho+3p = %+.8f  vs -m^2<phi^2> = %+.8f  (rel dev %.1e)"
              % (trace_lhs, trace_rhs, trace_dev))
        assert rel_r < 1e-4 and rel_p < 1e-4, "finite-difference stress check FAILED at m=%g" % m_d
        assert trace_dev < 1e-4, "trace identity FAILED at m=%g" % m_d
        fd_results[m_d] = {"rho_closed": rho_cl, "rho_fd": rho_fd, "rel_rho": rel_r,
                           "p_closed": p_cl, "p_fd": p_fd, "rel_p": rel_p,
                           "phi2_closed": phi2_cl, "trace_rel_dev": trace_dev}
    summary["fd_stress_check"] = fd_results

    # ------------------------------------------------------------------ E
    print("#")
    print("# [E] GRID: rho(m,T)/rho_massless(T) vs mT (log grid 1e-3 .. 1e3)")
    a_grid = np.logspace(-3, 3, 241)
    R_grid, Rp_grid, err_grid = [], [], []
    for a in a_grid:
        r = ratios_at(float(a))
        R_grid.append(r["R_rho"])
        Rp_grid.append(r["R_p"])
        err_grid.append(r["err_R_rho"])
    R_grid = np.array(R_grid)
    Rp_grid = np.array(Rp_grid)
    print("#     mT           rho/rho0        p/p0")
    for i in range(0, len(a_grid), 8):
        print("#     %-10.4g  %+13.6g  %+13.6g" % (a_grid[i], R_grid[i], Rp_grid[i]))
    n_signflips = int(np.sum(np.diff(np.sign(R_grid)) != 0))
    print("#     sign of rho flips %d times across the grid (oscillatory, phase = mT mod 2pi)" % n_signflips)

    # envelope at the resonances mT = 2 pi k (phase-aligned maxima of |rho|)
    ks = [3, 5, 8, 13, 21, 34, 55, 89, 144]
    a_res, R_res, Rp_res = [], [], []
    for k in ks:
        Rr, Rp = resonance_ratio(k)
        a_res.append(2 * math.pi * k)
        R_res.append(Rr)
        Rp_res.append(Rp)
    a_res = np.array(a_res)
    R_res = np.array(R_res)
    Rp_res = np.array(Rp_res)
    # fit log|R| = q log a + logC  (all points, and the high-a subset where 1/(mT)
    # corrections to the Bessel asymptotics are smallest)
    q_all, logC_all = np.polyfit(np.log10(a_res), np.log10(np.abs(R_res)), 1)
    hi = a_res >= 100.0
    q_fit, logC_fit = np.polyfit(np.log10(a_res[hi]), np.log10(np.abs(R_res[hi])), 1)
    # analytic asymptote: rho_env = zeta(3/2) m^{5/2}/(4 pi^{3/2} T^{3/2})
    #   => |rho/rho0|_env = (30 zeta(3/2) / (4 pi^{7/2})) (mT)^{5/2}
    C_analytic = 30.0 * float(mp.zeta(1.5)) / (4.0 * math.pi**3.5)
    print("#     resonance envelope points (mT = 2 pi k):")
    for i, k in enumerate(ks):
        print("#       k=%-4d mT=%8.2f  |rho/rho0| = %.6g   (analytic asymptote %.6g)   p/rho = %+.4f"
              % (k, a_res[i], abs(R_res[i]),
                 C_analytic * a_res[i]**2.5,
                 Rp_res[i] * P0_COEF / (R_res[i] * RHO0_COEF)))
    print("#     fitted envelope exponent d ln|rho/rho0| / d ln(mT): %.4f (all k), %.4f (mT>=100)  [analytic 5/2]"
          % (q_all, q_fit))
    print("#     fitted prefactor C: %.4f (mT>=100)   [analytic 30 zeta(3/2)/(4 pi^{7/2}) = %.4f]"
          % (10**logC_fit, C_analytic))
    print("#     equivalently rho/m^4 falls as (mT)^{%+.4f}: NO exponential suppression at large mass —"
          % (q_fit - 4.0))
    print("#     the heavy-mass Compton-suppression intuition of the SPACELIKE cylinder (K-Bessel, e^{-n m a})")
    print("#     does NOT carry over; timelike images give an oscillatory power-law envelope, sign ~ sin(mT - 3pi/4).")
    assert abs(q_fit - 2.5) < 0.05, "envelope exponent deviates from 5/2"
    summary["envelope"] = {
        "resonance_mT": a_res.tolist(), "resonance_R_rho": R_res.tolist(),
        "resonance_R_p": Rp_res.tolist(),
        "fit_exponent_all": q_all, "fit_exponent_hi": q_fit,
        "fit_prefactor_hi": 10**logC_fit, "analytic_prefactor": C_analytic,
        "analytic_exponent": 2.5, "grid_sign_flips": n_signflips,
    }

    # ------------------------------------------------------------------ F
    print("#")
    print("# [F] COSMOLOGICAL NUMBERS (T = L0/c, L0 from circular_time_magnitude.json)")
    with open(os.path.join(HERE, "results", "circular_time_magnitude.json")) as fh:
        mag = json.load(fh)
    L0_m = mag["L0_m"]
    u_crit = mag["u_crit_J_per_m3"]
    u_top_prev = mag["u_top_J_per_m3"]
    T_nat = L0_m / HBAR_C_EV_M                       # period in eV^-1 (hbar=c=1)
    rho0_eV4 = RHO0_COEF / T_nat**4
    rho0_J = rho0_eV4 * J_PER_EV / HBAR_C_EV_M**3    # eV^4 -> J/m^3
    print("#     L0 = %.4f Gly = %.6e m ;  T = %.6e eV^-1 ;  rho_massless = %.6e J/m^3"
          % (mag["L0_Gly"], L0_m, T_nat, rho0_J))
    print("#     (consistency with earlier massless run u_top = %.6e J/m^3: ratio %.6f)"
          % (u_top_prev, rho0_J / u_top_prev))
    particles = [("neutrino (m = 0.05 eV)", 0.05), ("electron (m = 511 keV)", 510998.95)]
    cosmo = {"L0_m": L0_m, "T_eV_inv": T_nat, "rho_massless_J_per_m3": rho0_J,
             "u_crit_J_per_m3": u_crit, "particles": {}}
    for name, m_eV in particles:
        a_p = m_eV * T_nat
        log10_a = math.log10(a_p)
        # envelope of |rho/rho0| extrapolated with the measured power law (and analytic check)
        log10_ratio_fit = logC_fit + q_fit * log10_a
        log10_ratio_analytic = math.log10(C_analytic) + 2.5 * log10_a
        log10_rho_J = log10_ratio_analytic + math.log10(rho0_J)
        log10_vs_crit = log10_rho_J - math.log10(u_crit)
        print("#     %s:" % name)
        print("#         mT = %.4e   log10(mT) = %.3f" % (a_p, log10_a))
        print("#         envelope |rho_m/rho_massless|: log10 = %.2f (measured fit) , %.2f (analytic 5/2 law)"
              % (log10_ratio_fit, log10_ratio_analytic))
        print("#         envelope |rho_m|: log10(rho/J m^-3) = %.2f  ->  |rho_m|/rho_crit ~ 10^%.1f"
              % (log10_rho_J, log10_vs_crit))
        print("#         p/rho envelope ~ 1/(mT) ~ 10^%.1f (pressureless); sign of rho = sign of the" % (-log10_a))
        print("#         phase sum, set by mT mod 2pi — physically undeterminable (mT known to ~4 digits,")
        print("#         its value is ~10^%d rad)." % int(log10_a))
        cosmo["particles"][name] = {
            "m_eV": m_eV, "mT": a_p, "log10_mT": log10_a,
            "log10_envelope_ratio_fit": log10_ratio_fit,
            "log10_envelope_ratio_analytic": log10_ratio_analytic,
            "log10_rho_envelope_J_per_m3": log10_rho_J,
            "log10_rho_envelope_over_rho_crit": log10_vs_crit,
        }
    # heavy fields: where does the (analytic) envelope reach the critical density?
    log10_offset = math.log10(C_analytic) + math.log10(rho0_J) - math.log10(u_crit)
    log10_mT_crit = -log10_offset / 2.5
    m_crit_eV = 10 ** log10_mT_crit / T_nat
    heavy = {"m_eV_envelope_equals_critical": m_crit_eV, "m_GeV_envelope_equals_critical": m_crit_eV / 1e9,
             "log10_envelope_over_crit": {}}
    for lab, m_GeV in (("top quark 172.7 GeV", 172.7), ("1e10 GeV", 1e10), ("1e16 GeV", 1e16),
                       ("Planck mass 1.22e19 GeV", 1.22e19)):
        heavy["log10_envelope_over_crit"][lab] = log10_offset + 2.5 * math.log10(m_GeV * 1e9 * T_nat)
    cosmo["heavy_fields"] = heavy
    print("#     Heavy fields: the envelope reaches the critical density at m = %.3g GeV;" % (m_crit_eV / 1e9))
    for lab, v in heavy["log10_envelope_over_crit"].items():
        print("#         %-26s log10(envelope/rho_crit) = %+.1f" % (lab, v))
    print("#     Result: the massive contribution is NOT suppressed relative to the massless")
    print("#     one — its envelope is LARGER by the factor (mT)^{5/2} x %.3f (10^%.0f for the neutrino,"
          % (C_analytic, cosmo["particles"][particles[0][0]]["log10_envelope_ratio_analytic"]))
    print("#     10^%.0f for the electron), while still sitting ~10^%.0f (nu) and ~10^%.0f (e) BELOW the"
          % (cosmo["particles"][particles[1][0]]["log10_envelope_ratio_analytic"],
             cosmo["particles"][particles[0][0]]["log10_rho_envelope_over_rho_crit"],
             cosmo["particles"][particles[1][0]]["log10_rho_envelope_over_rho_crit"]))
    print("#     critical density; the sign oscillates with mT and cannot be predicted. The 30-order")
    print("#     extrapolation of the fitted power law rests on the verified large-z Bessel asymptotics.")
    summary["cosmology"] = cosmo

    # ------------------------------------------------------------------ figure + JSON
    fig, ax = plt.subplots(figsize=(8.2, 5.4))
    pos = R_grid > 0
    ax.loglog(a_grid[pos], R_grid[pos], ".", ms=4, color="tab:blue", label=r"$\rho/\rho_0 > 0$")
    ax.loglog(a_grid[~pos], -R_grid[~pos], ".", ms=4, color="tab:red", label=r"$\rho/\rho_0 < 0$")
    ax.loglog(a_res, np.abs(R_res), "s", ms=6, mfc="none", mec="k",
              label=r"resonances $mT = 2\pi k$")
    aa = np.logspace(0.7, 3, 50)
    ax.loglog(aa, 10**logC_fit * aa**q_fit, "k--", lw=1,
              label=r"fit $%.3f\,(mT)^{%.3f}$" % (10**logC_fit, q_fit))
    ax.loglog(aa, C_analytic * aa**2.5, "g:", lw=1.5,
              label=r"analytic $\frac{30\zeta(3/2)}{4\pi^{7/2}}(mT)^{5/2}$")
    ax.axhline(1.0, color="gray", lw=0.8, ls=":")
    ax.set_xlabel(r"$mT$")
    ax.set_ylabel(r"$|\rho_m / \rho_{\rm massless}|$")
    ax.set_title("Massive scalar on the timelike cylinder: energy density vs. massless result")
    ax.legend(fontsize=8, loc="upper left")
    ax.grid(alpha=0.3, which="both")
    fig.tight_layout()
    os.makedirs(os.path.dirname(FIGURE_PNG), exist_ok=True)
    fig.savefig(FIGURE_PNG, dpi=160)
    print("#")
    print("# figure saved: %s" % FIGURE_PNG)

    summary["grid"] = {"mT": a_grid.tolist(), "R_rho": R_grid.tolist(), "R_p": Rp_grid.tolist()}
    summary["formulas"] = {
        "rho": "(m^4/4pi) Sum_{n>=1} [Y1(n m T)/(n m T) - 3 Y2(n m T)/(n m T)^2]",
        "p": "-(m^4/4pi) Sum_{n>=1} Y2(n m T)/(n m T)^2",
        "phi2": "(m^2/4pi) Sum_{n>=1} Y1(n m T)/(n m T)",
        "branch_note": "timelike Hadamard branch = Y_1 (Wightman i-eps); T&H Eq.(6) I_1 misprint rejected",
    }
    os.makedirs(os.path.dirname(RESULTS_JSON), exist_ok=True)
    with open(RESULTS_JSON, "w") as fh:
        json.dump(summary, fh, indent=1)
    print("# results saved: %s" % RESULTS_JSON)
    print(json.dumps({k: v for k, v in summary.items() if k != "grid"}))


if __name__ == "__main__":
    main()
