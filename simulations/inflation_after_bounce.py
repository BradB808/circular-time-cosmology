"""
inflation_after_bounce.py -- numbers for the completion in which every aeon inflates after its bounce.

Sequence per aeon: radiation-dominated loop-quantum bounce at rho_c = 0.41 rho_Pl (the radiation is
what crossed from the previous aeon) -> radiation era until rho_rad = V(phi_B) -> Starobinsky plateau
V = V0 (1 - exp(-sqrt(2/3) phi/M_P))^2 for N_tot e-folds -> reheating (instantaneous, or matter-like to
T_reh) -> hot big bang -> Lambda -> crossover. Units hbar = c = 1, reduced Planck mass M_P.

(1) Plateau predictions. N* for the pivot k = 0.05/Mpc from k = a_k H_k with the reheating history,
    V0 from A_s = V/(24 pi^2 eps M_P^4) (fitted), n_s = 1 - 6 eps + 2 eta, r = 16 eps, running; their
    distance in sigma from published n_s values (inputs, quoted with their sources in the paper).
(2) Timeline for N_tot e-folds: phi_B, the pre-inflation radiation e-folds, the Hubble scale k_i at
    onset and the largest bounce scale k_B, the conformal seam offset, and the comoving stretch
    between aeons lambda = (m_Sigma/m_bang)^(1/4) with m_bang = rho_c a_B^4 (with and without
    conversion of the late matter into radiation).
(3) Erasure: linear radiation fluid + inflaton (Newtonian gauge, e-fold time), started deep in the
    radiation era with an inherited growing-mode curvature R0; D(k/k_i) = |R(end)/R0|. From it, the
    N_tot needed for an inherited amplitude A to stay below 0.1 sqrt(A_s) at k_q = 1.4e-4/Mpc. The
    sensitivity of D at 3 to 100 k_i to the slow-roll parameter at onset (eps_V = 1e-4, 3e-4, 1e-3)
    and to the starting scale factor of the integration (1e-2, 1e-4 against 1e-3).
(4) Where the starting value phi_B could come from: thermal and vacuum fluctuations of a light field
    smoothed over the onset Hubble patch; a kinetic fraction f of rho_c at the bounce,
    Delta phi = sqrt(6 f) Int_1^inf x^-4 [g(1-g)]^(-1/2) dx with g = (1-f) x^-4 + f x^-6; and an R^2
    scalaron pushed by the trace anomaly of conformal fields, rho - 3p = a_an 24 H^2 (a''/a), for which
    a^3 phi' = 8 a_an a'^3/(sqrt6 M_P) and Delta phi = a_an kappa^2 rho_c M_P/(3 sqrt6) on the bounce
    (Lean: Dilation.bounce_hubble_cubed_integral, Dilation.anomaly_push), checked against the ODE.
    a_an = (N_s + 11 N_Dirac + 62 N_V)/(360 * 16 pi^2) (standard anomaly coefficients).
    Over the full symmetric bounce the push cancels (H is odd: Dilation.bounce_hubble_odd); the script
    integrates from rest at t = -2e4 t_B to show it. A Grishchuk-Zel'dovich estimate for inherited modes
    outside the onset Hubble radius, (k_i chi_*)^2 A < 1e-5 with an assumed unit coefficient, and the
    scale k = 1/delta-tau below which modes cross the bounce non-adiabatically at N_tot = 65.
(5) What a previous aeon leaves in our patch: the ancestral radius of today's horizon sphere, the
    inherited share of today's entropy 1/lambda^3, the expected number of previous-aeon Hawking points
    inside our horizon sphere for assumed source counts, and the image of leftover dust.

Run:  ../.venv/bin/python inflation_after_bounce.py     Writes results/inflation_after_bounce.json
"""
import json
import os

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq
from scipy.special import gamma

import statistical_loop as SL

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
os.makedirs(RES, exist_ok=True)

MP_GeV = 2.435323e18
mPl_GeV = MP_GeV * np.sqrt(8 * np.pi)
GeV_to_invMpc = SL.Mpc / 1.973269804e-16          # 1 GeV^-1 = 1.973e-16 m
h = SL.h
H0_invMpc = 1.0 / SL.DH
H0_GeV = H0_invMpc / GeV_to_invMpc
Tcmb_GeV = SL.T_cmb * 8.617333262e-14
rho_g0 = (np.pi**2 / 15) * Tcmb_GeV**4
rho_r0 = rho_g0 * (1 + SL.Neff * (7 / 8) * (4 / 11)**(4 / 3))
rho_crit0 = 3 * H0_GeV**2 * MP_GeV**2
Om_r = rho_r0 / rho_crit0; Om_m = SL.Om_m; Om_L = 1 - Om_m - Om_r
rho_c = 0.41 * mPl_GeV**4
As = np.exp(SL.lnAs) * 1e-10; kpiv = 0.05
gs0 = 2 + (7 / 8) * 2 * SL.Neff * (4 / 11)
gstar = 106.75
b = np.sqrt(2 / 3)
DATA = {"Planck 2018": (0.9649, 0.0042),                     # arXiv:1807.06209/06211 abstracts
        "ACT DR6 P-ACT-LB": (0.974, 0.003),                   # arXiv:2503.14452 abstract (with DESI DR1 BAO)
        "Planck+SPT+ACT+BK (Balkenhol et al.)": (0.9682, 0.0032),          # arXiv:2512.10613 abstract
        "Planck+SPT+ACT+BK + DESI BAO (Balkenhol et al.)": (0.9728, 0.0029)}  # arXiv:2512.10613 abstract


# ---------------- Starobinsky plateau (M_P = 1)
def eps(p):
    x = np.exp(-b * p); return (4 / 3) * x * x / (1 - x)**2


def eta(p):
    x = np.exp(-b * p); return (4 / 3) * x * (2 * x - 1) / (1 - x)**2


def xi2(p):
    x = np.exp(-b * p); return (2 * b * x * (1 - x)) * (2 * b**3 * x * (1 - 4 * x)) / (1 - x)**4


def Vshape(p):
    return (1 - np.exp(-b * p))**2


phi_end = brentq(lambda p: eps(p) - 1, 0.1, 3)


def Nof(p):
    F = lambda q: 0.75 * (np.exp(b * q) - b * q)
    return F(p) - F(phi_end)


def phi_of_N(N):
    return brentq(lambda p: Nof(p) - N, phi_end, 60)


def obs(N):
    p = phi_of_N(N); e = eps(p); et = eta(p)
    return p, 1 - 6 * e + 2 * et, 16 * e, 16 * e * et - 24 * e * e - 2 * xi2(p)


def reheat(V0, Treh):
    rho_end = 1.5 * V0 * Vshape(phi_end) * MP_GeV**4
    if Treh is None:
        Tr = (30 * rho_end / (np.pi**2 * gstar))**0.25; rho_reh = rho_end
    else:
        Tr = Treh; rho_reh = (np.pi**2 / 30) * gstar * Tr**4
    a_reh = (gs0 / gstar)**(1 / 3) * Tcmb_GeV / Tr
    a_end = a_reh * (rho_reh / rho_end)**(1 / 3)
    return Tr, a_reh, a_end


def Nstar_and_V0(Treh):
    def resid(N):
        p = phi_of_N(N); e = eps(p)
        V0 = 24 * np.pi**2 * e * As / Vshape(p)
        Hk = np.sqrt(V0 * Vshape(p) / 3) * MP_GeV
        _, _, a_end = reheat(V0, Treh)
        return np.log(a_end * np.exp(-N) * Hk * GeV_to_invMpc / kpiv)
    N = brentq(resid, 30, 75)
    p = phi_of_N(N)
    return N, 24 * np.pi**2 * eps(p) * As / Vshape(p)


def timeline(Ntot, Treh, mu=1.0):
    Nst, V0 = Nstar_and_V0(Treh)
    phiB = phi_of_N(Ntot); VB = V0 * Vshape(phiB) * MP_GeV**4
    Tr, a_reh, a_end = reheat(V0, Treh)
    a_i = a_end * np.exp(-Ntot)
    a_B = a_i * (VB / rho_c)**0.25
    H_i = np.sqrt(2 * VB / 3) / MP_GeV
    k_i = a_i * H_i * GeV_to_invMpc
    tB = np.sqrt(3 / (4 * rho_c)) * MP_GeV
    k_B = np.sqrt(2) * 3**-0.75 / 2 * a_B / tB * GeV_to_invMpc
    C4 = np.sqrt(np.pi) * gamma(0.75) / gamma(0.25)
    dtau = C4 * np.sqrt(3 / rho_c) * MP_GeV / a_B / GeV_to_invMpc
    lam = (mu * rho_r0 / (rho_c * a_B**4))**0.25
    return dict(Nstar=Nst, V0q_GeV=V0**0.25 * MP_GeV, phiB=phiB, VB_over_rhoc=VB / rho_c, N_pre=np.log(a_i / a_B),
                a_B=a_B, k_i=k_i, k_B=k_B, kB_over_ki=k_B / k_i, k0_over_ki=H0_invMpc / k_i, dtau_Mpc=dtau,
                kpiv_dtau=kpiv * dtau, lam=lam, ln_lam_minus_Ntot=np.log(lam) - Ntot, T_reh_GeV=Tr)


# ---------------- erasure: radiation fluid + inflaton (8 pi G = 1, e-fold time)
def erasure_D(r, epsV=3e-4, N0=np.log(1e-3), rtol=1e-11):
    s_ = np.sqrt(0.75 * epsV); x0 = s_ / (1 + s_); phi0 = -np.log(x0) / b; V0 = 1 / (1 - x0)**2
    V = lambda f: V0 * (1 - np.exp(-b * f))**2
    Vp = lambda f: V0 * 2 * b * np.exp(-b * f) * (1 - np.exp(-b * f))
    Vpp = lambda f: V0 * 2 * b * b * np.exp(-b * f) * (2 * np.exp(-b * f) - 1)
    k = r * np.sqrt(2 / 3)

    def bgH(N, f, fN):
        a = np.exp(N); rr = a**-4
        H2 = (rr + V(f)) / (3 - 0.5 * fN**2)
        return a, rr, H2, a * np.sqrt(H2)

    def rhs(N, y):
        f, fN, P, dr, th, df, dfN = y
        a, rr, H2, cH = bgH(N, f, fN)
        ep = 0.5 * fN**2 + (2 / 3) * rr / H2
        fNN = -(3 - ep) * fN - Vp(f) / H2
        PN = -P + (a * a * (4 / 3) * rr * th + k * k * cH * fN * df) / (2 * k * k * cH)
        drN = -(4 / 3) * th / cH + 4 * PN
        thN = (k * k / 4 * dr + k * k * P) / cH
        dfNN = -(3 - ep) * dfN - (k * k / cH**2 + Vpp(f) / H2) * df + 4 * fN * PN - 2 * Vp(f) / H2 * P
        return [fN, fNN, PN, drN, thN, dfN, dfNN]

    def Rc(N, y):
        f, fN, P, dr, th, df, dfN = y
        a, rr, H2, cH = bgH(N, f, fN)
        mom = (a * a * (4 / 3) * rr * th + k * k * cH * fN * df) / (2 * k * k)
        return P + 2 * cH * mom / (a * a * ((4 / 3) * rr + H2 * fN**2))
    a = np.exp(N0); et = np.sqrt(3) * a; x = k * et / np.sqrt(3)
    Phi = 3 * (np.sin(x) - x * np.cos(x)) / x**3
    Phip = 3 * (3 * x * np.cos(x) + (x * x - 3) * np.sin(x)) / x**4 * k / np.sqrt(3)
    cH = 1 / et; rr = a**-4
    th = k * k * (Phip + cH * Phi) / (0.5 * a * a * (4 / 3) * rr)
    dr = -(k * k * Phi + 3 * cH * (Phip + cH * Phi)) / (0.5 * a * a * rr)
    Nend = max(np.log(r), 0) + 12
    s = solve_ivp(rhs, (N0, Nend), [phi0, 0.0, Phi, dr, th, 0.0, 0.0], method="DOP853", rtol=rtol, atol=1e-30,
                  dense_output=True)
    Re = Rc(Nend, s.y[:, -1]); Rm = Rc(Nend - 1, s.sol(Nend - 1))
    return abs(Re / 1.5), abs(Re / Rm - 1)


def main():
    out = {"inputs": dict(rho_c_over_mPl4=0.41, g_star=gstar, A_s=As, k_pivot=kpiv, Om_m=Om_m, Om_r=Om_r, h=h,
                          data_ns=DATA)}
    # (1) predictions
    pred = {}
    for name, Tr in (("instant", None), ("1e10", 1e10), ("3.1e9", 3.1e9), ("1e2", 1e2)):
        Nst, V0 = Nstar_and_V0(Tr)
        p, ns, r, run = obs(Nst)
        pred[name] = dict(Nstar=Nst, phi_star=p, n_s=ns, r=r, running=run, V0q_GeV=V0**0.25 * MP_GeV,
                          scalaron_mass_GeV=np.sqrt(4 * V0 / 3) * MP_GeV,
                          sigma={k: (ns - m) / s for k, (m, s) in DATA.items()}, r_over_BK18=r / 0.036)
        print("(1) T_reh=%-7s N*=%.2f n_s=%.4f r=%.4f running=%.1e V0^1/4=%.2e GeV sigma:" % (name, Nst, ns, r, run, V0**0.25 * MP_GeV),
              {k: round(v, 1) for k, v in pred[name]["sigma"].items()})
    out["predictions"] = pred
    # (2) timeline
    tl = {}
    mu_conv = 1 + Om_m / Om_r
    for Nt in (62.0, 65.0, 70.0):
        o = timeline(Nt, None)
        oc = timeline(Nt, None, mu=mu_conv)
        o3 = timeline(Nt, 3.1e9, mu=mu_conv)
        tl["%g" % Nt] = dict(instant_no_conversion=o, instant_full_conversion=oc, Treh_3p1e9_full_conversion=o3)
        print("(2) N_tot=%g: phi_B=%.3f N_pre=%.2f V_B/rho_c=%.2e k_i=%.2e k_B/k_i=%.0f dtau=%.3g Mpc (k_piv dtau=%.3g);"
              " ln(lambda)-N_tot = %.2f (no conv), %.2f (conv), %.2f (T_reh 3.1e9, conv)"
              % (Nt, o["phiB"], o["N_pre"], o["VB_over_rhoc"], o["k_i"], o["kB_over_ki"], o["dtau_Mpc"], o["kpiv_dtau"],
                 o["ln_lam_minus_Ntot"], oc["ln_lam_minus_Ntot"], o3["ln_lam_minus_Ntot"]))
    out["timeline"] = tl
    o65 = tl["65"]["instant_no_conversion"]
    k_nonad = 1.0 / o65["dtau_Mpc"]
    out["nonadiabatic_scale_Ntot65"] = dict(k_per_Mpc=k_nonad, ell=k_nonad * SL.background()["chi_star_Mpc"])
    print("    N_tot = 65: k delta-tau = 1 at k = %.2e /Mpc (ell ~ %.0f)" % (k_nonad, out["nonadiabatic_scale_Ntot65"]["ell"]))
    # (3) erasure
    Dtab = {}
    for r in (0.01, 0.1, 0.3, 1, 3, 10, 30, 100):
        D, fr = erasure_D(r)
        Dtab["%g" % r] = dict(D=D, frozen_drift=fr)
    out["erasure_D"] = Dtab
    print("(3) D(k/k_i):", {k: "%.3e" % v["D"] for k, v in Dtab.items()})
    sens = {}
    for eV in (1e-4, 3e-4, 1e-3):
        sens["epsV_%g" % eV] = {"%g" % r: erasure_D(r, epsV=eV)[0] for r in (3, 10, 30, 100)}
    for N0 in (np.log(1e-2), np.log(1e-4)):
        sens["start_a_%g" % np.exp(N0)] = {"%g" % r: erasure_D(r, N0=N0)[0] for r in (30, 100)}
    out["erasure_sensitivity"] = sens
    spread = {}
    for r in ("30", "100"):
        vals = [v[r] for v in sens.values() if r in v] + [Dtab[r]["D"]]
        spread[r] = max(vals) / min(vals)
    out["erasure_spread_max_over_min"] = spread
    print("    sensitivity:", {k: {kk: "%.2e" % vv for kk, vv in v.items()} for k, v in sens.items()}, "; spread", {k: round(v, 2) for k, v in spread.items()})
    xs = np.array(sorted(float(k) for k in Dtab)); Ds = np.array([Dtab["%g" % x]["D"] for x in xs])
    slope = np.log(Ds[-1] / Ds[4]) / np.log(xs[-1] / xs[4])
    Dint = lambda x: np.exp(np.interp(np.log(x), np.log(xs), np.log(Ds)))
    target = 0.1 * np.sqrt(As)
    o60 = timeline(60.0, None)
    base = 60.0 - np.log(1.4e-4 / o60["k_i"])
    thr = {}
    for A in (1e-4, 1e-2, 1.0, 20.0):
        if Dint(100) * A > target:
            x = 100 * (Dint(100) * A / target)**(1 / abs(slope))
        elif Dint(1.0) * A < target:
            x = 1.0
        else:
            x = brentq(lambda y: Dint(y) * A - target, 1.0, 100)
        thr["%g" % A] = dict(kq_over_ki=x, N_tot=base + np.log(x))
    out["erasure_thresholds"] = dict(mean_log_slope_3_to_100=slope, N_tot_kq_equals_ki=base, needed=thr,
                                     note="interpolated point values; superseded by erasure_envelope (D oscillates with k beyond ~10 k_i)")
    # D oscillates with k beyond ~10 k_i: use the upper envelope over a fine grid
    xg = np.logspace(0, np.log10(120.0), 360)
    Dg = np.array([erasure_D(float(x))[0] for x in xg])
    env = np.maximum.accumulate(Dg[::-1])[::-1]          # max |D| over all k >= x (conservative)
    def x_needed(A):
        ok = np.where(env * A < target)[0]
        return float(xg[ok[0]]) if ok.size else None
    thr_env = {}
    for A in (1e-4, 1e-2, 1.0, 20.0):
        x = x_needed(A)
        thr_env["%g" % A] = dict(kq_over_ki=x, N_tot=(base + np.log(x)) if x else None)
    def env_at(x0):
        i = int(np.argmin(np.abs(xg - x0)))
        return float(np.max(Dg[max(0, i - 8):i + 9]))
    below = np.where(env < 1e-6)[0]
    out["erasure_envelope"] = dict(grid_points=int(xg.size), envelope_near_30=env_at(30.0), envelope_near_100=env_at(100.0),
                                   point_value_30=float(erasure_D(30.0)[0]),
                                   kq_over_ki_for_env_below_1em6=float(xg[below[0]]) if below.size else None,
                                   N_tot_for_env_below_1em6=(base + np.log(float(xg[below[0]]))) if below.size else None,
                                   needed=thr_env)
    print("    envelope of D: near 30 k_i %.2e (point %.2e), near 100 k_i %.2e; thresholds from envelope:"
          % (out["erasure_envelope"]["envelope_near_30"], out["erasure_envelope"]["point_value_30"], out["erasure_envelope"]["envelope_near_100"]),
          {k: (round(v["N_tot"], 1) if v["N_tot"] else None) for k, v in thr_env.items()},
          "; envelope < 1e-6 from N_tot = %s" % (None if out["erasure_envelope"]["N_tot_for_env_below_1em6"] is None else round(out["erasure_envelope"]["N_tot_for_env_below_1em6"], 2)))
    chi_star = SL.background()["chi_star_Mpc"]
    gz = {}
    for A in (1e-4, 1e-2, 1.0, 20.0):
        ki_max = np.sqrt(1e-5 / A) / chi_star          # (k_i chi_*)^2 A < 1e-5, O(1) coefficient assumed
        gz["%g" % A] = dict(k_i_max=ki_max, N_tot=base + np.log(1.4e-4 / ki_max))
    out["grishchuk_zeldovich"] = dict(chi_star_Mpc=chi_star, criterion="(k_i chi_*)^2 A < 1e-5, coefficient 1 assumed", needed=gz)
    print("    Grishchuk-Zel'dovich (k_i chi_*)^2 A < 1e-5:", {k: round(v["N_tot"], 1) for k, v in gz.items()})
    print("    slope 3..100 = %.2f; N_tot with k_q = k_i: %.2f; needed:" % (slope, base), {k: round(v["N_tot"], 1) for k, v in thr.items()})
    # (4) displacement
    rc = rho_c / MP_GeV**4
    need = {"%g" % N: phi_of_N(N) for N in (60.0, 65.0, 70.0)}
    o65 = timeline(65.0, None)
    V0 = (o65["V0q_GeV"] / MP_GeV)**4
    VB = V0 * Vshape(phi_of_N(65.0))
    T_i = (30 * VB / (np.pi**2 * gstar))**0.25; H_i = np.sqrt(2 * VB / 3)
    th = quad(lambda p: p / (2 * np.pi**2) / np.expm1(p / T_i) * np.exp(-(p / H_i)**2), 0, 30 * H_i, limit=400)[0]
    vac = quad(lambda p: p / (4 * np.pi**2) * np.exp(-(p / H_i)**2), 0, 30 * H_i)[0]
    x_i = (rc / VB)**0.25

    def dphi_kin(f):
        g = lambda x: (1 - f) * x**-4 + f * x**-6
        integ = lambda s: 2 * s * (1 + s * s)**-4 / np.sqrt(g(1 + s * s) * (1 - g(1 + s * s)))
        return np.sqrt(6 * f) * quad(integ, 0, np.sqrt(x_i - 1), limit=400)[0]
    small_f_coeff = np.sqrt(6) * quad(lambda u: 1 / np.sqrt(1 - u**4), 0, 1)[0]
    f_need = brentq(lambda f: dphi_kin(f) - need["65"], 0.5, 0.999999)
    tB = np.sqrt(3 / (4 * rc))
    Hh = lambda t: (t / tB) / (2 * tB * (1 + (t / tB)**2))
    addot = lambda t: (rc / (1 + (t / tB)**2) / 3) * (-1 + 3 / (1 + (t / tB)**2))

    def kick(a_an):
        s = solve_ivp(lambda t, y: [y[1], -3 * Hh(t) * y[1] + a_an * 24 * Hh(t)**2 * addot(t) / np.sqrt(6)],
                      (0, 2e4 * tB), [0, 0], rtol=1e-10, atol=1e-14, method="DOP853")
        return s.y[0, -1]
    coeff = rc / (3 * np.sqrt(6))

    def kick_full(a_an):
        sol = solve_ivp(lambda t, y: [y[1], -3 * Hh(t) * y[1] + a_an * 24 * Hh(t)**2 * addot(t) / np.sqrt(6)],
                        (-2e4 * tB, 2e4 * tB), [0, 0], rtol=1e-11, atol=1e-15, method="DOP853", dense_output=True)
        return float(sol.sol(0.0)[0]), float(sol.y[0, -1])
    phi_at_bounce, phi_after = kick_full(0.01)
    unit = 1 / (360 * 16 * np.pi**2)
    content = {"Standard Model": (4, 22.5, 12), "MSSM": (98, 30.5, 12)}
    anom = {}
    for nm, (n_s_, n_d, n_v) in content.items():
        a_an = (n_s_ + 11 * n_d + 62 * n_v) * unit
        anom[nm] = dict(N_weighted=n_s_ + 11 * n_d + 62 * n_v, a_an=a_an, delta_phi_MP=a_an * coeff,
                        jordan_F_minus_1=a_an * rc / 9, rho_anomaly_over_rho_c_at_Hmax=a_an * rc / 24)
    a_need = need["65"] / coeff
    out["displacement"] = dict(phi_B_needed=need, phi_end=phi_end,
                               light_field_rms_thermal=np.sqrt(th), light_field_rms_vacuum=np.sqrt(vac),
                               kinetic_small_f_coefficient=small_f_coeff, kinetic_fraction_needed=f_need,
                               kinetic_f1_delta_phi=dphi_kin(0.999999),
                               anomaly_coefficient=coeff, anomaly_ode_check_aan_0p01=kick(0.01),
                               integral_H3=quad(Hh, 0, 0)[0] + quad(lambda t: Hh(t)**3, 0, np.inf)[0], integral_H3_exact=rc / 24,
                               anomaly=anom, a_an_needed=a_need, a_an_needed_over_SM=a_need / anom["Standard Model"]["a_an"],
                               full_bounce_from_rest_aan_0p01=dict(phi_at_bounce=phi_at_bounce, phi_after=phi_after),
                               kappa2_rho_c=rc)
    print("(4) phi_B needed:", {k: round(v, 3) for k, v in need.items()}, "; light field rms thermal %.2e vacuum %.2e M_P;"
          " kinetic: %.4f sqrt(f) for small f, %.2f at f -> 1, f needed %.4f" % (np.sqrt(th), np.sqrt(vac), small_f_coeff,
                                                                              out["displacement"]["kinetic_f1_delta_phi"], f_need))
    print("    anomaly (half bounce, from rest at t=0): Delta phi = %.3f a_an (ODE a_an=0.01: %.5f); SM a_an=%.4f -> %.3f M_P;"
          " need a_an=%.3f (%.1f x SM); full bounce from rest at t=-inf: phi(0) = %.5f, net %.1e (a_an=0.01)"
          % (coeff, kick(0.01), anom["Standard Model"]["a_an"], anom["Standard Model"]["delta_phi_MP"], a_need,
             a_need / anom["Standard Model"]["a_an"], phi_at_bounce, phi_after))
    # (5) what is left
    left = {}
    chi = 14.1e3
    RH = SL.DH
    for Nt in (62.9, 65.0, 70.0):
        o = timeline(Nt, None, mu=mu_conv)
        lam = o["lam"]
        lam_noconv = timeline(Nt, None)["lam"]
        lP = np.sqrt(SL.hbar * SL.G / SL.c_SI**3)
        R_obs_B = o["a_B"] * SL.background()["eta_0_Mpc"] * SL.Mpc
        left["%g" % Nt] = dict(lam=lam, ancestral_horizon_radius_m=chi * SL.Mpc / lam, inherited_entropy_share=lam**-3,
                               lam_no_conversion=lam_noconv, inherited_entropy_share_no_conversion=lam_noconv**-3,
                               observable_universe_at_bounce_lP=R_obs_B / lP,
                               hawking_points_one_per_cluster=1e6 * (chi / RH)**3 / lam**3,
                               hawking_points_every_black_hole=1e22 * (chi / RH)**3 / lam**3,
                               dust_image_over_Lambda_no_conversion=-Om_m / np.sqrt(Om_L * Om_r) / timeline(Nt, None)["lam"])
        print("(5) N_tot=%g: lambda=%.2e, ancestral radius of our horizon sphere %.2e m, inherited entropy share %.1e,"
              " Hawking points %.0e / %.0e, dust image (no conversion) %.1e Lambda" % (
                  Nt, lam, chi * SL.Mpc / lam, lam**-3, left["%g" % Nt]["hawking_points_one_per_cluster"],
                  left["%g" % Nt]["hawking_points_every_black_hole"], left["%g" % Nt]["dust_image_over_Lambda_no_conversion"]))
    out["what_is_left"] = left
    with open(os.path.join(RES, "inflation_after_bounce.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/inflation_after_bounce.json")


if __name__ == "__main__":
    main()
