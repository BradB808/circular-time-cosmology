"""
fade_transfer.py -- the per-aeon transfer of the scalar datum that actually crosses the crossover.

What crosses Penrose's crossover Sigma is the radiation that reaches future infinity. On the check
side the Einstein equations make uniform-density slices constant-proper-time slices, so the next
bang's curvature perturbation is the curvature on slices of uniform (conformal) radiation density,

    zeta_r = zeta_a + (1/4) delta ln rho_g = -phi + delta_r / 4      (Newtonian gauge, at Sigma),

not the comoving curvature R of the matter (the paper's earlier assumption A15, with transfer T_m).
This script computes T_zeta(k) = zeta_r(Sigma) / zeta(bang) in the "fade" scenario: the aeon is
Planck 2018 LCDM, its dust stays until a >> 1 (so its potentials decay) and then disappears without
handing energy to the radiation; only the CMB photons and the neutrinos reach Sigma.

Method. Linear Einstein-Boltzmann system in conformal Newtonian gauge (Ma & Bertschinger 1995
conventions, ds^2 = a^2[-(1+2 psi) dtau^2 + (1-2 phi) dx^2]), time variable ln a from a = 1e-7 to
1e5, adiabatic growing-mode initial conditions with neutrinos (zeta = 1 at the bang). CDM, baryons,
photons tightly coupled to the baryons until z_* = 1089.92 (instantaneous recombination) and then
free streaming, massless neutrinos free streaming throughout (hierarchies truncated at l = L,
Ma-Bertschinger closure). The monopoles at Sigma are not read off the truncated hierarchy but from
the exact line-of-sight solution of the collisionless Boltzmann equation, integrated by parts so
that no time derivative of the potentials is needed:

    zeta_X(Sigma) = [Theta_0 - phi]_e j0(k D_e) - (theta_e/k) j1(k D_e)
                    - k Int_e^Sigma (phi + psi) j1(k (tau_inf - tau)) dtau,

with e = last scattering for photons (D_e = tau_inf - tau_*) and e = the initial time for
neutrinos. For k -> 0 this gives zeta_X = zeta (conservation). The radiation datum is the
energy-weighted mean of the species that are still radiation at Sigma.
Not included: finite recombination width, Silk damping, reionisation, neutrino masses in the
dynamics, nonlinear potentials (k >~ 0.1/Mpc). Above k ~ 0.05/Mpc the values oscillate in sign
with period pi/(tau_inf - tau_*) and are already below 1e-3.

Outputs:
 (1) T_zeta(k) for photons, for neutrinos and for three radiation contents at Sigma (photons plus
     three massless neutrino species, plus one, photons only), next to the matter transfer of the
     same code and the Eisenstein-Hu fit used by statistical_loop.py.
 (2) Where |T_zeta| crosses 1, 0.5, 0.1, 0.01; its maximum; the small-k coefficient
     T_zeta = 1 + c k^2 from the Boltzmann runs and, independently, from
     c = -(1/3) Int_0^tau_inf (tau_inf - tau)(1 + phi + psi) dtau.
 (3) Convergence: L = 40 -> 80, rtol 1e-8 -> 1e-9, quadrature 16 -> 32 points per pi.
 (4) The late-ISW form T_zeta ~ (pi/2)(6/5) H_L D_inf T_m(k)/k for k >> 1/tau_inf.
 (5) The stationary chain with a comoving stretch lambda between aeons (lambda^4 = m_Sigma/m_bang):
     P*(k)/N = sum_j prod_{i=1..j} T_zeta(lambda^i k)^2 for a scale-invariant fresh power N, for
     lambda = 1 (the paper's earlier alpha = 1) and for the stretch set by Standard-Model particle
     thresholds alone (g* = 106.75 at the bang, entropy conserved), with photons only, one or three
     massless neutrino species still radiation at Sigma.

Run:  ../.venv/bin/python fade_transfer.py      Writes results/fade_transfer.json and
      figures/fade_transfer.png (copied to ../Final_Paper/figures/ if that folder exists).
"""
import json
import os
import shutil
from multiprocessing import Pool

import numpy as np
from scipy.integrate import simpson, solve_ivp
from scipy.interpolate import CubicSpline
from scipy.special import spherical_jn
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import statistical_loop as SL

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results"); FIG = os.path.join(HERE, "figures")
PAPER_FIG = os.path.join(HERE, "..", "paper", "figures")
os.makedirs(RES, exist_ok=True); os.makedirs(FIG, exist_ok=True)

# ---------------------------------------------------------------- background (Planck 2018, as in statistical_loop.py)
H0 = 1.0 / SL.DH                       # 1/Mpc
Om, Og, Or, OL = SL.Om_m, SL.Om_g, SL.Om_r, SL.Om_L
On = Or - Og                           # massless-neutrino density (N_eff = 3.046)
Ob = SL.obh2 / SL.h**2
Oc = Om - Ob
a_star = 1.0 / (1.0 + SL.z_star)
EHP = SL.eh_parameters()


def T_eh(k):
    return SL.T_eh_full(np.atleast_1d(np.asarray(k, float)), EHP)


def calH(a):
    return a * H0 * np.sqrt(Or / a**4 + Om / a**3 + OL)


_lna = np.linspace(np.log(1e-9), np.log(1e7), 16001)
_sol = solve_ivp(lambda x, y: [1.0 / calH(np.exp(x))], [_lna[0], _lna[-1]],
                 [np.exp(_lna[0]) / (H0 * np.sqrt(Or))], t_eval=_lna, rtol=1e-12, atol=1e-16, method="DOP853")
_tau = _sol.y[0]
tau_of_lna = CubicSpline(_lna, _tau)
lna_of_tau = CubicSpline(_tau, _lna)
tau_inf = _tau[-1] + 1.0 / (np.exp(_lna[-1]) * H0 * np.sqrt(OL))
tau_star = float(tau_of_lna(np.log(a_star)))
tau_0 = float(tau_of_lna(0.0))


def _growth():
    def rhs(x, y):
        a = np.exp(x); E2 = Om / a**3 + OL
        dlnE = (-3 * Om / a**3) / (2 * E2)
        return [y[1], -(2 + dlnE) * y[1] + 1.5 * (Om / a**3) / E2 * y[0]]
    xs = np.linspace(np.log(1e-4), np.log(1e7), 8001)
    s = solve_ivp(rhs, [xs[0], xs[-1]], [1e-4, 1e-4], t_eval=xs, rtol=1e-11, atol=1e-16, method="DOP853")
    return CubicSpline(xs, s.y[0])


D_of_lna = _growth()
A_I, A_END = 1e-7, 1e5
RNU = On / (On + Og)


# ---------------------------------------------------------------- Einstein-Boltzmann system
def rhs_factory(k, L, phase):
    """phase 1: photons tightly coupled to baryons; phase 2: photons free streaming.
    y = [phi, delta_c, theta_c, delta_b, theta_b (= theta_gamma in phase 1), F_gamma(0..L), F_nu(0..L)]."""
    ig, inu = 5, 5 + L + 1
    ell = np.arange(L + 1)

    def rhs(x, y):
        a = np.exp(x); cH = calH(a); tau = float(tau_of_lna(x))
        phi, dc, tc, db, tb = y[:5]
        Fg = y[ig:ig + L + 1]; Fn = y[inu:inu + L + 1]
        gc, gb = 1.5 * H0**2 * Oc / a, 1.5 * H0**2 * Ob / a
        gg, gn = 1.5 * H0**2 * Og / a**2, 1.5 * H0**2 * On / a**2
        psi = phi - 2.0 * (gg * Fg[2] + gn * Fn[2]) / k**2
        S = gc * dc + gb * db + gg * Fg[0] + gn * Fn[0]
        dphi = -cH * psi - (k * k * phi + S) / (3.0 * cH)
        out = np.empty_like(y)
        out[0] = dphi
        out[1] = -tc + 3 * dphi
        out[2] = -cH * tc + k * k * psi
        out[3] = -tb + 3 * dphi
        dFn = np.empty(L + 1)
        dFn[0] = -k * Fn[1] + 4 * dphi
        dFn[1] = (k / 3.0) * (Fn[0] - 2 * Fn[2]) + (4 * k / 3.0) * psi
        dFn[2:L] = k / (2 * ell[2:L] + 1) * (ell[2:L] * Fn[1:L - 1] - (ell[2:L] + 1) * Fn[3:L + 1])
        dFn[L] = k * Fn[L - 1] - (L + 1) * Fn[L] / tau
        out[inu:inu + L + 1] = dFn
        dFg = np.zeros(L + 1)
        if phase == 1:
            R = 0.75 * Ob * a / Og
            dFg[0] = -(4.0 / 3.0) * tb + 4 * dphi
            out[4] = (-cH * R * tb + k * k * Fg[0] / 4.0) / (1 + R) + k * k * psi
        else:
            dFg[0] = -k * Fg[1] + 4 * dphi
            dFg[1] = (k / 3.0) * (Fg[0] - 2 * Fg[2]) + (4 * k / 3.0) * psi
            dFg[2:L] = k / (2 * ell[2:L] + 1) * (ell[2:L] * Fg[1:L - 1] - (ell[2:L] + 1) * Fg[3:L + 1])
            dFg[L] = k * Fg[L - 1] - (L + 1) * Fg[L] / tau
            out[4] = -cH * tb + k * k * psi
        out[ig:ig + L + 1] = dFg
        return out / cH

    def psi_of(x, y):
        a = np.exp(x)
        gg, gn = 1.5 * H0**2 * Og / a**2, 1.5 * H0**2 * On / a**2
        return y[0] - 2.0 * (gg * y[ig + 2] + gn * y[inu + 2]) / k**2
    return rhs, psi_of, ig, inu


def initial_state(k, L):
    _, _, ig, inu = rhs_factory(k, L, 1)
    tau_i = float(tau_of_lna(np.log(A_I)))
    y0 = np.zeros(5 + 2 * L + 2)
    psi0 = -1.0 / (1.5 + 0.4 * RNU); phi0 = (1 + 0.4 * RNU) * psi0     # zeta = 1
    th0 = 0.5 * k * k * tau_i * psi0
    y0[0] = phi0; y0[1] = y0[3] = -1.5 * psi0; y0[2] = y0[4] = th0
    y0[ig] = -2 * psi0
    y0[inu] = -2 * psi0; y0[inu + 1] = 4 * th0 / (3 * k); y0[inu + 2] = 2 * (k * tau_i)**2 * psi0 / 15.0
    return y0, tau_i, phi0, th0


def solve(k, L, rtol):
    xi, xs, xe = np.log(A_I), np.log(a_star), np.log(A_END)
    rhs1, psi_of, ig, inu = rhs_factory(k, L, 1)
    rhs2 = rhs_factory(k, L, 2)[0]
    y0, tau_i, phi0, th0 = initial_state(k, L)
    s1 = solve_ivp(rhs1, [xi, xs], y0, method="LSODA", rtol=rtol, atol=1e-11, dense_output=True)
    ys = s1.y[:, -1].copy()
    ys[ig + 1] = 4 * ys[4] / (3 * k)        # photon dipole from the common velocity at decoupling
    s2 = solve_ivp(rhs2, [xs, xe], ys, method="LSODA", rtol=rtol, atol=1e-11, dense_output=True)
    return s1, s2, psi_of, ig, inu, y0, tau_i, phi0, th0


def run(k, L=40, rtol=1e-8, npi=16):
    s1, s2, psi_of, ig, inu, y0, tau_i, phi0, th0 = solve(k, L, rtol)
    xs, xe = np.log(a_star), np.log(A_END)
    tau_e = float(tau_of_lna(xe))
    hstep = min(np.pi / (npi * k), 1.0)

    def grid(t0, t1):
        n = int(np.ceil((t1 - t0) / hstep)); n += (n % 2); n = max(n, 200)
        return np.linspace(t0, t1, n + 1)

    def pots(taus, sol):
        xg = lna_of_tau(taus); Y = sol.sol(xg)
        return Y[0], np.array([psi_of(xg[i], Y[:, i]) for i in range(len(taus))])

    def los(tg, ph, ps):
        x = k * (tau_inf - tg)
        return -k * simpson((ph + ps) * spherical_jn(1, x), x=tg)

    tA = grid(tau_i, tau_star); phA, psA = pots(tA, s1)
    tB = grid(tau_star, tau_e); phB, psB = pots(tB, s2)
    IA, IB = los(tA, phA, psA), los(tB, phB, psB)
    yst = s1.y[:, -1]
    phis, psis = yst[0], psi_of(xs, yst)
    xst = k * (tau_inf - tau_star)
    j0s, j1s = spherical_jn(0, xst), spherical_jn(1, xst)
    Th0s, ths = yst[ig] / 4.0, yst[4]
    zeta_g = (Th0s - phis) * j0s - (ths / k) * j1s + IB
    xi_ = k * (tau_inf - tau_i)
    zeta_n = (y0[inu] / 4.0 - phi0) * spherical_jn(0, xi_) - (th0 / k) * spherical_jn(1, xi_) + IA + IB
    ym = s2.sol(np.log(1e3))
    phe, pse = phB[-1], psB[-1]
    isw = IB + (phe + pse) - (phis + psis) * j0s        # = Int (phi' + psi') j0 dtau (derivative form)
    return dict(k=float(k), zeta_gamma=float(zeta_g), zeta_nu=float(zeta_n),
                aphi_late=float(ym[0] * 1e3), sw_part=float((Th0s + psis) * j0s - (ths / k) * j1s), isw_part=float(isw),
                lss_amplitude=float(np.hypot(Th0s - phis, ths / k)))


def _run(args):
    return run(*args)


def smallk_integral(k=1e-5, L=40):
    """c = -(1/3) Int_0^tau_inf (tau_inf - tau)(1 + phi + psi) dtau for k -> 0 (independent of the LOS formula)."""
    s1, s2, psi_of, ig, inu, y0, tau_i, phi0, th0 = solve(k, L, 1e-9)
    tot = 0.0
    for sol, t0, t1 in ((s1, tau_i, tau_star), (s2, tau_star, float(tau_of_lna(np.log(A_END))))):
        t = np.linspace(t0, t1, 40001); x = lna_of_tau(t); Y = sol.sol(x)
        ps = np.array([psi_of(x[i], Y[:, i]) for i in range(len(t))])
        tot += simpson((tau_inf - t) * (1 + Y[0] + ps), x=t)
    return -tot / 3.0


# ---------------------------------------------------------------- stretch from particle thresholds
def gstar_factor(Neff=SL.Neff, g_bang=106.75):
    """m_today/m_bang for adiabatic evolution: m = rho a^4 ~ g* g*s^(-4/3)."""
    gs_today = 2.0 + (7.0 / 8.0) * 2.0 * Neff * (4.0 / 11.0)
    g_today = 2.0 + (7.0 / 8.0) * 2.0 * Neff * (4.0 / 11.0)**(4.0 / 3.0)
    return (g_today * gs_today**(-4.0 / 3.0)) / (g_bang * g_bang**(-4.0 / 3.0)), g_today, gs_today


def chain_ratio(kp, lam, Tfun, jmax=4000):
    """P*(k)/N = sum_j prod_{i=1..j} T(lambda^i k)^2 for scale-invariant N; returns (value, converged)."""
    s, prod = 1.0, 1.0
    for j in range(1, jmax):
        prod *= Tfun(kp * lam**j)**2
        s += prod
        if prod < 1e-15:
            return s, True
    return s, False


def main():
    out = {"inputs": dict(Om_m=Om, Om_b=Ob, Om_c=Oc, Om_gamma=Og, Om_nu=On, Om_L=OL, H0_per_Mpc=H0,
                          z_star=SL.z_star, a_initial=A_I, a_end=A_END, L=40, rtol=1e-8, points_per_pi=16),
           "background": dict(tau_star_Mpc=tau_star, tau_0_Mpc=tau_0, tau_inf_Mpc=tau_inf,
                              D_inf_over_D_today=float(D_of_lna(np.log(1e7)) / D_of_lna(0.0)))}
    print("tau_* = %.2f Mpc, tau_0 = %.1f Mpc, tau_inf = %.1f Mpc" % (tau_star, tau_0, tau_inf))

    table_k = [1e-5, 3e-5, 1e-4, 1.44e-4, 1.75e-4, 2e-4, 3e-4, 5e-4, 1e-3, 2e-3, 3e-3, 5e-3, 1e-2, 2e-2,
               3e-2, 5e-2, 0.1, 0.2, 0.3]
    # round the log grid to 12 significant digits so that its end points coincide exactly with the
    # table values on every platform (np.logspace can be one ulp off, which would duplicate 1e-5)
    grid = [float(f"{x:.12g}") for x in np.logspace(-5, np.log10(0.3), 73)]
    ks = np.unique(np.concatenate([grid, table_k]))
    with Pool(min(8, os.cpu_count() or 1)) as p:
        res = p.map(_run, [(float(k),) for k in ks], chunksize=1)
    k = np.array([r["k"] for r in res])
    zg = np.array([r["zeta_gamma"] for r in res]); zn = np.array([r["zeta_nu"] for r in res])
    w3 = On / (Og + On); w1 = (On / 3.0) / (Og + On / 3.0)
    T3 = (1 - w3) * zg + w3 * zn; T1 = (1 - w1) * zg + w1 * zn; T0 = zg
    Tm_code = np.array([r["aphi_late"] for r in res]); Tm_code = Tm_code / Tm_code[0]
    Tm_eh = T_eh(k)
    tab = []
    for kk in table_k:
        i = int(np.argmin(np.abs(k - kk)))
        tab.append(dict(k=float(k[i]), T_photons_3nu=float(T3[i]), T_photons_1nu=float(T1[i]), T_photons=float(T0[i]),
                        T_neutrinos=float(zn[i]), T_m_code=float(Tm_code[i]), T_m_EH=float(Tm_eh[i])))
    out["table"] = tab
    print("\n%9s %10s %10s %10s %10s %9s %9s" % ("k/Mpc^-1", "T(g+3nu)", "T(g+1nu)", "T(g)", "T(nu)", "Tm code", "Tm EH"))
    for r in tab:
        print("%9.3e %+10.4e %+10.4e %+10.4e %+10.4e %9.4f %9.4f" % (r["k"], r["T_photons_3nu"], r["T_photons_1nu"],
                                                                     r["T_photons"], r["T_neutrinos"], r["T_m_code"], r["T_m_EH"]))
    thr = {}
    for t in (1.0, 0.5, 0.1, 0.01):
        above = k[np.abs(T3) >= t]
        thr["last_k_with_abs_T_ge_%g" % t] = float(above.max()) if above.size else None
    i = int(np.argmax(T3))
    out["thresholds"] = thr
    out["maximum"] = dict(T=float(T3[i]), k=float(k[i]), T_photons_only=float(zg.max()), k_photons_only=float(k[np.argmax(zg)]))
    c_boltz = float((T3[0] - 1.0) / k[0]**2)
    c_int = smallk_integral()
    out["small_k"] = dict(coefficient_boltzmann_Mpc2=c_boltz, coefficient_integral_Mpc2=c_int,
                          free_streaming_part_Mpc2=float(-tau_inf**2 / 6.0), infall_part_Mpc2=float(c_int + tau_inf**2 / 6.0),
                          k1_per_Mpc=float(1.0 / np.sqrt(c_int)))
    print("\nthresholds:", thr)
    print("maximum T = %.4f at k = %.3e /Mpc" % (T3[i], k[i]))
    print("small-k: c = %.4e (Boltzmann) vs %.4e (integral) Mpc^2; free streaming %.4e, infall %.4e; k1 = %.3e /Mpc"
          % (c_boltz, c_int, -tau_inf**2 / 6.0, c_int + tau_inf**2 / 6.0, 1 / np.sqrt(c_int)))
    HL = H0 * np.sqrt(OL); Dinf = float(D_of_lna(np.log(1e7)))
    tail = (np.pi / 2) * (6.0 / 5.0) * HL * Dinf * Tm_eh / k
    isw = np.array([r["isw_part"] for r in res])
    sel = k >= 0.01
    out["late_isw_form"] = dict(coefficient_per_Mpc=float((np.pi / 2) * (6.0 / 5.0) * HL * Dinf), D_inf=Dinf,
                                ratio_isw_to_formula_min=float((isw / tail)[sel].min()),
                                ratio_isw_to_formula_max=float((isw / tail)[sel].max()))
    print("late-ISW form: T ~ %.3e T_m/k; numerical/formula ratio for k >= 0.01: %.3f to %.3f"
          % (out["late_isw_form"]["coefficient_per_Mpc"], out["late_isw_form"]["ratio_isw_to_formula_min"],
             out["late_isw_form"]["ratio_isw_to_formula_max"]))
    conv = []
    for kk in (1e-4, 1e-3, 1e-2, 0.1):
        a_ = run(kk); b_ = run(kk, L=80, rtol=1e-9, npi=32)
        conv.append(dict(k=kk, zeta_gamma=a_["zeta_gamma"], zeta_gamma_fine=b_["zeta_gamma"],
                         rel_change=abs(b_["zeta_gamma"] / a_["zeta_gamma"] - 1),
                         zeta_nu=a_["zeta_nu"], zeta_nu_fine=b_["zeta_nu"],
                         rel_change_nu=abs(b_["zeta_nu"] / a_["zeta_nu"] - 1)))
    out["convergence"] = conv
    print("convergence (L 40->80, rtol 1e-8->1e-9, 16->32 pts/pi): photons", ["%.1e" % c["rel_change"] for c in conv],
          "neutrinos", ["%.1e" % c["rel_change_nu"] for c in conv])

    # ---------- the chain
    c2 = c_int

    def make_T(tabT):
        def f(q):
            if q < k[0]:
                return 1.0 + c2 * q * q
            if q > k[-1]:
                return 0.0
            return float(np.interp(np.log(q), np.log(k), tabT))
        return f
    gfac, g_today, gs_today = gstar_factor()
    nu_share = On / (Og + On)                       # neutrino share of the radiation constant today
    cases = {"photons_3nu": (gfac, make_T(T3)),
             "photons_1nu": (gfac * (1 - nu_share + nu_share / 3.0), make_T(T1)),
             "photons_only": (gfac * (1 - nu_share), make_T(T0))}
    out["stretch_from_thresholds"] = dict(g_bang=106.75, g_today=g_today, gs_today=gs_today,
                                          m_today_over_m_bang=gfac,
                                          lam={c: float(v[0]**0.25) for c, v in cases.items()},
                                          m_Sigma_over_m_bang={c: float(v[0]) for c, v in cases.items()})
    print("\nstretch from SM thresholds: m_today/m_bang = %.4f; lambda =" % gfac,
          {c: round(v[0]**0.25, 4) for c, v in cases.items()})
    T3f = make_T(T3)
    lam1 = []
    for q in (5e-4, 1e-3, 3e-3, 1e-2):
        T = T3f(q); lam1.append(dict(k=q, T=T, P_over_N=1.0 / (1.0 - T * T)))
    out["chain_lambda_1"] = dict(no_stationary_state_below_k=thr["last_k_with_abs_T_ge_1"], values=lam1)
    print("lambda = 1: no stationary state for k < %.3e; P*/N:" % thr["last_k_with_abs_T_ge_1"],
          ["k=%.0e: %.4f" % (d["k"], d["P_over_N"]) for d in lam1])
    chains = {}
    for c, (mr, Tf) in cases.items():
        lam = mr**0.25
        row = {}
        for q in (1e-5, 1e-4, 1.44e-4, 1e-3, 1e-2):
            v, ok = chain_ratio(q, lam, Tf)
            row["%g" % q] = dict(P_over_N=v, converged=ok)
        chains[c] = dict(lam=lam, values=row)
        print("lambda = %.4f (%s): P*/N" % (lam, c), {kk: round(d["P_over_N"], 3) for kk, d in row.items()})
    out["chain_thresholds"] = chains
    out["curve"] = dict(k=k.tolist(), T_photons_3nu=T3.tolist(), T_photons_1nu=T1.tolist(), T_photons=T0.tolist(),
                        T_m_EH=Tm_eh.tolist())

    fig, ax = plt.subplots(figsize=(7.2, 4.4))
    ax.loglog(k, np.abs(T3), "-", color="C0", lw=1.6, label=r"$|T_\zeta|$: curvature on uniform-radiation slices (crosses)")
    ax.loglog(k, Tm_eh, "--", color="C3", lw=1.4, label=r"$T_m$: comoving curvature (earlier assumption A15)")
    ax.axhline(1.0, color="0.5", lw=0.8)
    ax.axvspan(k[0], thr["last_k_with_abs_T_ge_1"], color="C1", alpha=0.12, lw=0,
               label=r"$T_\zeta>1$ (no stationary state if $\lambda=1$)")
    ax.set_xlabel(r"$k$ [Mpc$^{-1}$]"); ax.set_ylabel("transfer from the bang to the crossover")
    ax.set_ylim(1e-5, 3); ax.set_xlim(k[0], k[-1])
    ax.set_title("What one aeon hands on (matter fades, photons and neutrinos free-stream to $\\Sigma$)", fontsize=10)
    ax.legend(fontsize=8, loc="lower left")
    fig.tight_layout()
    figpath = os.path.join(FIG, "fade_transfer.png")
    fig.savefig(figpath, dpi=150)
    if os.path.isdir(PAPER_FIG):
        shutil.copy(figpath, os.path.join(PAPER_FIG, "fade_transfer.png"))
    with open(os.path.join(RES, "fade_transfer.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/fade_transfer.json and figures/fade_transfer.png")


if __name__ == "__main__":
    main()
