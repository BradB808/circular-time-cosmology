"""
inflation_start.py -- what can, and what cannot, put the inflaton on its plateau after a radiation bounce.

Setting (paper, Sec. 9): every aeon begins with a loop-quantum radiation bounce at rho_c = 0.41 rho_Pl
(the radiation that crossed), followed by a Starobinsky plateau. In R + R^2/(6M^2) gravity the scalaron
is F = 1 + R/(3M^2); in the Einstein frame it is the canonical field phi = sqrt(3/2) ln F with
V = V0 (1 - exp(-sqrt(2/3) phi))^2, and matter pushes it only through its trace rho - 3p. Units: reduced
Planck mass M_P = 1, kappa = 8 pi G = 1, so rho_c = 0.41 (8 pi)^2 = 258.98 and M^2 = 4 V0/3.

(1) The loop-quantum fluid rho_eff = rho(1 - rho/rho_c), p_eff = rho/3 - (5/3) rho^2/rho_c minimally coupled
    in the Jordan frame of R + R^2/(6M^2): the exact M -> 0 solution a_J ~ (t0 - t)^(1/2),
    F = 1 + rho/(3 rho_c) (sympy residuals of the trace, 00 and R = 0 equations; Lean:
    InflationStart.jordan_exact_solution), its numbers, and a direct integration of the Jordan-frame
    system at the fitted M showing that the matter frame never turns around (no bounce).
(2) The linear estimate: J = (1/2) I_{3/4} I_{5/4} = 2 pi (closed form and quadrature), the pushes
    sqrt(6) pi and sqrt(3/2) ln(1 + 2 pi), and the scalaron kinetic energy the linear solution needs at the
    bounce, I_{5/4}^2/4 rho_c, which exceeds rho_c (the estimate is invalid).
(3) Curvature locking: a Jordan-frame turning point at rho <= 2 rho_c needs (F - 1)^2 <= 8 rho_c/(3 M^2)
    (Lean: InflationStart.turning_bound), i.e. phi already above the plateau's eternal threshold.
(4) The published Jordan-frame loop quantization (effective Hamiltonian of Zhang, Artymowski and Ma,
    arXiv:1211.4183, Eq. 21, with Brans-Dicke omega = 0, i.e. beta = 3, radiation and the R^2 potential):
    from rest at the bounce F only decreases (Lean: InflationStart.published_never_rises) and settles
    near 0.52 (phi = -0.8).
(5) Holonomy correction in the Einstein frame: radiation is traceless, so a scalaron at rest is moved
    only by its own potential gradient (computed through the bounce from rest at phi = 0 and 5.5).
(6) The start is a floor: the smallest phi_B (field at rest at the bounce, full dynamics through the
    radiation era) for N_tot = 60, 62, 65, 70 e-folds of accelerated expansion, the slow-roll count for
    comparison, the eternal-inflation ceiling Delta^2_zeta = 1, and dN_tot/dphi_B.
(7) The trace push: after an Einstein-frame bounce, matter with a trace coupled to the Jordan metric lifts
    the scalaron (F ~ a_J^(1-3w); Lean: InflationStart.trace_attractor, climb_rate, kinetic_share_le).
    Thresholds for a dust fraction at the bounce and for a whole plasma with constant w, the Kaluza-Klein
    gas w = 1/9, and the largest kinetic share on the way.

Run:  ../.venv/bin/python inflation_start.py     Writes results/inflation_start.json
"""
import json
import os
import time

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

HERE = os.path.dirname(os.path.abspath(__file__))
RC = 0.41 * (8 * np.pi) ** 2          # rho_c in reduced Planck units
V0 = 1.0933e-10                        # fitted to A_s (inflation_after_bounce.py)
M2 = 4 * V0 / 3                        # scalaron mass^2
A2 = np.sqrt(2 / 3)
TB = np.sqrt(3 / (4 * RC))             # bounce time scale t_B


def V(p):
    return V0 * (1 - np.exp(-A2 * p)) ** 2


def Vp(p):
    return 2 * V0 * A2 * np.exp(-A2 * p) * (1 - np.exp(-A2 * p))


# ----------------------------------------------------------------------------------------------- (1)
def jordan_fluid():
    s, rc = sp.symbols("s rho_c", positive=True)
    rho = sp.Rational(3, 4) / s ** 2
    H = -1 / (2 * s)
    F = 1 + rho / (3 * rc)
    d = lambda X: -sp.diff(X, s)                     # d/dt with t = t0 - s
    res = {
        "trace_eq": sp.simplify(d(d(F)) + 3 * H * d(F) - sp.Rational(4, 3) * rho ** 2 / rc),
        "eq_00": sp.simplify(3 * H * (F * H + d(F)) - rho * (1 - rho / rc)),
        "R_J": sp.simplify(6 * (d(H) + 2 * H ** 2)),
    }
    out = {"sympy_residuals": {k: str(v) for k, v in res.items()}}
    # numbers on the exact solution
    out["phi_at_rho_c"] = float(np.sqrt(1.5) * np.log(4 / 3))
    out["einstein_turning_rho_over_rho_c"] = 3.0
    out["phi_at_einstein_turning"] = float(np.sqrt(1.5) * np.log(2))
    # scalaron kinetic energy at the Einstein turning point, in units of rho_c (exact: 3/2)
    ss = sp.symbols("ss", positive=True)
    y = sp.Rational(3, 4) / (ss ** 2 * rc)
    Fy = 1 + y / 3
    phi = sp.sqrt(sp.Rational(3, 2)) * sp.log(Fy)
    dphi_dtE = -sp.diff(phi, ss) / sp.sqrt(Fy)        # dt_E = sqrt(F) dt_J, d/dt_J = -d/ds
    ke = sp.simplify((dphi_dtE ** 2 / 2).subs(ss, 1 / (2 * sp.sqrt(rc))) / rc)
    out["scalaron_KE_at_einstein_turning_over_rho_c"] = float(ke)
    out["rho_over_rho_c_where_phi_reaches_5p55"] = float(3 * (np.exp(5.55 / np.sqrt(1.5)) - 1))

    # direct integration of the Jordan-frame system at the fitted M (rho_J ~ a^-4, LQC fluid):
    #   H' = -2 H^2 + M^2 (F - 1)/2   (curvature locking, exact on every solution),
    #   F'' + 3 H F' + M^2 (F - 1) = (4/3) rho^2/rho_c,
    # with the 00 constraint 3 H (F H + F') = rho (1 - rho/rho_c) + (3/4) M^2 (F - 1)^2 imposed only at the
    # start (contracting root) and monitored. The constraint's two roots for H merge at rho = 3 rho_c, where
    # the Einstein frame turns, so H is evolved, not solved for. Started at y = 1e-4 on F = 1 + y/3.
    yi = 1e-4

    def rho_of(lna):
        return RC * yi * np.exp(-4 * lna)

    def con(lna, H, F, Fd):
        r = rho_of(lna)
        return (3 * H * (F * H + Fd) - r * (1 - r / RC) - 0.75 * M2 * (F - 1) ** 2) / r

    def rhs(t, z):
        lna, H, F, Fd = z
        r = rho_of(lna)
        return [H, -2 * H ** 2 + M2 * (F - 1) / 2, Fd, -3 * H * Fd - M2 * (F - 1) + (4 / 3) * r ** 2 / RC]

    Fi = 1 + yi / 3
    H = -np.sqrt(rho_of(0) * (1 - yi) / (3 * Fi))
    for _ in range(6):                     # consistent (H, F') on the attractor: F' = -(4/3) H y
        Fd = -(4 / 3) * H * yi
        S = rho_of(0) * (1 - yi) + 0.75 * M2 * (Fi - 1) ** 2
        H = (-3 * Fd - np.sqrt(9 * Fd ** 2 + 12 * Fi * S)) / (6 * Fi)
    stop = lambda t, z: rho_of(z[0]) / RC - 300.0
    stop.terminal = True
    sol = solve_ivp(rhs, [0, 1e9], [0.0, H, Fi, -(4 / 3) * H * yi], method="DOP853", rtol=1e-12,
                    atol=1e-14, events=stop)
    ys = rho_of(sol.y[0]) / RC
    Hs, Fs = sol.y[1], sol.y[2]
    out["integration"] = {
        "status": int(sol.status), "y_start": yi, "y_end": float(ys[-1]),
        "max_H_J_over_sqrt_rho_c": float(np.max(Hs) / np.sqrt(RC)),
        "H_J_stays_negative": bool(np.all(Hs < 0)),
        "max_rel_dev_F_from_1_plus_y_over_3": float(np.max(np.abs(Fs / (1 + ys / 3) - 1))),
        "max_constraint_rel": float(np.max(np.abs([con(*z) for z in sol.y.T]))),
        "phi_at_y_1": float(np.sqrt(1.5) * np.log(np.interp(1.0, ys, Fs))),
        "phi_at_y_300": float(np.sqrt(1.5) * np.log(Fs[-1])),
    }
    return out


# ----------------------------------------------------------------------------------------------- (2)
def linear_estimate():
    I = lambda s: mp.sqrt(mp.pi) * mp.gamma(s - mp.mpf(1) / 2) / mp.gamma(s)
    J_closed = I(mp.mpf(3) / 4) * I(mp.mpf(5) / 4) / 2
    # nested quadrature with tau = tan(theta): J = int cos^{-1/2} [int_{-pi/2}^{theta} cos^{1/2}]
    inner = lambda th: quad(lambda u: np.cos(u) ** 0.5, -np.pi / 2, th, epsabs=1e-13, epsrel=1e-13)[0]
    J_quad = quad(lambda th: np.cos(th) ** -0.5 * inner(th), -np.pi / 2, np.pi / 2, limit=400,
                  epsabs=1e-12, epsrel=1e-12)[0]
    I54 = float(I(mp.mpf(5) / 4))
    return {
        "J_closed_form": float(J_closed), "J_quadrature": J_quad, "two_pi": 2 * np.pi,
        "einstein_linear_push": float(3 / mp.sqrt(6) * J_closed),
        "F_linear_push_phi": float(mp.sqrt(1.5) * mp.log(1 + J_closed)),
        "linear_KE_at_bounce_over_rho_c": I54 ** 2 / 4,
    }


# ----------------------------------------------------------------------------------------------- (3)
def curvature_locking():
    Fm1 = np.sqrt(8 * RC / (3 * M2))
    return {"turning_at_2rho_c_needs_F_minus_1_below": float(Fm1),
            "turning_at_2rho_c_needs_phi_below": float(np.sqrt(1.5) * np.log(1 + Fm1))}


# ----------------------------------------------------------------------------------------------- (4)
def published_jordan():
    beta = 3.0
    Th = np.sqrt(RC / 3)
    A, C, B = 3 * Th / 4, 3 * Th / (4 * RC), 4 * RC / (3 * Th * beta)
    M = np.sqrt(M2)
    vB = 1.0 / C
    b, lv, F, P = sp.symbols("b lv F P", real=True)
    v = sp.exp(lv)
    X = sp.Rational(3, 4) * v * sp.sin(b) + P * F
    rho = RC * (vB / v) ** sp.Rational(4, 3)
    Ham = -A * v * sp.sin(b) ** 2 / F + B * X ** 2 / (v * F) + C * v * (rho + sp.Rational(3, 4) * M ** 2 * (F - 1) ** 2)
    eqs = [2 * sp.diff(Ham, lv) / v, -2 * sp.diff(Ham, b) / v, sp.diff(Ham, P), -sp.diff(Ham, F)]
    f = sp.lambdify((b, lv, F, P), eqs, "numpy")
    fH = sp.lambdify((b, lv, F, P), Ham, "numpy")
    frho = sp.lambdify((lv,), rho, "numpy")
    y0 = [np.pi / 2, np.log(vB), 1.0, -0.75 * vB]           # bounce, F = 1, X = 0 so F' = 0
    out = {}
    for rtol in (1e-9, 1e-10):
        ts = np.array([1, 10, 100, 1000, 10000]) * TB
        s = solve_ivp(lambda t, z: f(*z), (0, 1e4 * TB), y0, method="DOP853", rtol=rtol, atol=1e-13,
                      t_eval=ts)
        Fv = s.y[2]
        cons = max(abs(fH(*z)) / (C * np.exp(z[1]) * frho(z[1])) for z in s.y.T)
        out[f"rtol_{rtol:.0e}"] = {"F_at_tau_1_10_100_1000_10000": [float(x) for x in Fv],
                                   "phi_at_tau_10000": float(np.sqrt(1.5) * np.log(Fv[-1])),
                                   "constraint_rel_max": float(cons)}
    # sign of the source (Lean: published_source_nonpos): (a^3 F')' = -(2/3) rho (1 - cos b) <= 0
    out["F_never_above_1"] = bool(all(max(v_["F_at_tau_1_10_100_1000_10000"]) <= 1.0
                                      for v_ in out.values() if isinstance(v_, dict)))

    # an alternative, time-symmetric polymerization of the term linear in the connection,
    # X' = (3/8) v sin 2b + pi F (not a published scheme): scalaron at rest at F = 1 at tau = -100 on the
    # contracting branch, evolved through the bounce to tau = +1e4; the tail F' ~ tau^(-3/2) is added.
    X2 = sp.Rational(3, 8) * v * sp.sin(2 * b) + P * F
    Ham2 = -A * v * sp.sin(b) ** 2 / F + B * X2 ** 2 / (v * F) + C * v * (rho + sp.Rational(3, 4) * M ** 2 * (F - 1) ** 2)
    eqs2 = [2 * sp.diff(Ham2, lv) / v, -2 * sp.diff(Ham2, b) / v, sp.diff(Ham2, P), -sp.diff(Ham2, F)]
    f2 = sp.lambdify((b, lv, F, P), eqs2, "numpy")
    fX2 = sp.lambdify((b, lv, F, P), X2, "numpy")
    T = 100.0
    rho0 = RC / (1 + T * T)
    b0 = np.pi - np.arcsin(np.sqrt(rho0 / RC))
    v0 = vB * (RC / rho0) ** 0.75
    s = solve_ivp(lambda t, z: f2(*z), (0, (T + 1e4) * TB), [b0, np.log(v0), 1.0, -(3 / 8) * v0 * np.sin(2 * b0)],
                  method="DOP853", rtol=1e-11, atol=1e-13)
    bb, ll, FF, PP = s.y
    Fdot = 2 * B * fX2(bb, ll, FF, PP) / np.exp(ll)
    rr = RC * (vB / np.exp(ll)) ** (4 / 3)
    F_inf = FF[-1] + 2 * (Fdot[-1] * TB) * (s.t[-1] / TB - T)
    out["alternative_sin2b"] = {"F_at_tau_1e4": float(FF[-1]), "F_inf_with_tail": float(F_inf),
                                "phi_inf": float(np.sqrt(1.5) * np.log(F_inf)),
                                "max_KE_over_rho_rad": float(np.max(0.75 * Fdot ** 2 / rr))}
    return out


# ----------------------------------------------------------------------------------------------- (5)
def einstein_frame():
    # scalaron on the exact radiation bounce, H = t/(2(t_B^2 + t^2)), no matter coupling (traceless)
    def run(phi0):
        rhs = lambda t, z: [z[1], -3 * (t / (2 * (TB ** 2 + t ** 2))) * z[1] - Vp(z[0])]
        s = solve_ivp(rhs, (-1e3 * TB, 1e3 * TB), [phi0, 0.0], method="DOP853", rtol=1e-12, atol=1e-20)
        return float(s.y[0, -1] - phi0)
    return {"push_from_rest_at_0": run(0.0), "push_from_rest_at_5p5_over_2000_tB": run(5.5)}


# ----------------------------------------------------------------------------------------------- (6), (7)
def n_tot(eps=0.0, w=0.0, phi0=0.0):
    """Einstein-frame LQC bounce at rho_c, scalaron at rest at phi0, plasma = radiation (1 - eps) +
    a fluid with constant w (eps), both coupled to the Jordan metric. Returns N_tot (e-folds with
    eps_H < 1), the field at the onset of acceleration, and the largest kinetic share before it."""
    tau = 1 - 3 * w

    def dens(lna, p, pi):
        rr = (1 - eps) * RC * np.exp(-4 * lna)
        rw = eps * RC * np.exp(-3 * (1 + w) * lna + (3 * w - 1) / 2 * A2 * p)
        return rr, rw, 0.5 * pi * pi + V(p) + rr + rw

    def f1(t, y):
        lna, H, p, pi = y
        rr, rw, rho = dens(lna, p, pi)
        return [H, -0.5 * (pi * pi + 4 / 3 * rr + (1 + w) * rw) * (1 - 2 * rho / RC), pi,
                -3 * H * pi - Vp(p) + tau * rw / np.sqrt(6)]

    ev = lambda t, y: dens(y[0], y[2], y[3])[2] - 1e-4 * RC
    ev.terminal = True
    s1 = solve_ivp(f1, [0, 1e7], [0, 0, phi0, 0], method="DOP853", rtol=1e-11, atol=1e-14, events=ev)
    lna1, _, p1, pi1 = s1.y[:, -1]

    def Hof(N, p, pi):
        rr, rw, rho = dens(N, p, pi)
        return np.sqrt(rho / 3 * (1 - rho / RC)), rr, rw, rho

    def f2(N, y):
        p, pi = y
        H, rr, rw, rho = Hof(N, p, pi)
        return [pi / H, (-3 * H * pi - Vp(p) + tau * rw / np.sqrt(6)) / H]

    def epsH(N, y):
        p, pi = y
        H, rr, rw, rho = Hof(N, p, pi)
        return 0.5 * (pi * pi + 4 / 3 * rr + (1 + w) * rw) * (1 - 2 * rho / RC) / H ** 2

    on = lambda N, y: epsH(N, y) - 1
    on.terminal, on.direction = True, -1
    fizz = lambda N, y: dens(N, y[0], y[1])[2] - 1e-3 * V0      # far below the plateau: no inflation
    fizz.terminal = True
    s2 = solve_ivp(f2, [lna1, lna1 + 1e4], [p1, pi1], method="DOP853", rtol=1e-11, atol=1e-13, events=[on, fizz])
    if s2.status != 1 or len(s2.t_events[0]) == 0:
        return 0.0, float(s2.y[0, -1]), float("nan")
    No, (po, pio) = s2.t[-1], s2.y[:, -1]
    en = lambda N, y: epsH(N, y) - 1
    en.terminal, en.direction = True, +1
    s3 = solve_ivp(f2, [No + 1e-6, No + 1e9], [po, pio], method="DOP853", rtol=1e-10, atol=1e-13, events=en)
    ks = max(0.5 * pi ** 2 / Hof(N, p, pi)[3] for N, (p, pi) in zip(s2.t, s2.y.T))
    return float(s3.t[-1] - No), float(po), float(ks)


def n_tot_species(fX, Nnr):
    """As n_tot, but the trace comes from a heavy species with energy fraction fX at the bounce whose quanta
    have momentum p = m exp(Nnr)/a_J (relativistic until a_J ~ exp(Nnr)); the Jordan-frame gas is conserved,
    rho_J = n m sqrt(1 + (p/m)^2), p_J = n p^2/(3 sqrt(p^2 + m^2)), n ~ a_J^-3, and enters the Einstein frame as
    rho_J/F^2 with a_J = a_E/sqrt(F). Returns N_tot."""
    q0 = np.exp(Nnr)
    e0 = np.sqrt(1 + q0 ** 2)                      # energy per quantum at the bounce, units of m

    def gas(lna_E, p):
        lnaJ = lna_E - 0.5 * A2 * p
        q = q0 * np.exp(-lnaJ)
        e = np.sqrt(1 + q * q)
        nJ = fX * RC / e0 * np.exp(-3 * lnaJ)
        F2 = np.exp(2 * A2 * p)
        rho = nJ * e / F2
        pres = nJ * q * q / (3 * e) / F2
        return rho, pres

    def dens(lna, p, pi):
        rr = (1 - fX) * RC * np.exp(-4 * lna)
        rx, px = gas(lna, p)
        return rr, rx, px, 0.5 * pi * pi + V(p) + rr + rx

    def f1(t, y):
        lna, H, p, pi = y
        rr, rx, px, rho = dens(lna, p, pi)
        return [H, -0.5 * (pi * pi + 4 / 3 * rr + rx + px) * (1 - 2 * rho / RC), pi,
                -3 * H * pi - Vp(p) + (rx - 3 * px) / np.sqrt(6)]

    ev = lambda t, y: dens(y[0], y[2], y[3])[3] - 1e-4 * RC
    ev.terminal = True
    s1 = solve_ivp(f1, [0, 1e7], [0, 0, 0, 0], method="DOP853", rtol=1e-11, atol=1e-14, events=ev)
    lna1, _, p1, pi1 = s1.y[:, -1]

    def Hof(N, p, pi):
        rr, rx, px, rho = dens(N, p, pi)
        return np.sqrt(rho / 3 * (1 - rho / RC)), rr, rx, px, rho

    def f2(N, y):
        p, pi = y
        H, rr, rx, px, rho = Hof(N, p, pi)
        return [pi / H, (-3 * H * pi - Vp(p) + (rx - 3 * px) / np.sqrt(6)) / H]

    def epsH(N, y):
        p, pi = y
        H, rr, rx, px, rho = Hof(N, p, pi)
        return 0.5 * (pi * pi + 4 / 3 * rr + rx + px) * (1 - 2 * rho / RC) / H ** 2

    on = lambda N, y: epsH(N, y) - 1
    on.terminal, on.direction = True, -1
    fizz = lambda N, y: dens(N, y[0], y[1])[3] - 1e-3 * V0
    fizz.terminal = True
    s2 = solve_ivp(f2, [lna1, lna1 + 1e4], [p1, pi1], method="DOP853", rtol=1e-11, atol=1e-13, events=[on, fizz])
    if s2.status != 1 or len(s2.t_events[0]) == 0:
        return 0.0
    No, (po, pio) = s2.t[-1], s2.y[:, -1]
    en = lambda N, y: epsH(N, y) - 1
    en.terminal, en.direction = True, +1
    s3 = solve_ivp(f2, [No + 1e-6, No + 1e9], [po, pio], method="DOP853", rtol=1e-10, atol=1e-13, events=en)
    return float(s3.t[-1] - No)


def heavy_species():
    out = {}
    for Nnr in (0.0, 0.7, 1.0, 2.0):
        row = {"N_tot_at_fX_1": n_tot_species(0.999, Nnr)}
        for Nt in (60, 70):
            row[f"fX_needed_for_{Nt}"] = (brentq(lambda f: n_tot_species(f, Nnr) - Nt, 0.05, 0.999, xtol=1e-5)
                                          if row["N_tot_at_fX_1"] > Nt else None)
        out[f"Nnr_{Nnr}"] = row
    return out


def floor_and_ceiling():
    out = {"phi_B_min_full_dynamics": {}, "phi_B_slow_roll_count": {}}
    pend = np.sqrt(1.5) * np.log(1 + 2 / np.sqrt(3))          # eps_V = 1
    G = lambda x: 0.75 * (np.exp(A2 * x) - A2 * x)
    for Nt in (60, 62, 65, 70):
        out["phi_B_min_full_dynamics"][str(Nt)] = brentq(lambda p: n_tot(phi0=p)[0] - Nt, 5.2, 5.9, xtol=1e-6)
        out["phi_B_slow_roll_count"][str(Nt)] = brentq(lambda p: G(p) - G(pend) - Nt, 5.0, 6.0, xtol=1e-10)
    # eternal inflation where Delta^2_zeta = V/(24 pi^2 eps_V) reaches 1 (slow roll)
    eps = lambda p: (4 / 3) * np.exp(-2 * A2 * p) / (1 - np.exp(-A2 * p)) ** 2
    D2 = lambda p: V(p) / (24 * np.pi ** 2 * eps(p))
    pet = brentq(lambda p: np.log(D2(p)), 10, 30, xtol=1e-10)
    p65 = out["phi_B_slow_roll_count"]["65"]
    h = 1e-5
    out["eternal_threshold_phi"] = float(pet)
    out["efolds_at_eternal_threshold"] = float(G(pet) - G(pend))
    out["dN_dphi_at_65"] = float((G(p65 + h) - G(p65 - h)) / (2 * h))
    # the sharp transition of Creminelli et al. (JHEP 0809:036): phidot^2/H^4 = 3/(2 pi^2), i.e. Delta^2_zeta = 1/6
    pet6 = brentq(lambda p: np.log(6 * D2(p)), 10, 30, xtol=1e-10)
    out["eternal_threshold_phi_sharp"] = float(pet6)
    out["efolds_at_sharp_threshold"] = float(G(pet6) - G(pend))
    # still-inflating regions against the dark-energy era: H on the plateau over H_Lambda
    # (Planck 2018: H0 = 67.36 km/s/Mpc, Omega_Lambda = 0.6847; 1/M_P = hbar/(2.435e18 GeV) = 2.7031e-43 s)
    H0_planck = 67.36e3 / 3.0857e22 * (6.582119569e-25 / 2.435e18)
    H_Lambda = H0_planck * np.sqrt(0.6847)
    out["H_Lambda_reduced_planck"] = float(H_Lambda)
    out["H_plateau_over_H_Lambda"] = float(np.sqrt(V0 / 3) / H_Lambda)
    return out


def trace_push():
    out = {"dust_fraction_at_bounce_needed": {}, "constant_w_trace_needed": {}, "scan_whole_plasma": {}}
    for Nt in (60, 65, 70):
        e = brentq(lambda x: n_tot(eps=x, w=0.0)[0] - Nt, 0.15, 0.45, xtol=1e-6)
        wc = brentq(lambda x: n_tot(eps=1.0, w=x)[0] - Nt, 0.05, 0.3, xtol=1e-7)
        out["dust_fraction_at_bounce_needed"][str(Nt)] = e
        # image under the crossover map w' = -2/3 - w: the late component of the previous aeon that would hand on
        # this plasma, and the power of the remaining conformal time with which 1/a vanishes for it
        wp = -2 / 3 - wc
        out["constant_w_trace_needed"][str(Nt)] = {"w_max": wc, "trace_fraction_min": 1 - 3 * wc,
                                                   "previous_aeon_image_w": wp,
                                                   "inverse_a_exponent": 2 / abs(1 + 3 * wp)}
    for name, w in (("dust", 0.0), ("kk_10d_w_1_9", 1 / 9), ("w_1_6", 1 / 6), ("w_1_4", 1 / 4)):
        N, po, ks = n_tot(eps=1.0, w=w)
        out["scan_whole_plasma"][name] = {"w": w, "N_tot": N, "phi_onset": po, "max_kinetic_share": ks}
    N, po, ks = n_tot(eps=0.5, w=0.0)
    out["dust_half"] = {"N_tot": N, "phi_onset": po, "max_kinetic_share": ks}
    return out


# ----------------------------------------------------------------------------------------------- (8)
def particle_production():
    """Gravitational production of a test scalar X of mass m at the exact bounce, a = (1 + t^2/t_B^2)^(1/4)
    (a_B = 1). v = a^(3/2) chi_k obeys v'' + W^2 v = 0 with W^2 = k^2/a^2 + m^2 + xi R - (9/4)H^2 - (3/2)H',
    started in the first-order adiabatic vacuum at t = -300 t_B and read off against the first-order
    adiabatic state at +300 t_B. Comoving number N = int k^2 |beta|^2 dk/(2 pi^2); dust-equivalent
    fraction at the bounce eps = m N/rho_c; conformal energy of the quanta while relativistic,
    E = int k^3 |beta|^2 dk/(2 pi^2), against the radiation's rho_c a_B^4; and the e-folds after which
    the mean quantum is non-relativistic."""
    H = lambda t: t / (2 * (TB ** 2 + t ** 2))
    Hd = lambda t: (TB ** 2 - t ** 2) / (2 * (TB ** 2 + t ** 2) ** 2)
    a = lambda t: (1 + (t / TB) ** 2) ** 0.25

    def W2(t, k, m, xi):
        return k ** 2 / a(t) ** 2 + m ** 2 + xi * 6 * (Hd(t) + 2 * H(t) ** 2) - 2.25 * H(t) ** 2 - 1.5 * Hd(t)

    def beta2(k, m, xi, T=300.0):
        e = 1e-6 * TB
        w = lambda t: np.sqrt(W2(t, k, m, xi))
        t0, t1 = -T * TB, T * TB
        w0, dw0 = w(t0), (w(t0 + e) - w(t0 - e)) / (2 * e)
        v0 = 1 / np.sqrt(2 * w0)
        rhs = lambda t, y: [y[2], y[3], -W2(t, k, m, xi) * y[0], -W2(t, k, m, xi) * y[1]]
        s = solve_ivp(rhs, (t0, t1), [v0, 0.0, -dw0 / (2 * w0) * v0, -w0 * v0], method="DOP853",
                      rtol=1e-11, atol=1e-14)
        vr, vi, dvr, dvi = s.y[:, -1]
        w1 = w(t1)
        g = (w(t1 + e) - w(t1 - e)) / (2 * e) / (2 * w1)
        return max(0.5 * (((dvr + g * vr) ** 2 + (dvi + g * vi) ** 2) + w1 ** 2 * (vr ** 2 + vi ** 2)) / w1 - 0.5, 0.0)

    from scipy.integrate import simpson
    out = {}
    ks = np.geomspace(1e-3, 60, 160)
    for xi, lab in ((0.0, "minimal"), (1 / 6, "conformal")):
        # sqrt(4 pi) M_P: Compton wavelength = Schwarzschild radius (heavier: a black hole, not a particle)
        for m in (1.0, 3.0, float(np.sqrt(4 * np.pi)), 4.9):
            b = np.array([beta2(k, m, xi) for k in ks])
            N = simpson(ks ** 2 * b, x=ks) / (2 * np.pi ** 2)
            E = simpson(ks ** 3 * b, x=ks) / (2 * np.pi ** 2)
            kmean = E / N
            fX = float(E / (E + RC))
            Nnr = float(max(0.0, np.log(kmean / m)))
            out[f"{lab}_m_{m:.3f}"] = {"N_comoving": float(N), "eps_dust_equiv": float(m * N / RC),
                                   "conformal_energy_over_rho_c": float(E / RC), "mean_k": float(kmean),
                                   "efolds_until_nonrelativistic": Nnr,
                                   "energy_fraction_at_bounce": fX,
                                   # face value: this gas, with all quanta at the mean momentum, as the heavy
                                   # species of n_tot_species (the produced energy is ADDED to rho_c, so the
                                   # bounce itself is not self-consistent; see the paper)
                                   "N_tot_face_value": n_tot_species(fX, Nnr) if fX > 0.05 else 0.0}

    # (9) a non-minimally coupled inflaton, L = (1/2)(M_P^2 + xi_HI h^2) R - ..., is tachyonic at the bounce
    # (m_eff^2 = -xi_HI R, R = 4 rho^2/rho_c > 0). Long modes: growth of the k -> 0 mode from rest at -T to +T;
    # short modes: conformal energy of the amplified quanta of a light field (m = 1e-3) with xi = -xi_HI in
    # the convention of W2 above, against rho_c.
    def k0_growth(xi_hi, T=300.0):
        rhs = lambda tau, z: [z[1], -3 * tau / (2 * (1 + tau * tau)) * z[1] + 3 * xi_hi * z[0] / (1 + tau * tau) ** 2]
        s = solve_ivp(rhs, (-T, T), [1.0, 0.0], method="DOP853", rtol=1e-12, atol=1e-14)
        return float(s.y[0, -1])
    nm = {}
    for xi_hi in (0.5, 1.0, 3.0, 10.0):
        mu = np.sqrt(3 * xi_hi - 1 / 16)
        # exact k -> 0 transfer (tau = sinh u gives a Gauss equation with a, b = 1/4 -+ i mu, c = 3/4):
        # frozen-to-frozen T_ff = sqrt2 cosh(pi mu); for the vacuum's dominant (decaying-to-frozen) part
        # T_df = Gamma(5/4) Gamma(1/4) / |Gamma(3/4 + i mu)|^2
        T_df = mp.gamma(1.25) * mp.gamma(0.25) / abs(mp.gamma(mp.mpc(0.75, mu))) ** 2
        row = {"k0_growth_window_300": k0_growth(xi_hi),
               "T_ff_exact": float(np.sqrt(2) * np.cosh(np.pi * mu)),
               "T_df_exact": float(T_df),
               "wkb_estimate": float(np.exp(np.pi * mu) / np.sqrt(2))}
        if xi_hi <= 1.0:
            b = np.array([beta2(k, 1e-3, -xi_hi) for k in ks])
            row["amplified_conformal_energy_over_rho_c"] = float(simpson(ks ** 3 * b, x=ks) / (2 * np.pi ** 2) / RC)
        nm[f"xi_{xi_hi}"] = row
    out["nonminimal"] = nm

    # (11) massive spin-1/2 quanta (per helicity state): i uA' = a m uA + k uB, i uB' = k uA - a m uB in
    # conformal time, adiabatic in-state deep in the contracting branch. Dust-equivalent per state at the
    # bounce, and the number of such states that, taken as dust at the bounce (an optimistic reading: the
    # quanta are in fact born relativistic), would reach the dust threshold 0.2466 for N_tot = 60.
    def beta2_dirac(k, m, T=300.0):
        t0, t1 = -T * TB, T * TB
        w0 = np.sqrt(k * k + (a(t0) * m) ** 2)
        uA0, uB0 = np.sqrt((w0 + a(t0) * m) / (2 * w0)), np.sqrt((w0 - a(t0) * m) / (2 * w0))

        def rhs(t, y):
            uA, uB, am = y[0] + 1j * y[1], y[2] + 1j * y[3], a(t) * m
            dA, dB = -1j * (am * uA + k * uB) / a(t), -1j * (k * uA - am * uB) / a(t)
            return [dA.real, dA.imag, dB.real, dB.imag]
        s = solve_ivp(rhs, (t0, t1), [uA0, 0.0, uB0, 0.0], method="DOP853", rtol=1e-11, atol=1e-13)
        uA, uB = s.y[0, -1] + 1j * s.y[1, -1], s.y[2, -1] + 1j * s.y[3, -1]
        w, am = np.sqrt(k * k + (a(t1) * m) ** 2), a(t1) * m
        return abs(np.sqrt((w - am) / (2 * w)) * uA - np.sqrt((w + am) / (2 * w)) * uB) ** 2
    kd = np.geomspace(1e-3, 80, 140)
    dirac = {}
    for m in (float(np.sqrt(4 * np.pi)), 4.107):
        b = np.array([beta2_dirac(k, m) for k in kd])
        Nd = simpson(kd ** 2 * b, x=kd) / (2 * np.pi ** 2)
        eps1 = m * Nd / RC
        dirac[f"m_{m:.3f}"] = {"eps_per_state": float(eps1),
                               "mean_k": float(simpson(kd ** 3 * b, x=kd) / simpson(kd ** 2 * b, x=kd)),
                               "states_needed_if_dust_at_bounce": float(0.2466 / eps1)}
    out["dirac"] = dirac
    return out


# ----------------------------------------------------------------------------------------------- (10)
def rare_fluctuation():
    """How rare is a patch that starts at the floor by a vacuum fluctuation? A light minimally coupled field
    (the scalaron, M << H at the bounce) in the conformal vacuum of the contracting radiation era,
    u = a dphi = exp(-i k eta)/sqrt(2k) (exact while rho << rho_c, since a''/a = 0 there), is carried
    through the exact bounce, u'' + (k^2 - a''/a) u = 0 with a''/a = (a_B^2/(2 t_B^2))(1 + tau^2)^(-3/2)
    in conformal time (a_B = 1). After it, super-horizon modes have u = A + B eta and a frozen
    dphi_k = B/a' with a' = da/deta constant. The variance smoothed with a Gaussian window on the
    Hubble radius at the onset of inflation, R = 1/k_i with k_i = a_i H_i, gives nu = phi_floor/sigma."""
    from scipy.integrate import simpson
    tb = TB
    a = lambda t: (1 + (t / tb) ** 2) ** 0.25
    app_over_a = lambda t: (1 / (2 * tb ** 2)) * (1 + (t / tb) ** 2) ** (-1.5)     # a''/a, conformal time
    T = 2e4
    t0, t1 = -T * tb, T * tb
    # conformal time from the bounce: d eta = dt / a
    eta_of = lambda t: np.sign(t) * quad(lambda s: 1 / a(s), 0, abs(t), limit=400)[0]
    e0, e1 = eta_of(t0), eta_of(t1)

    def frozen(k):
        # y = [Re u, Im u, Re u', Im u'] with ' = d/d eta; d/dt = (1/a) d/d eta
        u0 = np.exp(-1j * k * e0) / np.sqrt(2 * k)
        du0 = -1j * k * u0
        rhs = lambda t, y: [y[2] / a(t), y[3] / a(t),
                            -(k * k - app_over_a(t)) * y[0] / a(t), -(k * k - app_over_a(t)) * y[1] / a(t)]
        s = solve_ivp(rhs, (t0, t1), [u0.real, u0.imag, du0.real, du0.imag], method="DOP853",
                      rtol=1e-11, atol=1e-14)
        B = s.y[2, -1] + 1j * s.y[3, -1]                 # u' -> B for k eta << 1
        aprime = (a(t1) ** 2) * (t1 / (2 * (tb ** 2 + t1 ** 2)))  # a' = a^2 H
        return abs(B / aprime) ** 2

    # onset of potential domination for a field at the floor (N_tot = 62), radiation rho_c/a^4 = V
    phi_f = 5.4582
    Vf = V(phi_f)
    a_i = (RC / Vf) ** 0.25
    H_i = np.sqrt(2 * Vf / 3)
    k_i = a_i * H_i
    ks = np.geomspace(1e-4 * k_i, 30 * k_i, 90)
    P = np.array([frozen(k) for k in ks])
    D2 = ks ** 3 * P / (2 * np.pi ** 2)
    sig2 = simpson(D2 * np.exp(-(ks / k_i) ** 2) / ks, x=ks)
    sigma = float(np.sqrt(sig2))
    nu = phi_f / sigma
    # a super-Hubble mode keeps a^3 phidot through the bounce, so a frozen value D needs the coasting push
    # over both halves, D = 2 c sqrt(f), c = sqrt(2 rho_c) t_B I_{3/4}/2 with I_{3/4} = sqrt(pi) G(1/4)/G(3/4):
    # the kinetic fraction at the bounce of a patch that ends at the floor
    I34 = float(np.sqrt(np.pi) * mp.gamma(0.25) / mp.gamma(0.75))
    coast = np.sqrt(2 * RC) * tb * I34 / 2
    f_needed = (phi_f / (2 * coast)) ** 2
    return {"k_i": float(k_i), "a_i": float(a_i), "sigma_patch_gaussian": sigma, "nu_for_N62": float(nu),
            "coasting_coefficient": float(coast), "kinetic_fraction_at_bounce_needed": float(f_needed),
            "log10_probability_per_patch_gaussian_tail": float(-(nu ** 2) / 2 / np.log(10)),
            "frozen_power_times_k_at_0p01_k_i": float(P[np.argmin(abs(ks - 0.01 * k_i))] * ks[np.argmin(abs(ks - 0.01 * k_i))])}


# ----------------------------------------------------------------------------------------------- (12)
def double_well():
    """The simplest symmetric inflaton of the hot-bang (topological) route, V = (lambda/4)(phi^2 - v^2)^2, rolling
    from the hilltop toward v: slow-roll n_s and r at N* = 55.6 e-folds before the end, and the best n_s it reaches
    under the BICEP/Keck bound r < 0.036."""
    Nst = 55.6

    def pred(v):
        Vd = lambda q: 0.25 * (q * q - v * v) ** 2
        Vdp = lambda q: q * (q * q - v * v)
        eps = lambda q: 0.5 * (Vdp(q) / Vd(q)) ** 2
        eta = lambda q: (3 * q * q - v * v) / Vd(q)
        qend = brentq(lambda q: eps(q) - 1, 1e-9 * v, v * (1 - 1e-12))
        Nof = lambda q: quad(lambda x: Vd(x) / (-Vdp(x)), q, qend, limit=200)[0]
        qs = brentq(lambda q: Nof(q) - Nst, 1e-12 * v, qend)
        return 1 - 6 * eps(qs) + 2 * eta(qs), 16 * eps(qs)
    vr = brentq(lambda v: pred(v)[1] - 0.036, 10, 40, xtol=1e-6)
    ns_r, _ = pred(vr)
    # n_s rises with v and so does r, so the best n_s under r < 0.036 is at r = 0.036; N* = 55.6 is the
    # instantaneous-reheating value of the paper's plateau, used here as well (fewer e-folds give a redder tilt)
    return {"v_at_r_0p036": float(vr), "ns_at_r_0p036": float(ns_r),
            "sigma_below_planck2018": float((0.9649 - ns_r) / 0.0042),
            "sigma_below_planck_spt_act_bk": float((0.9682 - ns_r) / 0.0032),
            "ns_r_at_v": {str(v): [float(x) for x in pred(float(v))] for v in (10, 15, 20, 30)},
            "hilltop_curvature_eta_top_at_v_1p65": float(-4 / 1.65 ** 2)}


# ----------------------------------------------------------------------------------------------- (13)
def flat_hilltops():
    """Hilltops flatter than the double well, V = V0 (1 - (phi/v)^p)^2 with p > 2, whose walls inflate at
    smaller v. Slow roll at N* = 55.6: in the small-v limit n_s = 1 - 2(p - 1)/((p - 2) N*). A plasma of N
    species with mass g|phi| adds the one-loop term kappa V0 [(phi/v)^4 (ln(phi^2/v^2) - 1/2) + 1/2]
    (minimum kept at v); once it takes over the top, the top is quartic(-log), n_s <= 1 - 3/N*."""
    Nst = 55.6
    out = {"ns_small_v_limit": {str(q): 1 - 2 * (q - 1) / ((q - 2) * Nst) for q in (6, 8, 12)}}
    out["ns_small_v_limit"]["inf"] = 1 - 2 / Nst
    out["ns_quartic_hilltop"] = 1 - 3 / Nst

    def ns_loop(pw, v, kap):
        T = lambda x: (1 - x ** pw) ** 2
        T1 = lambda x: -2 * pw * x ** (pw - 1) * (1 - x ** pw)
        T2 = lambda x: -2 * pw * (pw - 1) * x ** (pw - 2) * (1 - x ** pw) + 2 * pw * pw * x ** (2 * pw - 2)
        L = lambda x: x ** 4 * (np.log(x * x) - 0.5) + 0.5
        L1 = lambda x: 4 * x ** 3 * np.log(x * x)
        L2 = lambda x: 12 * x * x * np.log(x * x) + 8 * x * x
        Vx = lambda x: T(x) + kap * L(x)
        eps = lambda x: 0.5 * ((T1(x) + kap * L1(x)) / (v * Vx(x))) ** 2
        eta = lambda x: (T2(x) + kap * L2(x)) / (v * v * Vx(x))
        grid = np.logspace(-8, np.log10(1 - 1e-9), 4000)
        e = np.array([eps(x) for x in grid])
        i = int(np.argmax(e >= 1))
        xend = brentq(lambda x: eps(x) - 1, grid[i - 1], grid[i])
        # N = v^2 int V/(-V_x) dx, integrated in u = ln x (the integrand grows like 1/x^3 toward the top)
        g = lambda u: v * v * Vx(np.exp(u)) / -(T1(np.exp(u)) + kap * L1(np.exp(u))) * np.exp(u)
        Nof = lambda u: quad(g, u, np.log(xend), limit=400)[0]
        us = brentq(lambda u: Nof(u) - Nst, np.log(1e-12), np.log(xend) - 1e-9, xtol=1e-12)
        xs = np.exp(us)
        return 1 - 6 * eps(xs) + 2 * eta(xs)
    out["ns_loop_reshaped_p8"] = {f"v={v},kappa={k}": float(ns_loop(8, v, k))
                                  for v in (0.5, 1.0, 1.5) for k in (0.1, 1.0)}
    data = {"planck2018": (0.9649, 0.0042), "planck_spt_act_bk": (0.9682, 0.0032),
            "planck_spt_act_bk_desi": (0.9728, 0.0029), "act_planck_lensing_desi": (0.974, 0.003)}
    out["sigma_small_v_p8_and_inf"] = {k: [float((m - out["ns_small_v_limit"][q]) / sd) for q in ("8", "inf")]
                                       for k, (m, sd) in data.items()}
    out["sigma_quartic_hilltop_vs_planck"] = float((0.9649 - out["ns_quartic_hilltop"]) / 0.0042)
    lo, hi = min(out["ns_loop_reshaped_p8"].values()), max(out["ns_loop_reshaped_p8"].values())
    out["ns_loop_reshaped_range"] = [lo, hi]
    out["sigma_loop_reshaped_vs_planck"] = [float((0.9649 - hi) / 0.0042), float((0.9649 - lo) / 0.0042)]
    return out


# ----------------------------------------------------------------------------------------------- (14)
def _hilltop_shape(pw, kap, x0):
    """V/V0 = (1 - x^p)^2 + kappa x^4 (ln(x^2/x0^2) - 1/2) + C, x = phi/v: the one-loop term of N real scalars of mass
    g|phi| (kappa = N g^4 v^4/(64 pi^2 V0)) renormalized at x0, and C setting the minimum to exactly zero."""
    lx0 = np.log(x0 * x0)
    T = lambda x: (1 - x ** pw) ** 2
    T1 = lambda x: -2 * pw * x ** (pw - 1) * (1 - x ** pw)
    T2 = lambda x: -2 * pw * (pw - 1) * x ** (pw - 2) * (1 - x ** pw) + 2 * pw * pw * x ** (2 * pw - 2)
    L = lambda x: x ** 4 * (np.log(x * x) - lx0 - 0.5) if x > 0 else 0.0
    L1 = lambda x: 4 * x ** 3 * (np.log(x * x) - lx0) if x > 0 else 0.0
    L2 = lambda x: 12 * x * x * (np.log(x * x) - lx0) + 8 * x * x if x > 0 else 0.0
    from scipy.optimize import minimize_scalar
    m = minimize_scalar(lambda x: T(x) + kap * L(x), bounds=(0.8, 1.2), method="bounded", options={"xatol": 1e-14})
    C, xmin = -m.fun, m.x
    return (lambda x: T(x) + kap * L(x) + C), (lambda x: T1(x) + kap * L1(x)), (lambda x: T2(x) + kap * L2(x)), xmin


def _hilltop_predict(pw, v, kap, x0):
    """Slow roll n_s, r at N* for instantaneous reheating (the paper's method, inflation_after_bounce.py), V0 fitted
    to A_s; None if the potential does not fall monotonically from the top to its minimum."""
    import inflation_after_bounce as IAB
    Vx, V1, V2, xmin = _hilltop_shape(pw, kap, x0)
    grid = np.linspace(1e-7, xmin * (1 - 1e-9), 20000)
    if any(V1(x) >= 0 for x in grid):
        return None
    eps = lambda x: 0.5 * (V1(x) / (v * Vx(x))) ** 2
    e = np.array([eps(x) for x in grid]) - 1
    i = np.where(e[:-1] * e[1:] < 0)[0][-1]
    xend = brentq(lambda x: eps(x) - 1, grid[i], grid[i + 1], xtol=1e-15)
    gu = lambda u: v * v * Vx(np.exp(u)) / -V1(np.exp(u)) * np.exp(u)
    Nof = lambda x: quad(gu, np.log(x), np.log(xend), limit=400)[0] if x < xend else 0.0
    x_of = lambda N: np.exp(brentq(lambda u: Nof(np.exp(u)) - N, np.log(1e-13), np.log(xend) - 1e-9, xtol=1e-13))

    def resid(N):
        xs = x_of(N)
        V0 = 24 * np.pi ** 2 * eps(xs) * IAB.As / Vx(xs)
        Tr = (30 * 1.5 * V0 * Vx(xend) * IAB.MP_GeV ** 4 / (np.pi ** 2 * IAB.gstar)) ** 0.25
        a_end = (IAB.gs0 / IAB.gstar) ** (1 / 3) * IAB.Tcmb_GeV / Tr
        return np.log(a_end * np.exp(-N) * np.sqrt(V0 * Vx(xs) / 3) * IAB.MP_GeV * IAB.GeV_to_invMpc / IAB.kpiv)
    Nst = brentq(resid, 30, 75, xtol=1e-9)
    xs = x_of(Nst)
    V0 = 24 * np.pi ** 2 * eps(xs) * IAB.As / Vx(xs)
    return dict(Nstar=Nst, ns=1 - 6 * eps(xs) + 2 * V2(xs) / (v * v * Vx(xs)), r=16 * eps(xs), V0=V0, xmin=xmin,
                xend=xend, x_star=xs, Nof=Nof, Vx=Vx, V1=V1, V2=V2)


_BOSE = {}


def _bose_f(x):
    """(rho - 3p)/(T^4 x^2) for one real boson of mass x T; 1/12 at x = 0 (thermal mass N g^2 T^2/12)."""
    if not _BOSE:
        xs = np.concatenate([[0.0], np.logspace(-4, 2, 500)])
        fs = [1 / 12]
        for xt in xs[1:]:
            ig = lambda y, xt=xt: y * y / (np.sqrt(y * y + xt * xt) * np.expm1(min(np.sqrt(y * y + xt * xt), 700.0)))
            fs.append(quad(ig, 0, np.inf, limit=200)[0] / (2 * np.pi ** 2))
        _BOSE["x"], _BOSE["f"] = xs, np.array(fs)
    x = abs(x)
    return float(np.interp(x, _BOSE["x"], _BOSE["f"])) if x < 100 else 0.0


def _hot_start(pw, v, kap, x0, Nchi=100, gstar=100.0, alpha_eq=None):
    """The field rests at its minimum after the bounce (as handed on); a bath of g* relativistic species, Nchi of them
    with mass g|phi|, pushes it through their trace, force -(rho - 3p)_chi/phi = -Nchi g^2 T^2 phi f(g phi/T), in the
    radiation era running into the plateau (phi'' + (3 - eps_H) phi' + (V' + F)/H^2 = 0 in e-folds). Started at
    z = m_T/H = 0.05 (field frozen); stopped if the thermal mass has fallen far below the valley's with the field
    still in it. With alpha_eq the coupled species are not there at the bounce but fill in at the rate
    Gamma = alpha_eq^2 T, so in the radiation era a fraction f = 1 - exp(-alpha_eq^2/(c T)), c = pi (g*/90)^(1/2),
    of their equilibrium abundance pushes. Returns the slow-roll e-folds left where the field freezes."""
    pr = _hilltop_predict(pw, v, kap, x0)
    if pr is None:
        return None
    V0, Vx, V1, V2, xmin = pr["V0"], pr["Vx"], pr["V1"], pr["V2"], pr["xmin"]
    g = (64 * np.pi ** 2 * kap * V0 / (Nchi * v ** 4)) ** 0.25
    mv2 = V0 * V2(xmin) / v ** 2
    T0 = np.sqrt(90 * Nchi * g * g / (12 * np.pi ** 2 * gstar)) / 0.05
    rr0 = np.pi ** 2 / 30 * gstar * T0 ** 4

    def rhs(N, y):
        ph, dph = y
        rr = rr0 * np.exp(-4 * N)
        T = (30 * rr / (np.pi ** 2 * gstar)) ** 0.25
        H2 = (rr + V0 * Vx(abs(ph) / v)) / (3 - 0.5 * dph * dph)
        fill = 1.0 if alpha_eq is None else -np.expm1(-alpha_eq ** 2 / (np.pi * np.sqrt(gstar / 90) * T))
        F = fill * Nchi * g * g * T * T * ph * _bose_f(g * ph / T) + np.sign(ph) * V0 * V1(abs(ph) / v) / v
        return [dph, -(3 - (4 / 3 * rr + H2 * dph * dph) / (2 * H2)) * dph - F / H2]

    # integrate in short segments; stop once the field has stayed in its valley for a whole segment with the
    # thermal mass far below the valley's (trapped), or once the plateau dominates and the push has died (frozen)
    Nmax, N, y, seg, fate = 0.25 * np.log(rr0 / (V0 * 1e-6)), 0.0, np.array([xmin * v, 0.0]), 0.05, "ran to end"
    while N < Nmax:
        sol = solve_ivp(rhs, [N, N + seg], y, method="LSODA", rtol=1e-8, atol=1e-12 * v, dense_output=True)
        xs = np.abs(sol.sol(np.linspace(N, N + seg, 40))[0]) / v
        y, N = sol.y[:, -1], N + seg
        rr = rr0 * np.exp(-4 * N)
        mT2 = Nchi * g * g * np.sqrt(30 * rr / (np.pi ** 2 * gstar)) / 12
        H2 = (rr + V0 * Vx(abs(y[0]) / v)) / 3
        if mT2 < mv2 / 100 and xs.min() > 0.5 * xmin and mv2 > 100 * H2:
            fate = "trapped"
            break
        if V0 * Vx(abs(y[0]) / v) > 1e4 * rr and mT2 < 1e-4 * H2:
            fate = "frozen"
            break
    xf = abs(y[0]) / v
    Ntot = pr["Nof"](xf) if (fate != "trapped" and xf < pr["xend"]) else 0.0
    # curvature-perturbation amplitude where the field freezes, Delta^2 = V/(24 pi^2 eps): a start inside the
    # hilltop's eternal region (Delta^2 >= 1/6, the sharp threshold used for the plateau's ceiling) inflates
    # eternally and breaks up the next crossover (Sec. 9.4), so it does not count
    if xf > 0 and Ntot > 0:
        ef = 0.5 * (V1(xf) / (v * Vx(xf))) ** 2
        D2 = float(V0 * Vx(xf) / (24 * np.pi ** 2 * ef)) if ef > 0 else float("inf")
    else:
        D2 = None
    start = bool(Ntot >= 60)
    return dict(ns=pr["ns"], r=pr["r"], Nstar=pr["Nstar"], V0=V0, g=g, x_final=xf, Ntot=Ntot, fate=fate,
                start=start, Delta2_at_start=D2,
                start_non_eternal=bool(start and D2 is not None and D2 < 1 / 6))


def hot_new_inflation():
    """(14) A small-field hilltop restarted by the heat of every bang: the smallest kappa (6 per decade) that starts
    >= 60 e-folds, for p = 8, with the bath = Standard Model (106.75) + Nchi coupled species; the one-loop term
    renormalized at the minimum (x0 = 1) or inside the inflating region (a tuned self-coupling, x0 = 0.06-0.1)."""
    out = {}
    kaps = [float(k) for k in np.logspace(-7, -1, 37)]

    def scan(pw, v, x0, Nchi, gstar, alpha_eq=None):
        rows = []
        for k in kaps:
            d = _hot_start(pw, v, k, x0, Nchi, gstar, alpha_eq)
            if d is not None:
                rows.append([k, d["ns"], d["r"], d["Nstar"], d["Ntot"], d["start"], d["Delta2_at_start"],
                             d["start_non_eternal"]])
        st = [r for r in rows if r[5]]
        ne = [r for r in rows if r[7]]
        return {"rows_kappa_ns_r_Nstar_Ntot_start_Delta2_nonEternal": rows,
                "kappa_threshold": st[0][0] if st else None,
                "ns_at_threshold": st[0][1] if st else None,
                "r_at_threshold": st[0][2] if st else None,
                "Nstar_at_threshold": st[0][3] if st else None,
                "Delta2_at_threshold": st[0][6] if st else None,
                "ns_range_of_starts": [min(r[1] for r in st), max(r[1] for r in st)] if st else None,
                "n_starts": len(st), "n_non_eternal_starts": len(ne),
                "kappa_threshold_non_eternal": ne[0][0] if ne else None,
                "ns_at_threshold_non_eternal": ne[0][1] if ne else None,
                "r_at_threshold_non_eternal": ne[0][2] if ne else None,
                "Nstar_at_threshold_non_eternal": ne[0][3] if ne else None,
                "non_eternal_starts_kappa_ns_r_Delta2": [[r[0], r[1], r[2], r[6]] for r in ne]}
    sm = 106.75
    for v in (0.003, 0.01, 0.03, 0.1, 0.5):
        out[f"p8_v{v}_x0_1_N100"] = scan(8, v, 1.0, 100, sm + 100)
    for x0 in (0.06, 0.08, 0.1):
        out[f"p8_v0.01_x0_{x0}_N100"] = scan(8, 0.01, x0, 100, sm + 100)
    out["p8_v0.01_x0_1_N1"] = scan(8, 0.01, 1.0, 1, sm + 1)
    out["p8_v0.01_x0_1_N1000"] = scan(8, 0.01, 1.0, 1000, sm + 1000)
    # slow filling (gauge-strength rate alpha^2 T, alpha = 1/40): thresholds, and how finely x0 must be tuned for
    # the observed tilt (Planck 0.9649 +- 0.0042) where the start still works
    for v in (0.003, 0.01):
        sc = scan(8, v, 1.0, 100, sm + 100, 1 / 40)
        k0 = sc["kappa_threshold"]
        tune = []
        if k0 is not None:
            for k in ((k0, 2 * k0, 4 * k0) if v < 0.005 else [float(q) for q in np.geomspace(k0, 4 * k0, 13)]):
                for x0 in np.geomspace(0.02, 0.2, 41):
                    d = _hot_start(8, v, k, float(x0), 100, sm + 100, 1 / 40)
                    if d is not None:
                        tune.append([k, float(x0), d["ns"], d["start"]])
        # every window of x0 (on the grid, then refined at its edges) where n_s is within Planck's 1 sigma;
        # starts and non-eternal starts tested at 21 points across each window
        win = {}
        for k in sorted(set(t[0] for t in tune)):
            rows = sorted([t for t in tune if t[0] == k], key=lambda t: t[1])
            ns_at = lambda x0, k=k: (lambda d: d["ns"] if d else np.nan)(_hilltop_predict(8, v, k, x0))
            inside = [abs(t[2] - 0.9649) <= 0.0042 for t in rows]
            bands = []
            i = 0
            while i < len(rows):
                if inside[i]:
                    j = i
                    while j + 1 < len(rows) and inside[j + 1]:
                        j += 1
                    edge = lambda x1, x2, k=k: brentq(lambda x: abs(ns_at(x) - 0.9649) - 0.0042, x1, x2, xtol=1e-12)
                    lo = edge(rows[i - 1][1], rows[i][1]) if i > 0 else rows[i][1]
                    hi = edge(rows[j][1], rows[j + 1][1]) if j + 1 < len(rows) else rows[j][1]
                    bands.append((lo, hi))
                    i = j + 1
                else:
                    # a window narrower than the grid step: n_s jumps across the band between two grid points
                    if i + 1 < len(rows) and (rows[i][2] - 0.9649) * (rows[i + 1][2] - 0.9649) < 0 and not inside[i + 1]:
                        try:
                            xm = brentq(lambda x: ns_at(x) - 0.9649, rows[i][1], rows[i + 1][1], xtol=1e-13)
                            lo = brentq(lambda x: abs(ns_at(x) - 0.9649) - 0.0042, rows[i][1], xm, xtol=1e-13)
                            hi = brentq(lambda x: abs(ns_at(x) - 0.9649) - 0.0042, xm, rows[i + 1][1], xtol=1e-13)
                            bands.append((lo, hi))
                        except Exception:
                            pass
                    i += 1
            res = []
            for lo, hi in bands:
                pts = np.linspace(lo, hi, 21)
                ds = [_hot_start(8, v, k, float(x), 100, sm + 100, 1 / 40) for x in pts]
                ds = [d for d in ds if d is not None]
                res.append({"x0_band": [lo, hi], "relative_width": (hi - lo) / (0.5 * (hi + lo)),
                            "r_range": [min(d["r"] for d in ds), max(d["r"] for d in ds)] if ds else None,
                            "starts_in_band": int(sum(d["start"] for d in ds)),
                            "non_eternal_starts_in_band": int(sum(d["start_non_eternal"] for d in ds)),
                            "Delta2_range_of_starts": [min(d["Delta2_at_start"] for d in ds if d["start"]),
                                                       max(d["Delta2_at_start"] for d in ds if d["start"])]
                            if any(d["start"] for d in ds) else None, "of": len(ds)})
            win[str(k)] = res
        sc["tuning_rows_kappa_x0_ns_start"] = tune
        sc["x0_bands_for_planck_1sigma"] = win
        out[f"p8_v{v}_x0_1_N100_slow_fill"] = sc
    return out


# ----------------------------------------------------------------------------------------------- (15)
def _sc_bounce(fields, K=10.0, nk=120, T=300.0, rtol=1e-8, backreact=True):
    """The bounce's own particle production made self-consistent in semiclassical gravity. fields = [(m, g)]:
    g minimally coupled real scalars of mass m (m = 0: one graviton polarization each). Background in the
    loop-quantum angle: rho_tot = rho_c sin^2(th), H = (rho_c/3)^(1/2) sin(th) cos(th),
    dth/dt = -(3^(1/2)/(2 rho_c^(1/2))) (rho_tot + p_tot) (Lean: InflationStart.lqc_angle_*), contracting for
    th > pi/2, bounce at th = pi/2; radiation R/a^4, R = rho_c. Each field's <rho>, <p> are summed over modes up
    to the comoving momentum K, each minus its zeroth- plus second-order adiabatic part,
    rho_k^(2) = q^2/(4 a^3 w), q = w'/(2w) + 3H/2, w^2 = k^2/a^2 + m^2, with p_k^(2) linear in dH/dt (through
    W^(2)), so dH/dt solves (1 - x) dH/dt = ..., x being the subtraction's coefficient (the equations are
    singular at x = 1). Massive modes start in the second-order adiabatic vacuum at -T t_B, massless ones in
    the conformal vacuum v = a^(1/2) e^(-ik eta)/(2k)^(1/2), exact in the radiation era. backreact=False:
    test field on a^4 = 1 + t^2/t_B^2. Returns per field the produced conformal energy E/R (first-order
    adiabatic number at +T t_B; massless modes counted inside the Hubble radius) and mean comoving momentum;
    and a_B, max x, the constraint drift max|rho_tot/rho_c - sin^2 th| and the solver status."""
    ks = np.geomspace(1e-3, K, nk)
    wq = np.zeros(nk)
    dk = np.diff(ks)
    wq[:-1] += dk / 2
    wq[1:] += dk / 2
    meas = wq * ks ** 2 / (2 * np.pi ** 2)
    nf, R = len(fields), RC
    SQ, CT = np.sqrt(RC / 3), np.sqrt(3) / (2 * np.sqrt(RC))
    t0 = -T * TB
    a0 = (1 + T ** 2) ** 0.25
    H0 = t0 / (2 * (TB ** 2 + t0 ** 2))
    Hd0 = (TB ** 2 - t0 ** 2) / (2 * (TB ** 2 + t0 ** 2) ** 2)

    def sub(m, a, H):
        w = np.sqrt(ks ** 2 / a ** 2 + m ** 2)
        wd = -(ks ** 2 / a ** 2) * H / w
        q = wd / (2 * w) + 1.5 * H
        rs = w / (2 * a ** 3) + q ** 2 / (4 * a ** 3 * w)
        wdd_a = -(ks ** 2 / (a ** 2 * w)) * (-2 * H ** 2 - H * wd / w)
        wdd_b = -(ks ** 2 / (a ** 2 * w))
        W2a = (-2.25 * H ** 2 - 0.5 * wdd_a / w + 0.75 * wd ** 2 / w ** 2) / (2 * w)
        W2b = (-1.5 - 0.5 * wdd_b / w) / (2 * w)
        c = 1 / (4 * a ** 3 * w)
        pa = ks ** 2 / (6 * a ** 5 * w) + c * (2 * w * W2a - (W2a / w) * (2 / 3) * ks ** 2 / a ** 2 + q ** 2)
        pb = c * (2 * w * W2b - (W2b / w) * (2 / 3) * ks ** 2 / a ** 2)
        return w, wd, rs, pa, pb, W2a, W2b

    y0 = [np.log(a0), np.pi - np.arcsin(np.sqrt(min(1.0, R / a0 ** 4 / RC)))]
    for (m, g) in fields:
        if m > 0:
            w, wd, _, _, _, W2a, W2b = sub(m, a0, H0)
            W = w + W2a + W2b * Hd0
            v0 = 1 / np.sqrt(2 * W) + 0j
            vd0 = (-wd / (2 * w) - 1j * W) * v0
        else:
            v0 = np.sqrt(a0) / np.sqrt(2 * ks) + 0j
            vd0 = (H0 / 2 - 1j * ks / a0) * v0
        y0 += list(v0.real) + list(v0.imag) + list(vd0.real) + list(vd0.imag)
    y0 = np.array(y0)
    track = {"x": -1e9, "drift": 0.0, "amin": a0, "Hd_max": -1e9, "tb": np.inf, "rho_b": None, "p_b": None}

    def blocks(y):
        return [(y[2 + 4 * nk * i:2 + 4 * nk * i + nk], y[2 + 4 * nk * i + nk:2 + 4 * nk * i + 2 * nk],
                 y[2 + 4 * nk * i + 2 * nk:2 + 4 * nk * i + 3 * nk], y[2 + 4 * nk * i + 3 * nk:2 + 4 * nk * (i + 1)])
                for i in range(nf)]

    def rhs(t, y):
        a, th = np.exp(y[0]), y[1]
        H = SQ * np.sin(th) * np.cos(th) if backreact else t / (2 * (TB ** 2 + t ** 2))
        rho_x = P0 = P1 = 0.0
        ws = []
        for (m, g), (vr, vi, vdr, vdi) in zip(fields, blocks(y)):
            w, wd, rs, pa, pb, _, _ = sub(m, a, H)
            ur, ui = vdr - 1.5 * H * vr, vdi - 1.5 * H * vi
            v2 = vr ** 2 + vi ** 2
            rho_x += g * np.sum(meas * ((ur ** 2 + ui ** 2 + w ** 2 * v2) / (2 * a ** 3) - rs))
            P0 += g * np.sum(meas * ((ur ** 2 + ui ** 2 - (ks ** 2 / (3 * a ** 2) + m ** 2) * v2) / (2 * a ** 3) - pa))
            P1 += g * np.sum(meas * pb)
            ws.append(w)
        if backreact:
            s = SQ * np.cos(2 * th)
            B = R / a ** 4 * (4 / 3) + rho_x + P0
            Hd = -s * CT * B / (1 - s * CT * P1)
            thd = -CT * (B - P1 * Hd)
            track["x"] = max(track["x"], s * CT * P1)
            track["drift"] = max(track["drift"], abs((R / a ** 4 + rho_x) / RC - np.sin(th) ** 2))
        else:
            Hd = (TB ** 2 - t ** 2) / (2 * (TB ** 2 + t ** 2) ** 2)
            thd = 0.0
        track["amin"] = min(track["amin"], a)
        track["Hd_max"] = max(track["Hd_max"], Hd)
        if abs(t) < track["tb"]:                     # the scalar's renormalized energy and pressure nearest t = 0
            track.update(tb=abs(t), rho_b=float(rho_x / RC), p_b=float((P0 - P1 * Hd) / RC))
        dy = [np.array([H, thd])]
        for w, (vr, vi, vdr, vdi) in zip(ws, blocks(y)):
            Om2 = w ** 2 - 2.25 * H ** 2 - 1.5 * Hd
            dy += [vdr, vdi, -Om2 * vr, -Om2 * vi]
        return np.concatenate(dy)

    sol = solve_ivp(rhs, (t0, T * TB), y0, method="DOP853", rtol=rtol, atol=1e-11)
    y = sol.y[:, -1]
    a, th = np.exp(y[0]), y[1]
    H = SQ * np.sin(th) * np.cos(th) if backreact else sol.t[-1] / (2 * (TB ** 2 + sol.t[-1] ** 2))
    res = []
    for (m, g), (vr, vi, vdr, vdi) in zip(fields, blocks(y)):
        w = np.sqrt(ks ** 2 / a ** 2 + m ** 2)
        gg = (-(ks ** 2 / a ** 2) * H / w) / (2 * w)
        n = np.maximum(0.5 * (((vdr + gg * vr) ** 2 + (vdi + gg * vi) ** 2) + w ** 2 * (vr ** 2 + vi ** 2)) / w - 0.5, 0.0)
        row = {"m": m, "g": g}
        if m == 0:
            # massless quanta are well defined only inside the Hubble radius: two readouts, k/a > 3H and > H,
            # and the convention-free a^4 <rho>_ren (renormalized energy, radiation-like at late times)
            n1 = np.where(ks / a > abs(H), n, 0.0)
            row["E_inside_hubble_over_R"] = float(g * np.sum(wq * ks ** 3 * n1) / (2 * np.pi ** 2) / R)
            _, _, rs, _, _, _, _ = sub(m, a, H)
            ur, ui = vdr - 1.5 * H * vr, vdi - 1.5 * H * vi
            rho = g * np.sum(meas * ((ur ** 2 + ui ** 2 + w ** 2 * (vr ** 2 + vi ** 2)) / (2 * a ** 3) - rs))
            row["E_renormalized_over_R"] = float(a ** 4 * rho / R)
            n = np.where(ks / a > 3 * abs(H), n, 0.0)
        N = g * np.sum(wq * ks ** 2 * n) / (2 * np.pi ** 2)
        E = g * np.sum(wq * ks ** 3 * n) / (2 * np.pi ** 2)
        row.update(E_over_R=float(E / R), mean_k=float(E / N) if N > 0 else None)
        res.append(row)
    return {"fields": res, "a_B": float(track["amin"]), "x_max": float(track["x"]),
            "constraint_drift": float(track["drift"]), "Hd_max": float(track["Hd_max"]),
            "rho_ren_near_bounce_over_rho_c": track["rho_b"], "p_ren_near_bounce_over_rho_c": track["p_b"],
            "status": int(sol.status)}


def self_consistent_production():
    """(15) The near miss of (8) made self-consistent. For the heavy scalar alone and with the two graviton
    polarizations (and with seven massless fields: gravitons, Higgs doublet, scalaron), against the momentum
    cutoff K: produced energies, the heavy quanta's share f = E_chi/(E_chi + R + E_massless), the e-folds
    N_nr until they are non-relativistic, and N_tot (n_tot_species); test-field comparisons; checks; breakdown."""
    ms = float(np.sqrt(4 * np.pi))

    def summarize(fields, K, **kw):
        d = _sc_bounce(fields, K=K, **kw)
        if d["status"] == 0 and d["fields"][0]["mean_k"]:
            Ex = d["fields"][0]["E_over_R"]
            nnr = max(0.0, float(np.log(d["fields"][0]["mean_k"] / (fields[0][0] * d["a_B"]))))
            Eg = sum(f["E_over_R"] for f in d["fields"][1:])
            f = Ex / (1 + Ex + Eg)
            d.update(f=f, N_nr=nnr, N_tot=float(n_tot_species(f, nnr)) if f > 0.05 else 0.0)
            if len(fields) > 1:
                # the other readouts of the massless energy (more of it, so a smaller share)
                for key in ("E_inside_hubble_over_R", "E_renormalized_over_R"):
                    Eg2 = sum(f[key] for f in d["fields"][1:])
                    f2 = Ex / (1 + Ex + Eg2)
                    d[f"f_{key}"] = f2
                    d[f"N_tot_{key}"] = float(n_tot_species(f2, nnr)) if f2 > 0.05 else 0.0
        return d
    out = {"test_field_m_sqrt4pi_K60": _sc_bounce([(ms, 1)], K=60.0, nk=160, backreact=False)}
    for m in (1.0, 3.0, ms):
        alone = {}
        for K in (6.0, 8.0, 10.0, 12.0, 15.0, 20.0, 24.0):
            d = summarize([(m, 1)], K)
            d["test_field_E_over_R"] = _sc_bounce([(m, 1)], K=K, backreact=False)["fields"][0]["E_over_R"]
            alone[f"K={K:g}"] = d
        out[f"m={m:.4g}_alone"] = alone
        out[f"m={m:.4g}_with_gravitons"] = {f"K={K:g}": summarize([(m, 1), (0.0, 2)], K)
                                            for K in (6.0, 8.0, 10.0, 12.0, 15.0)}
    out["m=sqrt4pi_with_7_massless"] = {f"K={K:g}": summarize([(ms, 1), (0.0, 7)], K) for K in (6.0, 8.0, 10.0)}
    out["checks"] = {"alone_K15_nk240": _sc_bounce([(ms, 1)], K=15.0, nk=240)["fields"][0]["E_over_R"],
                     "alone_K15_rtol1e-10": _sc_bounce([(ms, 1)], K=15.0, rtol=1e-10)["fields"][0]["E_over_R"],
                     "gravitons_K10_nk240": summarize([(ms, 1), (0.0, 2)], 10.0, nk=240).get("N_tot")}
    out["breakdown_alone_m_sqrt4pi"] = {f"K={K:g}": _sc_bounce([(ms, 1)], K=K, nk=140) for K in (26.0, 30.0)}
    # the logarithmic (fourth-order) part left by the second-order subtraction: the test field's renormalized
    # energy at the bounce keeps growing with K; and the scalar is tachyonic at the bounce (H = 0,
    # H' = 2 rho_c/3 for radiation) for k^2 < 3H'/2 - m^2 = rho_c - m^2
    out["test_field_rho_ren_at_bounce_m_sqrt4pi"] = {
        f"K={K:g}": _sc_bounce([(ms, 1)], K=K, nk=160 if K > 30 else 120, backreact=False)["rho_ren_near_bounce_over_rho_c"]
        for K in (10.0, 20.0, 60.0)}
    out["tachyonic_up_to_k_m_sqrt4pi"] = float(np.sqrt(RC - ms ** 2))
    out["Hd_bounce_radiation_alone"] = float(2 * RC / 3)
    return out


def main():
    t0 = time.time()
    out = {"inputs": {"rho_c": RC, "V0": V0, "M": float(np.sqrt(M2)), "t_B": TB}}
    out["jordan_fluid"] = jordan_fluid()
    out["linear_estimate"] = linear_estimate()
    out["curvature_locking"] = curvature_locking()
    out["published_jordan"] = published_jordan()
    alt = out["published_jordan"]["alternative_sin2b"]
    alt["N_tot_from_rest_at_phi_inf"] = n_tot(phi0=alt["phi_inf"])[0]
    out["einstein_frame"] = einstein_frame()
    out["floor_and_ceiling"] = floor_and_ceiling()
    out["trace_push"] = trace_push()
    out["heavy_species"] = heavy_species()
    out["particle_production"] = particle_production()
    out["rare_fluctuation"] = rare_fluctuation()
    out["double_well"] = double_well()
    out["flat_hilltops"] = flat_hilltops()
    out["hot_new_inflation"] = hot_new_inflation()
    out["self_consistent_production"] = self_consistent_production()
    out["runtime_s"] = time.time() - t0
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    with open(os.path.join(HERE, "results", "inflation_start.json"), "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=1))
    print("# wrote results/inflation_start.json")


if __name__ == "__main__":
    main()
