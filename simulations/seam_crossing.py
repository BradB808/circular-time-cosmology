"""
seam_crossing.py — An actual two-aeon CCC crossing at background level, with the
LQC bounce as the regularised seam, testing the junction derivation's predictions
T1-T12 quantitatively. Every figure below is measured from an integration or
quadrature in this script.

Construction (flat k=0, sim conventions of lqc_core.py):
  1. Aeon N (hat): classical radiation+Lambda FLRW integrated (by quadrature, the
     ccc_crossover machinery) to its de Sitter future; conformal time to scri is
     finite; the subleading (radiation) correction to the de Sitter asymptote is
     measured.
  2. Reciprocal map (Tod Eq. 9, reflection gauge): a_check = c1^{-2} / a_hat with
     the fixed-point choice c1 = (Lambda_hat/m_hat)^{1/4} = (rho_L/A)^{1/4} in sim
     variables. This produces the would-be (classical) check-aeon trajectory.
  3. Aeon N+1 (check): effective LQC (radiation + Lambda, same A and rho_L per the
     fixed point) integrated in CONFORMAL time through its bounce, entering on the
     contracting branch. (lqc_core's own integrator is PROPER-time: v = da/dt.
     Conformal-time system used here: (a')^2 = G(a) = a^2 F(a), a'' = G'(a)/2.)
  4. Seam residual: mismatch between the mapped classical trajectory and the LQC
     trajectory as a function of rho/rho_c; exponent and coefficients fitted.
  5. Parameter fixing: the aeon map (m,Lambda) -> (Lambda/c1^4, m c1^4), its
     invariant, the new LQC inequality on c1, and the Lambda renormalisation.

CONVENTIONS. lqc_core.KAPPA = 8*pi/3 = kappa/3 with kappa = 8*pi*G, G=1. The
derivation's sqrt(kappa*A/3) = sqrt(KAPPA*A). lqc_core's Friedmann function
F(a) = KAPPA a^2 rho (1 - rho/rho_c) - k gives proper-time v^2 = F (v = adot)
and conformal-time v^2 = G = a^2 F (v = a' = da/dtau).

Predictions under test (from the junction derivation, with the verifier's
corrections C1-C5 applied):
  T1  bounce amplitude a_B = (A/(rho_c - rho_L))^{1/4}
  T2  a(t)^4 = a_B^4 [1 + (t/t_B)^2], t_B = sqrt(3/(4 kappa rho_c))  [proper time]
  T3  sqrt(KAPPA A)(tau - tau_b) = a 2F1(-1/4,1/2;3/4;(a_B/a)^4) - C4 a_B
  T4  extrapolated-bang offset delta_tau = C4 a_B / sqrt(KAPPA A)
  T5  deviation law: exact a_LQC/a_cl = 1/2F1(-1/4,1/2;3/4;(a_B/a_LQC)^4)  [C1];
      series 1 + e/6 - (5/168) e^2 in e = (a_B/a_cl)^4, and
             1 + e'/6 + (41/504) e'^2 in e' = (a_B/a_LQC)^4
  T6  velocity law a'(a) = sqrt(KAPPA A) sqrt(1 - (a_B/a)^4)
  T7  corrected reciprocal hypothesis (PAST side only, per C2):
      |Omega_hat Omega_check| = c1^2 a_hat a_LQC = 1 + rho_check/(6 rho_c) + ...
      FUTURE side: offset from the continued Tod solution decays as
      2 C4 (rho/rho_c)^{1/4}
  T8  conformal defect: extrapolated zeros separated by 2 delta_tau, bounce at
      the midpoint
  T9  aeon map A_check = rho_L_hat/c1^4, rho_L_check = A_hat c1^4, invariant
      A_check rho_L_check = A_hat rho_L_hat; new inequality rho_L_check < rho_c
  T10 Lambda renormalisation H_inf^2 = KAPPA rho_L (1 - rho_L/rho_c), tested at
      rho_L = 0.01 rho_c (per C4)
  T11 seam widths a_eps/a_B = (6 eps)^{-1/4}, Delta t_eps = t_B sqrt(1/(6eps)-1),
      superinflation band |t| < t_B (a < 2^{1/4} a_B); scalings a_B ~ rho_c^{-1/4},
      t_B ~ rho_c^{-1/2}, delta_tau ~ rho_c^{-1/4}
  T12 k=+1: bounce = SMALLEST positive root of F (per C5), rho_b < rho_c;
      the reciprocal map preserves k (k_check = k_hat = 1)
"""
import json, math, os
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
from scipy.special import hyp2f1, gamma as Gamma
from scipy.interpolate import CubicSpline
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from lqc_core import Model, Fluid, KAPPA, yoshida4_step

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results"); FIG = os.path.join(HERE, "figures")
os.makedirs(RES, exist_ok=True); os.makedirs(FIG, exist_ok=True)

KAPPA8 = 3.0 * KAPPA                      # kappa = 8 pi (derivation's kappa)
C4 = math.sqrt(math.pi) * Gamma(0.75) / Gamma(0.25)   # 0.59907011736779...
RHO_C = 0.41

results = {"conventions": {
    "lqc_core_KAPPA": KAPPA, "kappa_derivation": KAPPA8,
    "note": "lqc_core.KAPPA = 8pi/3 = kappa/3; its integrator is PROPER-time (v=adot); "
            "conformal-time system integrated separately here (correction C3).",
    "C4": C4, "rho_c": RHO_C}}
_pass = []


def check(name, measured, predicted, tol, kind="rel"):
    """Record and print one prediction test. kind='rel' or 'abs'."""
    if kind == "rel":
        err = abs(measured / predicted - 1.0)
    else:
        err = abs(measured - predicted)
    ok = bool(err < tol)
    _pass.append((name, ok))
    print(f"# {name}: measured={measured:.10g}  predicted={predicted:.10g}  "
          f"{kind}_err={err:.3g}  tol={tol:g}  -> {'PASS' if ok else 'FAIL'}")
    return dict(measured=float(measured), predicted=float(predicted),
                err=float(err), tol=float(tol), err_kind=kind, ok=ok)


# ---------------------------------------------------------------------------
# integrators
# ---------------------------------------------------------------------------
def lqc_conformal(m: Model, a0: float, tau_end: float):
    """Integrate the LQC constraint in CONFORMAL time: (a')^2 = G(a) = a^2 F(a),
    a'' = G'/2 = a F + a^2 F'/2 (regular at the bounce). Enter contracting."""
    def rhs(tau, y):
        a, v = y
        F = float(m.F(a)); Fp = float(m.Fprime(a))
        return (v, a * F + 0.5 * a * a * Fp)
    def ev(tau, y):     # bounce: v crosses 0 upward
        return y[1]
    ev.terminal = False; ev.direction = 1.0
    v0 = -a0 * math.sqrt(float(m.F(a0)))
    sol = solve_ivp(rhs, (0.0, tau_end), [a0, v0], method="DOP853",
                    rtol=1e-12, atol=1e-14, dense_output=True, events=ev)
    assert sol.success and len(sol.t_events[0]) == 1
    return sol, float(sol.t_events[0][0]), float(sol.y_events[0][0][0])


def lqc_proper(m: Model, a0: float, t_end: float):
    """PROPER-time integration: v = adot, vdot = F'(a)/2."""
    def rhs(t, y):
        return (y[1], 0.5 * float(m.Fprime(y[0])))
    def ev(t, y):
        return y[1]
    ev.terminal = False; ev.direction = 1.0
    v0 = -math.sqrt(float(m.F(a0)))
    sol = solve_ivp(rhs, (0.0, t_end), [a0, v0], method="DOP853",
                    rtol=1e-12, atol=1e-14, dense_output=True, events=ev)
    assert sol.success and len(sol.t_events[0]) == 1
    return sol, float(sol.t_events[0][0]), float(sol.y_events[0][0][0])


def fit_linear_zero(tau, a):
    """Fit a = p0*tau + p1; return (slope_magnitude, zero, p0)."""
    p = np.polyfit(tau, a, 1)
    return abs(p[0]), -p[1] / p[0], p[0]


def branch(sol, t_lo, t_hi, n=20000):
    tg = np.linspace(t_lo, t_hi, n)
    y = sol.sol(tg)
    return tg, y[0], y[1]


def main():
    print("# ================= seam_crossing.py =================")
    print(f"# conventions: lqc_core.KAPPA = 8pi/3 = {KAPPA:.6f} (= kappa/3, kappa=8pi={KAPPA8:.6f})")
    print(f"# C4 = sqrt(pi)Gamma(3/4)/Gamma(1/4) = {C4:.13f}")
    print(f"# rho_c = {RHO_C}")

    # ===================================================================
    # SECTION 1 — Aeon N (hat): radiation + Lambda to its de Sitter future
    # ===================================================================
    print("#\n# --- SECTION 1: aeon N (hat), classical radiation+Lambda, conformal time ---")
    A_hat, rL_hat = 1.0, 1.0e-18
    c1 = (rL_hat / A_hat) ** 0.25          # Tod fixed point (sim dictionary)
    inv_c1sq = 1.0 / c1 ** 2
    H_hat = math.sqrt(KAPPA * rL_hat)      # de Sitter rate sqrt(kappa rho_L / 3)
    u_tr = (rL_hat / A_hat) ** 0.25        # integrand transition in u = 1/a_hat

    def s_of_ahat(a_hat):
        """Conformal time remaining to scri: s = tau_inf - tau(a_hat), via u=1/a."""
        u0 = 1.0 / a_hat
        f = lambda u: 1.0 / np.sqrt(KAPPA * (A_hat * u ** 4 + rL_hat))
        pts = [u_tr] if u_tr < u0 else None
        val, err = quad(f, 0.0, u0, epsabs=1e-14, epsrel=1e-13, limit=400, points=pts)
        return val

    s_ref = s_of_ahat(1.0)
    print(f"# hat aeon: A_hat={A_hat}, rho_L_hat={rL_hat:g}, c1(fixed point)={c1:.6g}, H_Lambda={H_hat:.6g}")
    print(f"# conformal time from a_hat=1 to scri is FINITE: {s_ref:.6g} (Lambda>0 precondition, cf. ccc_crossover)")

    # late-time expansion incl. subleading term. Expanding the quadrature:
    #   s = int_a^inf da'/[H a'^2 sqrt(1 + A/(rho_L a'^4))]
    #     = 1/(H a) - A/(10 H rho_L a^5) + ...  =>  a_hat*H*s = 1 - rho_rad/(10 rho_L) + ...
    ah_grid = np.logspace(5.0, 6.0, 25)
    s_grid = np.array([s_of_ahat(a) for a in ah_grid])
    prod = ah_grid * H_hat * s_grid
    sub_coef = (1.0 - prod) * 10.0 * rL_hat * ah_grid ** 4 / A_hat   # -> 1 if coefficient = -A/(10 rho_L)
    r1 = results["hat_aeon"] = {}
    r1["deSitter_product_limit"] = check(
        "hat de Sitter leading (a_hat*H*s -> 1)", float(prod[-1]), 1.0, 1e-6)
    r1["deSitter_subleading_coef(rad correction, pred -rho_rad/(10 rho_L))"] = check(
        "hat de Sitter subleading coefficient", float(np.mean(sub_coef)), 1.0, 5e-3)

    # ===================================================================
    # SECTION 2 — reciprocal map + aeon N+1 LQC run (the crossing)
    # ===================================================================
    print("#\n# --- SECTION 2: reciprocal map (fixed point) + check-aeon LQC through the bounce ---")
    A_chk, rL_chk = A_hat, rL_hat          # Tod fixed point: same (m, Lambda)
    m_cross = Model(fluids=[Fluid(A=A_chk, w=1.0 / 3.0, name="rad"),
                            Fluid(A=rL_chk, w=-1.0, name="Lambda")],
                    k=0.0, rho_c=RHO_C)
    SLOPE = math.sqrt(KAPPA * A_chk)       # sqrt(kappa A / 3)
    aB_pred = (A_chk / (RHO_C - rL_chk)) ** 0.25
    dtau_pred = C4 * aB_pred / SLOPE
    print(f"# check aeon: A={A_chk}, rho_L={rL_chk:g}, rho_c={RHO_C}; predicted a_B={aB_pred:.8f}, "
          f"delta_tau={dtau_pred:.8f}, slope sqrt(kappa A/3)={SLOPE:.8f}")

    a_start = 260.0
    sol_x, tb_x, aB_x = lqc_conformal(m_cross, a_start, 185.0)
    r2 = results["T1_bounce_amplitude"] = {}
    r2["crossing_run"] = check("T1 a_B (crossing run, contracting entry)", aB_x, aB_pred, 1e-8)

    # linear asymptote fits (both sides), window a in [120, 240]
    tg_in, a_in, v_in = branch(sol_x, sol_x.t[0], tb_x)
    tg_out, a_out, v_out = branch(sol_x, tb_x, sol_x.t[-1])
    w_in = (a_in > 120) & (a_in < 240)
    w_out = (a_out > 120) & (a_out < 240)
    s_in, z_in_raw, _ = fit_linear_zero(tg_in[w_in], a_in[w_in])
    s_out, z_out_raw, _ = fit_linear_zero(tg_out[w_out], a_out[w_out])
    z_in = z_in_raw - tb_x                 # LQC clock centred on the bounce
    z_out = z_out_raw - tb_x
    dtau_meas = 0.5 * (z_in - z_out)
    r4 = results["T4_T8_conformal_defect"] = {}
    r4["delta_tau"] = check("T4 delta_tau (mean of both extrapolated zeros)",
                            dtau_meas, dtau_pred, 1e-4)
    r4["slope_out_vs_sqrt_kappaA3"] = check("T4 outgoing slope vs sqrt(kappa A/3)",
                                            s_out, SLOPE, 1e-6)
    r4["defect_2dtau"] = check("T8 defect z_in - z_out", z_in - z_out, 2 * dtau_pred, 1e-4)
    r4["bounce_at_midpoint"] = check("T8 bounce at midpoint (z_in+z_out)/2 [abs, tau units]",
                                     0.5 * (z_in + z_out), 0.0, 1e-5, kind="abs")
    print(f"# incoming extrapolated zero z_in = {z_in:+.8f}, outgoing z_out = {z_out:+.8f} "
          f"(LQC clock, bounce at 0)")

    # mapped classical (would-be check) trajectory from the hat aeon
    ach_fit = np.linspace(120.0, 240.0, 60)
    tau_hat_fit = np.array([-s_of_ahat(inv_c1sq / ac) for ac in ach_fit])  # clock with scri at 0
    s_map, z_map, _ = fit_linear_zero(tau_hat_fit, ach_fit)
    r4["slope_map_vs_sqrt_kappaA3"] = check("T4 mapped-trajectory slope vs sqrt(kappa A/3)",
                                            s_map, SLOPE, 1e-6)
    r4["Sigma_locus_zmap"] = check("mapped asymptote zero = Gamma_Sigma (hat clock) [abs]",
                                   z_map, 0.0, 1e-6, kind="abs")
    # junction (H4): align the incoming LQC asymptote's zero with the mapped one
    shift = z_map - z_in                   # tau_hat = (tau'' - tb) + shift
    Gamma_b = z_map - z_in                 # bounce location in the common clock
    print(f"# junction (H4) alignment: bounce at Gamma_b = Gamma_Sigma - {z_map - Gamma_b:.8f} "
          f"(predicted displacement delta_tau = {dtau_pred:.8f})")

    # --- T7: corrected reciprocal hypothesis, PAST side only (C2) ---
    ach_t7 = np.logspace(math.log10(2.2 * aB_pred), math.log10(40 * aB_pred), 60)
    tau_hat_t7 = np.array([-s_of_ahat(inv_c1sq / ac) for ac in ach_t7])
    tau_run_t7 = tau_hat_t7 - shift + tb_x
    yL = sol_x.sol(tau_run_t7)
    aL_t7 = yL[0]
    P = aL_t7 / ach_t7                    # = c1^2 a_hat a_LQC = |Omega_hat Omega_check|
    ep_t7 = np.asarray(m_cross.rho(aL_t7)) / RHO_C
    sel = (ep_t7 > 1e-4) & (ep_t7 < 1e-2)
    p_t7 = np.polyfit(np.log(ep_t7[sel]), np.log(P[sel] - 1.0), 1)
    selc = (ep_t7 > 1e-4) & (ep_t7 < 0.05)
    Xc = np.vstack([ep_t7[selc], ep_t7[selc] ** 2]).T
    coef_t7, *_ = np.linalg.lstsq(Xc, P[selc] - 1.0, rcond=None)
    r7 = results["T7_reciprocal_hypothesis"] = {}
    r7["past_exponent"] = check("T7 past-side |Om Om|-1 ~ (rho/rho_c)^p, p", p_t7[0], 1.0, 5e-3)
    r7["past_coefficient"] = check("T7 past-side coefficient (pred 1/6)",
                                   float(coef_t7[0]), 1.0 / 6.0, 1e-2)
    print(f"# T7 second-order coefficient (vs e'=rho_LQC/rho_c): {coef_t7[1]:+.5f} "
          f"(pred +41/504 = {41/504:+.5f}; tested tightly in T5)")

    # --- future side (C2): offset from the CONTINUED Tod solution decays as (rho/rho_c)^{1/4}.
    # Offset measured relative to the LQC trajectory itself: (a_LQC - a_cont)/a_LQC =
    # 2 C4 (rho/rho_c)^{1/4} (1 + O((rho/rho_c)^{3/4})); dividing by a_cont instead
    # would inject a spurious O(e'^{1/4}) correction from the constant 2 C4 a_B defect.
    sel_f = (a_out > 3.0 * aB_pred) & (a_out < 245.0)
    tau_hat_out = (tg_out - tb_x) + shift
    a_cont = s_map * (tau_hat_out - z_map)
    rel_f = (a_out[sel_f] - a_cont[sel_f]) / a_out[sel_f]
    ep_f = np.asarray(m_cross.rho(a_out[sel_f])) / RHO_C
    mask_f = (ep_f > 1e-8) & (ep_f < 1e-3)
    p_f = np.polyfit(np.log(ep_f[mask_f]), np.log(rel_f[mask_f]), 1)
    amp_f = math.exp(p_f[1])
    r7["future_decay_exponent"] = check("C2 future-side offset exponent (pred 1/4)",
                                        p_f[0], 0.25, 2e-3, kind="abs")
    r7["future_decay_amplitude"] = check("C2 future-side amplitude (pred 2*C4)",
                                         amp_f, 2 * C4, 5e-3)

    # ===================================================================
    # SECTION 3 — exact laws, pure-radiation check aeon (machine precision)
    # ===================================================================
    print("#\n# --- SECTION 3: exact seam laws (pure radiation, rho_L=0) ---")
    m_pure = Model(fluids=[Fluid(A=1.0, w=1.0 / 3.0, name="rad")], k=0.0, rho_c=RHO_C)
    aB_p = (1.0 / RHO_C) ** 0.25
    tB_p = 0.5 / math.sqrt(KAPPA * RHO_C)          # sqrt(3/(4 kappa rho_c))
    dtau_p = C4 * aB_p / SLOPE
    print(f"# radiation-only predictions: a_B={aB_p:.8f}, t_B={tB_p:.8f} t_Pl, delta_tau={dtau_p:.8f}")

    sol_c, tb_c, aB_c = lqc_conformal(m_pure, a_start, 185.0)
    results["T1_bounce_amplitude"]["pure_radiation"] = check(
        "T1 a_B (pure radiation)", aB_c, aB_p, 1e-9)

    # T3: exact conformal-time solution via 2F1
    tg3, a3, v3 = branch(sol_c, tb_c, sol_c.t[-1], n=4000)
    x3 = (aB_p / a3) ** 4
    lhs = SLOPE * (tg3 - tb_c)
    rhs3 = a3 * hyp2f1(-0.25, 0.5, 0.75, np.clip(x3, 0, 1)) - C4 * aB_p
    t3_err = float(np.max(np.abs(lhs - rhs3)))
    r3 = results["T3_conformal_2F1"] = check(
        "T3 max |sqrt(kA/3)(tau-tau_b) - [a 2F1 - C4 a_B]| [abs, a units]",
        t3_err, 0.0, 1e-6, kind="abs")

    # T6: exact velocity law
    m6 = a3 > 1.05 * aB_p
    v_pred = SLOPE * np.sqrt(1.0 - x3[m6])
    t6_err = float(np.max(np.abs(v3[m6] / v_pred - 1.0)))
    results["T6_velocity_law"] = check("T6 max rel err of a'(a) law (a>1.05 a_B)",
                                       t6_err, 0.0, 1e-8, kind="abs")

    # T4/T8 on the pure run (for the residual-law reference asymptote)
    tgi, ai, vi = branch(sol_c, sol_c.t[0], tb_c)
    tgo, ao, vo = branch(sol_c, tb_c, sol_c.t[-1])
    wi = (ai > 120) & (ai < 240); wo = (ao > 120) & (ao < 240)
    s_i, zi_raw, _ = fit_linear_zero(tgi[wi], ai[wi])
    s_o, zo_raw, _ = fit_linear_zero(tgo[wo], ao[wo])
    zi, zo = zi_raw - tb_c, zo_raw - tb_c
    results["T4_T8_conformal_defect"]["pure_delta_tau"] = check(
        "T4 delta_tau (pure radiation)", 0.5 * (zi - zo), dtau_p, 1e-5)

    # T5: residual law vs the fitted classical asymptote (exact 2F1 relation, C1)
    print("# T5 (seam residual law), outgoing branch, a_cl = fitted classical asymptote:")
    sel5 = (ao > aB_c) & (ao < 245.0) & (tgo - tb_c > 1e-3)
    a5 = ao[sel5]
    acl5 = s_o * ((tgo[sel5] - tb_c) - zo)
    rr = a5 / acl5
    ep5 = (aB_c / a5) ** 4                 # e' (physical LQC density / rho_c)
    ee5 = (aB_c / acl5) ** 4               # e  (extrapolated classical density / rho_c)
    rr_exact = 1.0 / hyp2f1(-0.25, 0.5, 0.75, np.clip(ep5, 0, 1))
    t5_exact = float(np.max(np.abs(rr / rr_exact - 1.0)))
    r5 = results["T5_residual_law"] = {}
    r5["exact_2F1_relation"] = check(
        "T5 exact a_LQC/a_cl = 1/2F1 (max rel dev, whole branch incl. bounce)",
        t5_exact, 0.0, 1e-6, kind="abs")
    mfit = (ep5 > 1e-6) & (ep5 < 1e-2)   # (plot range)
    # leading coefficients, both density variables (C1), from the measured asymptote
    mser = (ep5 > 1e-5) & (ep5 < 0.05)
    Xp = np.vstack([ep5[mser], ep5[mser] ** 2]).T
    cp, *_ = np.linalg.lstsq(Xp, rr[mser] - 1.0, rcond=None)
    Xe = np.vstack([ee5[mser], ee5[mser] ** 2]).T
    ce, *_ = np.linalg.lstsq(Xe, rr[mser] - 1.0, rcond=None)
    r5["coef1_eprime"] = check("T5 coeff of e'=(a_B/a_LQC)^4 (pred 1/6)", float(cp[0]), 1 / 6, 1e-3)
    r5["coef1_e"] = check("T5 coeff of e=(a_B/a_cl)^4 (pred 1/6)", float(ce[0]), 1 / 6, 1e-3)
    # second-order coefficients: extract as the intercept of (r-1-x/6)/x^2 vs x, using
    # the ANALYTIC asymptote a_cl = sqrt(kappa A/3)(tau-tau_b) + C4 a_B (its slope and
    # zero were independently verified in T4 above); the measured-asymptote fit noise
    # (~4e-7 from the linear fit) would otherwise swamp the e'^2 term at small e'.
    acl_ex = SLOPE * (tgo[sel5] - tb_c) + C4 * aB_p
    rrx = a5 / acl_ex
    epx = (aB_p / a5) ** 4
    eex = (aB_p / acl_ex) ** 4
    # power-law exponent of the residual (leading-order statement: fit below e'=1e-3,
    # where the known +41/504 e'^2 term does not bias the slope; the analytic asymptote
    # keeps the noise floor ~1e-9, below the smallest residual 1.7e-7 in the fit range)
    mfx = (epx > 1e-6) & (epx < 1e-3)
    pexp = np.polyfit(np.log(epx[mfx]), np.log(rrx[mfx] - 1.0), 1)
    r5["exponent"] = check("T5 residual exponent (Delta a/a ~ (rho/rho_c)^p)", pexp[0], 1.0, 2e-3)
    m2 = (epx > 0.005) & (epx < 0.06)
    c2p = np.polyfit(epx[m2], (rrx[m2] - 1.0 - epx[m2] / 6.0) / epx[m2] ** 2, 1)[1]
    c2e = np.polyfit(eex[m2], (rrx[m2] - 1.0 - eex[m2] / 6.0) / eex[m2] ** 2, 1)[1]
    r5["coef2_eprime"] = check("T5 coeff of e'^2 (pred +41/504)", float(c2p), 41 / 504, 5e-3)
    r5["coef2_e"] = check("T5 coeff of e^2 (pred -5/168)", float(c2e), -5 / 168, 5e-3)

    # --- T2: proper-time trajectory against the SYMPLECTIC integrator ---
    print("# T2 (proper-time trajectory) with the Yoshida-4 symplectic integrator, dt=1e-3:")
    dt = 1.0e-3
    n_steps = 80000
    a_y = np.empty(n_steps + 1); v_y = np.empty(n_steps + 1)
    a_y[0] = 15.0; v_y[0] = -math.sqrt(float(m_pure.F(15.0)))
    aa, vv = a_y[0], v_y[0]
    for i in range(n_steps):
        aa, vv = yoshida4_step(m_pure, aa, vv, dt)
        a_y[i + 1] = aa; v_y[i + 1] = vv
    t_y = dt * np.arange(n_steps + 1)
    ib = int(np.argmax(v_y >= 0.0))                       # first index past the bounce
    # Newton refinement of the bounce time using the exact acceleration
    tb_y = t_y[ib] - v_y[ib] / (0.5 * float(m_pure.Fprime(a_y[ib])))
    a_pred_t = aB_p * (1.0 + ((t_y - tb_y) / tB_p) ** 2) ** 0.25
    t2_err = float(np.max(np.abs(a_y / a_pred_t - 1.0)))
    results["T2_proper_trajectory"] = check(
        "T2 max rel err a(t) vs a_B^4[1+(t/t_B)^2] (symplectic, 80k steps)",
        t2_err, 0.0, 1e-6, kind="abs")
    # t_B measured as the proper-time half-density point rho(t_B) = rho_c/2
    a_half = (2.0 / RHO_C) ** 0.25
    f_ah = lambda tt: np.interp(tt, t_y, a_y) - a_half
    t_hp = brentq(f_ah, tb_y, t_y[-1]); t_hm = brentq(f_ah, t_y[0], tb_y)
    tB_meas = 0.5 * (t_hp - t_hm)
    results["T2_tB"] = check("T2 t_B measured (rho=rho_c/2 half-width)", tB_meas, tB_p, 1e-6)

    # --- T11: seam thickness and superinflation band ---
    print("# T11 (seam thickness):")
    r11 = results["T11_seam"] = {"eps_table": []}
    # outgoing residual vs the analytic asymptote (noise ~1e-9; the fitted asymptote's
    # ~1e-7 systematic would shift the eps=1e-5 crossing by ~0.1%, cf. T4/T5 above)
    devo = ao / (SLOPE * (tgo - tb_c) + C4 * aB_p) - 1.0
    for eps in (1e-2, 1e-3, 1e-4, 1e-5):
        # a_eps, tau_eps: where the residual crosses eps (conformal run, interpolated)
        j = np.where((devo < eps) & (ao > aB_c))[0][0]
        a_eps = float(np.interp(eps, devo[j:j - 2:-1], ao[j:j - 2:-1]))
        t_eps = float(brentq(lambda tt: np.interp(tt, t_y, a_y) - a_eps, tb_y, t_y[-1])) - tb_y
        tau_eps = float(np.interp(eps, devo[j:j - 2:-1], tgo[j:j - 2:-1])) - tb_c
        # exact predictions from the 2F1 seam geometry (T3/T5), and the derivation's
        # leading-order closed forms (exact only as eps -> 0):
        a_eps_ex = brentq(lambda A_: 1.0 / float(hyp2f1(-0.25, 0.5, 0.75, (aB_p / A_) ** 4))
                          - 1.0 - eps, 1.02 * aB_p, 400.0)
        t_eps_ex = tB_p * math.sqrt((a_eps_ex / aB_p) ** 4 - 1.0)
        tau_eps_ex = (a_eps_ex * float(hyp2f1(-0.25, 0.5, 0.75, (aB_p / a_eps_ex) ** 4))
                      - C4 * aB_p) / SLOPE
        a_lead = (6 * eps) ** -0.25
        t_lead = tB_p * math.sqrt(1.0 / (6 * eps) - 1.0)
        tau_lead = aB_p * ((6 * eps) ** -0.25 - C4) / SLOPE
        row = dict(eps=eps,
                   a_eps=check(f"T11 a_eps/a_B vs exact 2F1 crossing (eps={eps:g})",
                               a_eps / aB_c, a_eps_ex / aB_p, 1e-3),
                   dt_eps=check(f"T11 Delta t_eps vs exact (eps={eps:g})", t_eps, t_eps_ex, 1e-3),
                   dtau_eps=check(f"T11 Delta tau_eps vs exact (eps={eps:g})",
                                  tau_eps, tau_eps_ex, 1e-3),
                   leading_forms=dict(a_over_aB=a_lead, dt=t_lead, dtau=tau_lead))
        print(f"#   leading-order closed forms at eps={eps:g}: a_eps/a_B=(6eps)^-1/4={a_lead:.4f} "
              f"(dev {a_eps / aB_c / a_lead - 1:+.2%}), Dt={t_lead:.4f} (dev {t_eps / t_lead - 1:+.2%}), "
              f"Dtau={tau_lead:.4f} (dev {tau_eps / tau_lead - 1:+.2%}) [higher order in eps]")
        r11["eps_table"].append(row)
    # superinflation band: Hdot > 0 exactly for |t| < t_B, a < 2^{1/4} a_B
    Hdot = 0.5 * np.array([float(m_pure.Fprime(x)) for x in a_y]) / a_y - (v_y / a_y) ** 2
    jj = np.where((Hdot[:-1] > 0) & (Hdot[1:] <= 0) & (t_y[:-1] > tb_y))[0][0]
    t_si = float(np.interp(0.0, Hdot[jj + 1:jj - 1:-1], t_y[jj + 1:jj - 1:-1])) - tb_y
    a_si = float(np.interp(t_si + tb_y, t_y, a_y))
    r11["superinflation_t"] = check("T11 superinflation half-width (pred t_B)", t_si, tB_p, 1e-4)
    r11["superinflation_a"] = check("T11 superinflation edge a (pred 2^{1/4} a_B)",
                                    a_si, 2 ** 0.25 * aB_p, 1e-4)

    # rho_c scan: a_B ~ rho_c^{-1/4}, t_B ~ rho_c^{-1/2}, delta_tau ~ rho_c^{-1/4}
    print("# T11 (rho_c scalings): scanning rho_c in {0.1, 0.41, 1.0, 4.1, 10}")
    rc_list = np.array([0.1, 0.41, 1.0, 4.1, 10.0])
    aB_s, tB_s, dtau_s = [], [], []
    for rc in rc_list:
        mm = Model(fluids=[Fluid(A=1.0, w=1.0 / 3.0)], k=0.0, rho_c=rc)
        aBp = rc ** -0.25
        # conformal run for a_B and delta_tau
        sc, tbc, aBc = lqc_conformal(mm, 90.0 * aBp, 2.2 * (92.0 * aBp) / SLOPE)
        ti, aiv, _ = branch(sc, sc.t[0], tbc, n=8000)
        to, aov, _ = branch(sc, tbc, sc.t[-1], n=8000)
        wiv = (aiv > 40 * aBp) & (aiv < 80 * aBp); wov = (aov > 40 * aBp) & (aov < 80 * aBp)
        _, ziv, _ = fit_linear_zero(ti[wiv], aiv[wiv])
        _, zov, _ = fit_linear_zero(to[wov], aov[wov])
        # proper run for t_B
        tBp = 0.5 / math.sqrt(KAPPA * rc)
        sp, tbp, _ = lqc_proper(mm, 8.0 * aBp, 150.0 * tBp)
        ah = (2.0 / rc) ** 0.25
        th = brentq(lambda tt: float(sp.sol(tt)[0]) - ah, tbp, sp.t[-1])
        aB_s.append(aBc); tB_s.append(th - tbp); dtau_s.append(0.5 * ((ziv - tbc) - (zov - tbc)))
    aB_s, tB_s, dtau_s = map(np.array, (aB_s, tB_s, dtau_s))
    sl_aB = np.polyfit(np.log(rc_list), np.log(aB_s), 1)[0]
    sl_tB = np.polyfit(np.log(rc_list), np.log(tB_s), 1)[0]
    sl_dt = np.polyfit(np.log(rc_list), np.log(dtau_s), 1)[0]
    r11["scaling_aB"] = check("T11 d ln a_B / d ln rho_c (pred -1/4)", sl_aB, -0.25, 1e-3, kind="abs")
    r11["scaling_tB"] = check("T11 d ln t_B / d ln rho_c (pred -1/2)", sl_tB, -0.5, 1e-3, kind="abs")
    r11["scaling_dtau"] = check("T11 d ln delta_tau / d ln rho_c (pred -1/4)", sl_dt, -0.25, 1e-3, kind="abs")
    print("# (all seam measures -> 0 as rho_c -> infinity: the Tod limit, prop. item (iv))")

    # ===================================================================
    # SECTION 4 — parameter fixing: the aeon map, its invariant, the inequality
    # ===================================================================
    print("#\n# --- SECTION 4: parameter fixing (T9) and Lambda renormalisation (T10) ---")
    # general-c1 map: build the mapped trajectory numerically and regress its
    # Friedmann function on [1, a^4] (flat): recovers (A_check, rho_L_check).
    ah9 = np.logspace(3.0, 6.0, 200)          # hat grid spanning the Lambda transition
    vh9 = np.sqrt(KAPPA * (A_hat + rL_hat * ah9 ** 4))     # hat constraint: a_hat'
    r9 = results["T9_aeon_map"] = {"scan": []}
    for fac in (0.3, 1.0, 3.0, 10.0):
        c1g = fac * c1
        A_pred, rL_pred = rL_hat / c1g ** 4, A_hat * c1g ** 4
        ac9 = 1.0 / (c1g ** 2 * ah9)
        vc9 = vh9 / (c1g ** 2 * ah9 ** 2)      # |a_check'| under the reciprocal map
        # regression in rescaled variables (z = alpha + beta*u; alpha=beta=1 iff the
        # map algebra holds) — raw columns [1, a^4] span ~1e18 and are numerically singular
        z9 = vc9 ** 2 / (KAPPA * A_pred)
        u9 = (rL_pred / A_pred) * ac9 ** 4
        X9 = np.vstack([1.0 / z9, u9 / z9]).T   # rows weighted by 1/z (relative errors)
        cf, *_ = np.linalg.lstsq(X9, np.ones_like(z9), rcond=None)
        A_meas, rL_meas = cf[0] * A_pred, cf[1] * rL_pred
        entry = dict(
            c1_over_c1fp=fac,
            A_check=check(f"T9 A_check (c1={fac:g} c1_fp)", A_meas, A_pred, 1e-8),
            rL_check=check(f"T9 rho_L_check (c1={fac:g} c1_fp)", rL_meas, rL_pred, 1e-8),
            invariant=check(f"T9 invariant A*rho_L (c1={fac:g} c1_fp)",
                            A_meas * rL_meas, A_hat * rL_hat, 1e-8))
        r9["scan"].append(entry)
    print("# fixed point (c1 = c1_fp): A_check = A_hat and rho_L_check = rho_L_hat -> aeon self-similar")
    print("# (rho_c does not enter the map: the correction term vanishes in both asymptotic regimes)")

    # the new LQC inequality: expanding check aeon exists iff rho_L_check < rho_c
    c1_thr = (RHO_C / A_hat) ** 0.25
    agrid = np.logspace(-3, 6, 4000)
    okd = {}
    for lbl, c1t in (("below", 0.75), ("above", 0.85)):
        rLt = A_hat * c1t ** 4
        mt = Model(fluids=[Fluid(A=rL_hat / c1t ** 4, w=1 / 3), Fluid(A=rLt, w=-1.0)],
                   k=0.0, rho_c=RHO_C)
        Fmax = float(np.max(mt.F(agrid)))
        exists = Fmax > 0
        okd[lbl] = dict(c1=c1t, rho_L_check=rLt, F_max=Fmax, expanding_branch=exists)
        print(f"# T9 inequality: c1={c1t} ({lbl} threshold c1_max=(rho_c/A_hat)^(1/4)={c1_thr:.6f}): "
              f"rho_L_check={rLt:.4f} {'<' if rLt < RHO_C else '>'} rho_c -> max F = {Fmax:.3g} "
              f"-> expanding LQC branch {'EXISTS' if exists else 'FORBIDDEN'}")
    ineq_ok = okd["below"]["expanding_branch"] and not okd["above"]["expanding_branch"]
    _pass.append(("T9 inequality rho_L_check < rho_c bounds c1", ineq_ok))
    print(f"# T9 inequality test -> {'PASS' if ineq_ok else 'FAIL'}")
    r9["inequality"] = dict(c1_threshold=c1_thr, cases=okd, ok=bool(ineq_ok))

    # --- T10: Lambda renormalisation at rho_L = 0.01 rho_c (dedicated run, C4) ---
    rL10 = 0.01 * RHO_C
    m10 = Model(fluids=[Fluid(A=1.0, w=1 / 3), Fluid(A=rL10, w=-1.0)], k=0.0, rho_c=RHO_C)
    sol10, tb10, aB10 = lqc_proper(m10, 5.0, 120.0)
    r10 = results["T10_Lambda_renormalisation"] = {}
    r10["bounce"] = check("T1/T10 a_B with Lambda (pred (A/(rho_c-rho_L))^{1/4})",
                          aB10, (1.0 / (RHO_C - rL10)) ** 0.25, 1e-8)
    aE, vE = sol10.sol(sol10.t[-1])
    H2_ratio = (vE / aE) ** 2 / (KAPPA * rL10)
    r10["H2_depression"] = check("T10 H_inf^2/(kappa rho_L/3) (pred 1 - rho_L/rho_c = 0.99)",
                                 float(H2_ratio), 0.99, 1e-6)
    r10["H_depression_pct"] = 100.0 * (1.0 - math.sqrt(H2_ratio))
    print(f"# T10: measured depression of H_inf: {100 * (1 - math.sqrt(H2_ratio)):.4f}% (pred 0.5013%); "
          f"naive (no renormalisation) would give ratio 1.0 -> ruled out at "
          f"{abs(H2_ratio - 1.0) / max(1e-16, abs(H2_ratio - 0.99)):.3g}x the residual")

    # ===================================================================
    # SECTION 5 — T12: k = +1
    # ===================================================================
    print("#\n# --- SECTION 5: k=+1 (T12) ---")
    m12 = Model(fluids=[Fluid(A=4.8609, w=1 / 3, name="rad")], k=1.0, rho_c=RHO_C)
    roots = m12.turning_points(1e-2, 50.0, n_scan=40000)
    cls = [m12.classify_turning_point(r) for r in roots]
    rho_b12 = float(m12.rho(roots[0])) / RHO_C
    print(f"# closed radiation LQC (A=4.8609, as in validate_single_cycle.py): turning points a = {np.round(roots, 6)}")
    print(f"# smallest root: {cls[0]} (C5: bounce = SMALLEST a-root), largest root: {cls[-1]}")
    ok12a = (cls[0] == "bounce") and (cls[-1] == "turnaround") and (rho_b12 < 1.0)
    _pass.append(("T12 k=+1 bounce=smallest root, rho_b<rho_c", ok12a))
    print(f"# bounce density rho_b = {rho_b12:.4f} rho_c (<1; validate_single_cycle.py: 0.911) -> "
          f"{'PASS' if ok12a else 'FAIL'}")
    r12 = results["T12_closed"] = dict(
        roots=[float(x) for x in roots], classes=cls,
        rho_bounce_over_rho_c=rho_b12, ok_structure=bool(ok12a))

    # reciprocal map preserves k: map a closed hat solution, fit the check-side
    # Friedmann function on [1, a^2, a^4] with SPLINE-derivative velocities.
    A_h12, rL_h12, c1_12 = 1.0, 0.01, 0.1
    Gcl = lambda a: KAPPA * (A_h12 + rL_h12 * a ** 4) - a ** 2   # k=+1 classical
    sol12 = solve_ivp(lambda a, y: [1.0 / math.sqrt(Gcl(a))], (1.0, 1000.0), [0.0],
                      method="DOP853", rtol=1e-12, atol=1e-14, dense_output=True)
    a_h12 = np.logspace(0.0, 3.0, 4000)
    tau12 = sol12.sol(a_h12)[0]
    ac12 = 1.0 / (c1_12 ** 2 * a_h12)      # mapped trajectory (decreasing in tau)
    spl = CubicSpline(tau12, ac12)
    tmid = tau12[40:-40]
    ac_m = spl(tmid); vc_m = spl(tmid, 1)
    selk = (ac_m > 0.5) & (ac_m < 80.0)
    yk = vc_m[selk] ** 2
    Xk = np.vstack([np.ones_like(ac_m[selk]), ac_m[selk] ** 2, ac_m[selk] ** 4]).T
    wk = 1.0 / yk
    cfk, *_ = np.linalg.lstsq(Xk * wk[:, None], yk * wk, rcond=None)
    k_meas = -cfk[1]
    A12_meas, rL12_meas = cfk[0] / KAPPA, cfk[2] / KAPPA
    r12["map_preserves_k"] = check("T12 k_check from mapped closed solution (pred k_hat=1)",
                                   float(k_meas), 1.0, 1e-3)
    r12["map_A_check"] = check("T12 A_check closed map (pred rho_L_hat/c1^4)",
                               float(A12_meas), rL_h12 / c1_12 ** 4, 1e-3)
    r12["map_rhoL_check"] = check("T12 rho_L_check closed map (pred A_hat c1^4)",
                                  float(rL12_meas), A_h12 * c1_12 ** 4, 1e-2)

    # ===================================================================
    # SECTION 6 — figure
    # ===================================================================
    fig, ax = plt.subplots(2, 2, figsize=(13.0, 9.2))

    # (a) the two-aeon crossing in the common (bridging) conformal clock
    axa = ax[0, 0]
    tau_common_L = (tg_in - tb_x) + shift
    tau_common_O = (tg_out - tb_x) + shift
    mL = tau_common_L > -16; mO = tau_common_O < 16
    ach_pl = np.logspace(math.log10(0.35), math.log10(46.0), 300)
    tau_pl = np.array([-s_of_ahat(inv_c1sq / ac) for ac in ach_pl])
    axa.plot(tau_pl, ach_pl, c="C0", lw=2.2, label=r"mapped previous aeon $c_1^{-2}/\hat a$")
    axa.plot(tau_common_L[mL], a_in[mL], c="C1", lw=1.5, ls="--")
    axa.plot(tau_common_O[mO], a_out[mO], c="C1", lw=1.5, ls="--",
             label=r"LQC check aeon $N{+}1$ (through bounce)")
    tt = np.linspace(z_map, 14, 50)
    axa.plot(tt, s_map * (tt - z_map), c="C2", lw=1.0, ls=":",
             label="continued Tod solution (bang at $\\Gamma_\\Sigma$)")
    tt2 = np.linspace(Gamma_b + z_out, 14, 50)
    axa.plot(tt2, s_out * (tt2 - (Gamma_b + z_out)), c="C3", lw=1.0, ls=":",
             label=r"outgoing asymptote (bang at $\Gamma_\Sigma-2\delta\tau$)")
    axa.axvline(z_map, color="k", lw=0.6, alpha=0.4)
    axa.set_xlim(-16, 16); axa.set_ylim(0, 44)
    # inset: the seam itself (the three extrapolated loci differ by delta_tau each)
    axi = axa.inset_axes([0.56, 0.42, 0.42, 0.40])
    axi.plot(tau_pl, ach_pl, c="C0", lw=2.0)
    axi.plot(tau_common_L, a_in, c="C1", lw=1.3, ls="--")
    axi.plot(tau_common_O, a_out, c="C1", lw=1.3, ls="--")
    tt3 = np.linspace(z_map, 1.4, 30)
    axi.plot(tt3, s_map * (tt3 - z_map), c="C2", ls=":", lw=1.1)
    tt4 = np.linspace(Gamma_b + z_out, 1.4, 30)
    axi.plot(tt4, s_out * (tt4 - (Gamma_b + z_out)), c="C3", ls=":", lw=1.1)
    for xv, lab, col, yy in ((z_map, r"$\Gamma_\Sigma$", "C2", 3.55),
                             (Gamma_b, r"$\Gamma_b$", "k", 3.0),
                             (Gamma_b + z_out, r"$\Gamma_\Sigma\!-\!2\delta\tau$", "C3", 2.45)):
        axi.axvline(xv, color=col, lw=0.7, alpha=0.6)
        axi.text(xv - 0.06, yy, lab, ha="right", fontsize=8, color=col)
    axi.set_xlim(-1.8, 1.4); axi.set_ylim(0, 4.1)
    axi.tick_params(labelsize=7)
    axa.indicate_inset_zoom(axi, edgecolor="gray", alpha=0.4)
    axa.set_xlabel(r"common conformal time $\tau$  ($\Gamma_\Sigma=0$)")
    axa.set_ylabel(r"scale factor (check frame)")
    axa.set_title("Two-aeon crossing: Tod map + LQC seam\n"
                  rf"$\delta\tau_{{\rm meas}}={dtau_meas:.5f}$ vs $C_4 a_B\sqrt{{3/\kappa A}}={dtau_pred:.5f}$")
    axa.legend(fontsize=8, loc="upper left")

    # (b) past-side residual law
    axb = ax[0, 1]
    axb.loglog(ep_t7, P - 1.0, "o", ms=4, mfc="none", c="C0",
               label=r"$|\hat\Omega\check\Omega|-1$ (via the aeon map)")
    axb.loglog(ep5[mfit], rr[mfit] - 1.0, ".", ms=3, c="C1",
               label=r"$a_{\rm LQC}/a_{\rm cl}-1$ (pure radiation)")
    xg = np.logspace(-7, -1.2, 100)
    axb.loglog(xg, xg / 6.0, "k--", lw=1, label=r"$\frac{1}{6}\,\rho/\rho_c$")
    axb.loglog(xg, 1.0 / hyp2f1(-0.25, 0.5, 0.75, xg) - 1.0, "r:", lw=1.4,
               label=r"exact $1/{}_2F_1-1$")
    axb.set_xlabel(r"$\rho/\rho_c$"); axb.set_ylabel(r"fractional deviation")
    axb.set_title("Seam residual (past side):\n"
                  rf"exponent {pexp[0]:.4f} (pure radiation), {p_t7[0]:.4f} (via map); coeff {cp[0]:.5f} (pred $1/6$)")
    axb.legend(fontsize=8)

    # (c) future-side offset from the continued Tod solution
    axc = ax[1, 0]
    axc.loglog(ep_f[mask_f], rel_f[mask_f], ".", ms=3, c="C1", label="measured offset")
    xf = np.logspace(-8, -3, 50)
    axc.loglog(xf, 2 * C4 * xf ** 0.25, "k--", lw=1, label=r"$2C_4\,(\rho/\rho_c)^{1/4}$")
    axc.set_xlabel(r"$\rho/\rho_c$")
    axc.set_ylabel(r"$(a_{\rm LQC}-a_{\rm Tod,cont})/a_{\rm LQC}$")
    axc.set_title("Future side: offset decays as $(\\rho/\\rho_c)^{1/4}$\n"
                  rf"exponent {p_f[0]:.4f} (pred 0.25), amp {amp_f:.4f} (pred $2C_4$={2 * C4:.4f})")
    axc.legend(fontsize=8)

    # (d) rho_c scalings of the seam measures
    axd = ax[1, 1]
    for vals, sl, lab, pred in ((aB_s, sl_aB, r"$a_B$", -0.25),
                                (tB_s, sl_tB, r"$t_B$", -0.5),
                                (dtau_s, sl_dt, r"$\delta\tau$", -0.25)):
        ln, = axd.loglog(rc_list, vals, "o", ms=5)
        axd.loglog(rc_list, vals[1] * (rc_list / rc_list[1]) ** pred, "--", lw=0.9,
                   c=ln.get_color(), label=f"{lab}: slope {sl:.4f} (pred {pred:g})")
    axd.set_xlabel(r"$\rho_c\ [\rho_{\rm Pl}]$"); axd.set_ylabel("seam measure")
    axd.set_title("Scaling with $\\rho_c$:\nall seam measures $\\to 0$ as "
                  r"$\rho_c\to\infty$ (Tod limit)")
    axd.legend(fontsize=8)

    fig.tight_layout()
    figpath = os.path.join(FIG, "seam_crossing.png")
    fig.savefig(figpath, dpi=140)
    print(f"#\n# figure saved: {figpath}")

    # ===================================================================
    # summary + JSON
    # ===================================================================
    n_ok = sum(1 for _, ok in _pass if ok)
    n_all = len(_pass)
    fails = [nm for nm, ok in _pass if not ok]
    results["summary"] = dict(n_pass=n_ok, n_tests=n_all, failures=fails,
                              parameters=dict(A_hat=A_hat, rho_L_hat=rL_hat,
                                              c1_fixed_point=c1, rho_c=RHO_C))
    with open(os.path.join(RES, "seam_crossing.json"), "w") as f:
        json.dump(results, f, indent=2)
    print(f"# wrote results/seam_crossing.json")
    print(f"#\n# ================= SUMMARY: {n_ok}/{n_all} prediction tests PASS =================")
    if fails:
        print("# FAILURES:")
        for nm in fails:
            print(f"#   - {nm}")


if __name__ == "__main__":
    main()
