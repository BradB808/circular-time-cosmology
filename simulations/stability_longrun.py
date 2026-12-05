"""
stability_longrun.py — long-run stability of the closed (k=+1) LQC toy model:
10^4-cycle symplectic integration and a Monte-Carlo over parameter priors.

For the closed (k=+1) radiation-filled LQC universe we:
  (1) integrate 10^4 genuine bounce cycles with a 4th-order Yoshida symplectic
      integrator and measure the ACTUAL drift Delta a_max / a_max;
  (2) repeat with a non-symplectic RK4 of equal order/cost to show the
      qualitative difference (secular drift) -- i.e. why symplectic matters;
  (3) run a Monte-Carlo over the parameter priors and report the ACTUAL
      sigma(a_max)/a_max.

Everything printed/saved is measured, not assumed.
"""
import numpy as np
import time, json, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from lqc_core import Model, Fluid, KAPPA

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results"); FIG = os.path.join(HERE, "figures")
os.makedirs(RES, exist_ok=True); os.makedirs(FIG, exist_ok=True)

# Yoshida4 coefficients (triple jump)
_CBRT2 = 2.0 ** (1.0 / 3.0)
_W1 = 1.0 / (2.0 - _CBRT2); _W0 = -_CBRT2 / (2.0 - _CBRT2)
C = (_W1 / 2.0, (_W0 + _W1) / 2.0, (_W0 + _W1) / 2.0, _W1 / 2.0)
D = (_W1, _W0, _W1)


def make_radiation_funcs(A, rho_c, k):
    """Fast scalar closures for the radiation closed model.
       F(a) = c1 a^-2 - (c2/3) a^-6 - k ;  force = 0.5 F' = -c1 a^-3 + c2 a^-7."""
    c1 = KAPPA * A
    c2 = 3.0 * KAPPA * A * A / rho_c

    def F(a):
        a2 = a * a
        return c1 / a2 - (c2 / 3.0) / (a2 * a2 * a2) - k

    def force(a):  # = 0.5 * F'(a)
        a3 = a * a * a
        return -c1 / a3 + c2 / (a3 * a3 * a)
    return F, force


def run_yoshida(F, force, a0, v0, dt, n_cycles):
    """Integrate until n_cycles bounces; record a_max & period per cycle."""
    a, v = a0, v0
    a_prev, v_prev = a, v
    a_max_list = []
    bounce_times = []
    cmax = 0.0
    t = 0.0
    cycle = 0
    # we start AT a bounce (v0=0). Count a completed cycle each time v goes -> +
    in_expansion = True
    a_peak = a
    while cycle < n_cycles:
        a_prev, v_prev = a, v
        # one Yoshida step
        a = a + C[0] * dt * v
        v = v + D[0] * dt * force(a)
        a = a + C[1] * dt * v
        v = v + D[1] * dt * force(a)
        a = a + C[2] * dt * v
        v = v + D[2] * dt * force(a)
        a = a + C[3] * dt * v
        t += dt
        # track peak (turnaround)
        if a > a_peak:
            a_peak = a
        # detect turnaround v: + -> - (record a_max via parabolic refine)
        if v_prev > 0.0 >= v:
            # parabolic interpolation of peak using (a_prev, v_prev) & (a, v)
            # peak where v=0: linear in v over the step
            frac = v_prev / (v_prev - v)
            a_at_peak = a_prev + frac * (a - a_prev)
            a_max_list.append(a_at_peak)
        # detect bounce v: - -> + (end of a cycle)
        if v_prev < 0.0 <= v:
            bounce_times.append(t)
            cycle += 1
        c = 0.5 * (v * v - F(a))
        if abs(c) > cmax:
            cmax = abs(c)
    return np.array(a_max_list), np.array(bounce_times), cmax


def run_rk4(F, force, a0, v0, dt, n_cycles):
    """Classical RK4 on (a,v); same diagnostics."""
    def deriv(a, v):
        return v, force(a)
    a, v = a0, v0
    a_max_list = []
    bounce_times = []
    cmax = 0.0
    t = 0.0
    cycle = 0
    # nudge off the exact turning point so RK4 starts moving
    while cycle < n_cycles:
        a_prev, v_prev = a, v
        k1a, k1v = deriv(a, v)
        k2a, k2v = deriv(a + 0.5 * dt * k1a, v + 0.5 * dt * k1v)
        k3a, k3v = deriv(a + 0.5 * dt * k2a, v + 0.5 * dt * k2v)
        k4a, k4v = deriv(a + dt * k3a, v + dt * k3v)
        a = a + dt / 6.0 * (k1a + 2 * k2a + 2 * k3a + k4a)
        v = v + dt / 6.0 * (k1v + 2 * k2v + 2 * k3v + k4v)
        t += dt
        if v_prev > 0.0 >= v:
            frac = v_prev / (v_prev - v)
            a_max_list.append(a_prev + frac * (a - a_prev))
        if v_prev < 0.0 <= v:
            bounce_times.append(t); cycle += 1
        c = 0.5 * (v * v - F(a))
        if abs(c) > cmax:
            cmax = abs(c)
    return np.array(a_max_list), np.array(bounce_times), cmax


def drift_stats(a_max_list):
    a = np.asarray(a_max_list)
    if len(a) == 0:
        return dict(n=0)
    amax0 = a[0]
    return dict(
        n=len(a), first=float(a[0]), last=float(a[-1]),
        min=float(a.min()), max=float(a.max()),
        mean=float(a.mean()), std=float(a.std()),
        rel_peak_to_peak=float((a.max() - a.min()) / a.mean()),
        rel_drift_first_last=float(abs(a[-1] - a[0]) / a[0]),
    )


def main():
    rho_c = 0.41; k = 1.0; A = 4.8609  # from validate_single_cycle
    a_min = 1.89912
    N = 10000  # cycles

    F, force = make_radiation_funcs(A, rho_c, k)

    # --- choose dt by requiring tiny constraint over a short run ---
    print("# picking dt ...")
    for dt_try in (2e-2, 1e-2, 5e-3):
        am, bt, cm = run_yoshida(F, force, a_min, 0.0, dt_try, 20)
        print(f"#   dt={dt_try:g}: 20-cycle constraint_max={cm:.2e}, a_max spread={am.max()-am.min():.2e}")
    dt = 5e-3

    # --- 10^4-cycle Yoshida ---
    print(f"# running {N} cycles with Yoshida4, dt={dt} ...")
    t0 = time.time()
    am_y, bt_y, cm_y = run_yoshida(F, force, a_min, 0.0, dt, N)
    ty = time.time() - t0
    sy = drift_stats(am_y)
    print(f"# Yoshida done in {ty:.1f}s. cycles measured={sy['n']}")
    print(f"#   a_max first={sy['first']:.10g} last={sy['last']:.10g}")
    print(f"#   Delta a_max/a_max (peak-to-peak) = {sy['rel_peak_to_peak']:.3e}")
    print(f"#   Delta a_max/a_max (first->last)  = {sy['rel_drift_first_last']:.3e}")
    print(f"#   sigma(a_max)/a_max               = {sy['std']/sy['mean']:.3e}")
    print(f"#   constraint |H_sys| max           = {cm_y:.3e}")
    period_y = float(np.mean(np.diff(bt_y))) if len(bt_y) > 1 else float('nan')
    print(f"#   mean cycle period = {period_y:.6g} t_Pl ; total time ~ {bt_y[-1]:.4g} t_Pl")

    # --- RK4 for comparison (fewer cycles is enough to see secular drift) ---
    N_rk = 2000
    print(f"# running {N_rk} cycles with RK4, dt={dt} (to expose secular drift) ...")
    t0 = time.time()
    am_r, bt_r, cm_r = run_rk4(F, force, a_min, 1e-6, dt, N_rk)
    tr = time.time() - t0
    sr = drift_stats(am_r)
    print(f"# RK4 done in {tr:.1f}s. cycles measured={sr['n']}")
    print(f"#   a_max first={sr['first']:.10g} last={sr['last']:.10g}")
    print(f"#   Delta a_max/a_max (first->last)  = {sr['rel_drift_first_last']:.3e}")
    print(f"#   constraint |H_sys| max           = {cm_r:.3e}")

    # --- Monte-Carlo over priors (real sigma) ---
    # priors: rho_c in [0.35,0.45], A in +-10%,
    # plus we report how a_max actually responds.
    print("# Monte-Carlo over parameter priors ...")
    rng = np.random.default_rng(12345)
    M = 2000
    a_max_mc = []
    for _ in range(M):
        rc = rng.uniform(0.35, 0.45)
        Ai = A * rng.uniform(0.9, 1.1)
        m = Model(fluids=[Fluid(A=Ai, w=1.0 / 3.0)], k=1.0, rho_c=rc)
        tps = m.turning_points(a_lo=1e-3, a_hi=1e3, n_scan=40000)
        if len(tps) == 2:
            a_max_mc.append(float(tps[1]))
    a_max_mc = np.array(a_max_mc)
    mc = dict(n=len(a_max_mc), mean=float(a_max_mc.mean()), std=float(a_max_mc.std()),
              rel=float(a_max_mc.std() / a_max_mc.mean()),
              cycling_fraction=float(len(a_max_mc) / M))
    print(f"#   MC realizations that cycle: {mc['n']}/{M} ({100*mc['cycling_fraction']:.1f}%)")
    print(f"#   sigma(a_max)/a_max across priors = {mc['rel']:.3e}")

    # --- figure ---
    fig, axes = plt.subplots(1, 2, figsize=(11, 4))
    cyc_y = np.arange(1, len(am_y) + 1)
    cyc_r = np.arange(1, len(am_r) + 1)
    axes[0].plot(cyc_y, (am_y - am_y.mean()) / am_y.mean(), lw=0.6, label="Yoshida (symplectic)")
    axes[0].plot(cyc_r, (am_r - am_r[0]) / am_r[0], lw=0.8, c="C3", label="RK4 (non-symplectic)")
    axes[0].set_xlabel("cycle number"); axes[0].set_ylabel("$(a_{max}-\\bar a_{max})/\\bar a_{max}$")
    axes[0].set_title("Long-term $a_{max}$ stability"); axes[0].legend(fontsize=8)
    axes[1].hist(a_max_mc, bins=40, color="C0", alpha=0.85)
    axes[1].set_xlabel("$a_{max}$"); axes[1].set_ylabel("count")
    axes[1].set_title(f"Monte-Carlo over priors\n$\\sigma/\\bar a_{{max}}={mc['rel']:.2e}$ ({mc['n']}/{M} cycle)")
    fig.tight_layout()
    figpath = os.path.join(FIG, "stability_longrun.png")
    fig.savefig(figpath, dpi=140)
    print(f"# figure saved: {figpath}")

    out = dict(model=dict(rho_c=rho_c, k=k, radiation_A=A, a_min=a_min, dt=dt),
               yoshida=dict(cycles=sy['n'], **sy, constraint_max=cm_y,
                            mean_period_tPl=period_y, runtime_s=ty),
               rk4=dict(cycles=sr['n'], **sr, constraint_max=cm_r, runtime_s=tr),
               monte_carlo=mc)
    with open(os.path.join(RES, "stability_longrun.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/stability_longrun.json")


if __name__ == "__main__":
    main()
