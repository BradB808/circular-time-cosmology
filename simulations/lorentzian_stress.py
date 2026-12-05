"""
lorentzian_stress.py — Symbolic (sympy) computation of the renormalised stress-energy
tensor <T_mu_nu> for a massless, conformally coupled (xi = 1/6) scalar field on 4D
Minkowski spacetime (signature -,+,+,+) with a periodic identification, via the
method of images / automorphic field construction (Hiscock & Konkowski 1982 style).

State / renormalisation
-----------------------
The symmetrized (Hadamard) two-point function on the identified space is the image sum
over the Minkowski covering space,

    G1(x, x') = sum_n G1_Mink(x, x' + n * L * e),      e = identification direction,

with the massless Minkowski Hadamard function (principal value)

    G1_Mink(x, x') = (1 / (2 pi^2)) * 1 / ( |Dx_spatial|^2 - (Dt)^2 ).

Renormalisation = drop the n = 0 (pure Minkowski) term.  Every image separation is
non-null (|sigma| >= L^2/2 > 0), so each n != 0 term is smooth at coincidence and the
coincidence limit may be taken term by term; the n-sums reduce to zeta(2) = pi^2/6
(for <phi^2>) and zeta(4) = pi^4/90 (for <T_mu_nu>).

Point-split operator
--------------------
We use the conformally-improved classical stress tensor for a massless xi = 1/6 scalar
in flat space, in the form of Birrell & Davies (1982), eq. (4.36):

    T_mu_nu = (2/3) phi_,mu phi_,nu - (1/6) eta_mu_nu phi_,alpha phi^{,alpha}
              - (1/3) phi phi_;mu_nu + (1/12) eta_mu_nu phi Box phi .

Its point-split bi-tensor form (symmetrized over the two points, acting on
<{phi(x), phi(x')}> = G1) gives

    <T_mu_nu> = (1/2) lim_{x'->x} D_mu_nu [ sum_{n != 0} G1_Mink(x, x' + n L e) ],

    D_mu_nu = (2/3) * (1/2)(d_mu d'_nu + d_nu d'_mu)
              - (1/6) eta_mu_nu eta^{ab} d_a d'_b
              - (1/3) * (1/2)(d_mu d_nu + d'_mu d'_nu)
              + (1/12) eta_mu_nu (Box_x + Box_x'),

where d = partial/partial x, d' = partial/partial x'.  All of this is built explicitly
below in sympy; nothing is entered by hand except the operator definition itself.

Three cases are computed and two are known benchmarks:
  (a) timelike compactification t ~ t + T   (every point on a CTC)   -> the new result;
  (b) spatial circle z ~ z + a              -> must give the conformal-scalar Casimir
      tensor <T_mu_nu> = (pi^2 / (90 a^4)) diag(-1, 1, 1, -3);
  (c) Euclidean-time images with period beta (shift s_t = -i n beta, done symbolically)
      -> must give the thermal result rho = pi^2/(30 beta^4), p = rho/3.

If (b) or (c) failed, the operator would be wrong and (a) could not be trusted; the
script asserts both benchmarks.  A brute-force numerical image sum cross-checks the
00 component of case (a) at T = 1.

Run:  python lorentzian_stress.py
"""

import json

import sympy as sp

# ----------------------------------------------------------------------------
# coordinates, metric, image shift
# ----------------------------------------------------------------------------
t, x, y, z = sp.symbols("t x y z", real=True)
tp, xp, yp, zp = sp.symbols("t' x' y' z'", real=True)
X = [t, x, y, z]
Xp = [tp, xp, yp, zp]

# general (possibly complex, for the Euclidean trick) image shift s^mu
st, sx, sy, sz = sp.symbols("s_t s_x s_y s_z")
S = [st, sx, sy, sz]

eta = sp.diag(-1, 1, 1, 1)  # signature (-,+,+,+); eta^{mu nu} = eta_{mu nu}

# separation of x from the shifted image point x' + s
du = [X[i] - Xp[i] - S[i] for i in range(4)]

# ----------------------------------------------------------------------------
# 1. Minkowski Hadamard function of the separation u (principal value form)
#    G1(u) = (1/(2 pi^2)) / (ux^2 + uy^2 + uz^2 - ut^2)
# ----------------------------------------------------------------------------
G1_image = sp.Rational(1, 2) / sp.pi**2 / (du[1] ** 2 + du[2] ** 2 + du[3] ** 2 - du[0] ** 2)


def d(mu, expr):
    return sp.diff(expr, X[mu])


def dp(mu, expr):
    return sp.diff(expr, Xp[mu])


def box_x(expr):
    return sum(eta[a, a] * d(a, d(a, expr)) for a in range(4))


def box_xp(expr):
    return sum(eta[a, a] * dp(a, dp(a, expr)) for a in range(4))


def coincidence(expr):
    return sp.simplify(expr.subs(list(zip(Xp, X)), simultaneous=True))


# ----------------------------------------------------------------------------
# 2. point-split stress operator D_mu_nu (Birrell-Davies eq. 4.36 form, see header)
#    <T_mu_nu> per image = (1/2) * lim_{x'->x} D_mu_nu G1_image
# ----------------------------------------------------------------------------
def stress_tensor_per_image(F):
    """Return the 4x4 coincidence-limit tensor Theta_mu_nu(s) for one image term F."""
    theta = sp.zeros(4, 4)
    # eta^{ab} d_a d'_b F  (symmetric in a,b for our F, but write it faithfully)
    mixed_trace = sum(eta[a, a] * d(a, dp(a, F)) for a in range(4))
    boxes = box_x(F) + box_xp(F)
    for mu in range(4):
        for nu in range(mu, 4):
            expr = (
                sp.Rational(2, 3) * sp.Rational(1, 2) * (d(mu, dp(nu, F)) + d(nu, dp(mu, F)))
                - sp.Rational(1, 6) * eta[mu, nu] * mixed_trace
                - sp.Rational(1, 3) * sp.Rational(1, 2) * (d(mu, d(nu, F)) + dp(mu, dp(nu, F)))
                + sp.Rational(1, 12) * eta[mu, nu] * boxes
            )
            val = sp.Rational(1, 2) * coincidence(expr)  # the (1/2) from <T> = (1/2) D G1
            theta[mu, nu] = val
            theta[nu, mu] = val
    return theta


def trace(Tm):
    return sp.simplify(sum(eta[m, m] * Tm[m, m] for m in range(4)))


def fmt(Tm):
    return "diag(" + ", ".join(str(sp.nsimplify(Tm[i, i])) for i in range(4)) + ")   [order t,x,y,z; indices lowered]"


def main():
    print("# lorentzian_stress.py — image-sum <T_mu_nu>, massless conformal (xi=1/6) scalar")
    print("# metric signature (-,+,+,+); G1_Mink = (1/2pi^2)/(|Dx|^2 - Dt^2); renormalise by dropping n=0")
    print("# point-split operator: Birrell-Davies eq. 4.36 bi-tensor form (see module docstring)")

    # sanity: each image term solves the wave equation away from the light cone
    assert sp.simplify(box_x(G1_image)) == 0, "G1 image term is not harmonic — setup wrong"
    print("# check: Box_x G1_image = 0  (each image term solves the massless wave equation)  OK")

    # ---- 3. coincidence-limit tensor for ONE image with general shift s^mu ----
    theta = stress_tensor_per_image(G1_image)
    tr_general = trace(theta)
    assert tr_general == 0, f"general-shift trace nonzero: {tr_general}"
    print("# check: trace eta^{mu nu} Theta_mu_nu(s) = 0 for a GENERAL image shift s  OK")
    print("# per-image Theta_tt(s) =", sp.simplify(theta[0, 0]))

    # <phi^2> per image = (1/2) G1 at coincidence (uses zeta(2) in the sums below)
    phi2_image = sp.Rational(1, 2) * coincidence(G1_image)

    n = sp.symbols("n", integer=True, positive=True)
    results = {}

    # ---------------- case (a): timelike compactification t ~ t + T ----------------
    T = sp.symbols("T", positive=True)
    subs_a = {st: n * T, sx: 0, sy: 0, sz: 0}
    Ta = sp.zeros(4, 4)
    for mu in range(4):
        term = sp.simplify(theta[mu, mu].subs(subs_a))
        # image sum over n != 0; terms are even in n -> 2 * sum_{n>=1}
        Ta[mu, mu] = sp.simplify(2 * sp.summation(term, (n, 1, sp.oo)))
    phi2_a = sp.simplify(2 * sp.summation(phi2_image.subs(subs_a), (n, 1, sp.oo)))
    tr_a = trace(Ta)
    cons_a = [sp.simplify(sum(eta[m, m] * sp.diff(Ta[m, nu], X[m]) for m in range(4))) for nu in range(4)]
    print("#")
    print("# (a) TIMELIKE compactification t ~ t + T  (closed timelike curves through every point)")
    print("#     <phi^2>      =", phi2_a, "   [uses zeta(2) = pi^2/6]")
    print("#     <T_mu_nu>    =", fmt(Ta), "   [uses zeta(4) = pi^4/90]")
    print("#     rho = <T_tt> =", Ta[0, 0], ";  p =", Ta[1, 1], ";  p/rho =", sp.simplify(Ta[1, 1] / Ta[0, 0]))
    print("#     trace        =", tr_a, ";  d^mu <T_mu_nu> =", cons_a, " (constant, homogeneous state)")

    # ---------------- case (b): spatial circle z ~ z + a  (Casimir benchmark) -------
    a = sp.symbols("a", positive=True)
    subs_b = {st: 0, sx: 0, sy: 0, sz: n * a}
    Tb = sp.zeros(4, 4)
    for mu in range(4):
        Tb[mu, mu] = sp.simplify(2 * sp.summation(sp.simplify(theta[mu, mu].subs(subs_b)), (n, 1, sp.oo)))
    phi2_b = sp.simplify(2 * sp.summation(phi2_image.subs(subs_b), (n, 1, sp.oo)))
    tr_b = trace(Tb)
    cons_b = [sp.simplify(sum(eta[m, m] * sp.diff(Tb[m, nu], X[m]) for m in range(4))) for nu in range(4)]
    # known conformal-scalar Casimir tensor on a circle of circumference a:
    casimir_expected = [-sp.pi**2 / (90 * a**4), sp.pi**2 / (90 * a**4),
                        sp.pi**2 / (90 * a**4), -sp.pi**2 / (30 * a**4)]
    ok_b = all(sp.simplify(Tb[i, i] - casimir_expected[i]) == 0 for i in range(4))
    print("#")
    print("# (b) SPATIAL circle z ~ z + a  — BENCHMARK: conformal-scalar Casimir tensor")
    print("#     <phi^2>   =", phi2_b)
    print("#     <T_mu_nu> =", fmt(Tb))
    print("#     expected  = (pi^2/(90 a^4)) diag(-1, 1, 1, -3):", "PASS" if ok_b else "FAIL")
    print("#     trace     =", tr_b, ";  d^mu <T_mu_nu> =", cons_b)
    assert ok_b, "Casimir benchmark FAILED — operator form wrong, do not trust case (a)"

    # ---------------- case (c): Euclidean thermal, period beta -----------------------
    # images along IMAGINARY time: shift s_t = -i n beta (ut -> -i tau trick, symbolic)
    beta = sp.symbols("beta", positive=True)
    subs_c = {st: -sp.I * n * beta, sx: 0, sy: 0, sz: 0}
    Tc = sp.zeros(4, 4)
    for mu in range(4):
        term = sp.simplify(sp.expand(theta[mu, mu].subs(subs_c)))
        assert sp.im(term) == 0, f"thermal image term not real: {term}"
        Tc[mu, mu] = sp.simplify(2 * sp.summation(term, (n, 1, sp.oo)))
    phi2_c = sp.simplify(2 * sp.summation(sp.expand(phi2_image.subs(subs_c)), (n, 1, sp.oo)))
    tr_c = trace(Tc)
    cons_c = [sp.simplify(sum(eta[m, m] * sp.diff(Tc[m, nu], X[m]) for m in range(4))) for nu in range(4)]
    rho_c, p_c = Tc[0, 0], Tc[1, 1]
    ok_c = (sp.simplify(rho_c - sp.pi**2 / (30 * beta**4)) == 0
            and sp.simplify(p_c - rho_c / 3) == 0
            and sp.simplify(phi2_c - 1 / (12 * beta**2)) == 0)
    print("#")
    print("# (c) EUCLIDEAN THERMAL, period beta  — BENCHMARK: Stefan-Boltzmann")
    print("#     <phi^2>   =", phi2_c, "  (expected 1/(12 beta^2) = T^2/12)")
    print("#     <T_mu_nu> =", fmt(Tc))
    print("#     expected rho = pi^2/(30 beta^4), p = rho/3:", "PASS" if ok_c else "FAIL")
    print("#     trace     =", tr_c, ";  d^mu <T_mu_nu> =", cons_c)
    assert ok_c, "thermal benchmark FAILED — operator form wrong, do not trust case (a)"

    # ---------------- numeric brute-force cross-check of case (a), 00 component ------
    theta00_fn = sp.lambdify((st, sx, sy, sz), theta[0, 0], "math")
    Tval = 1.0
    N = 20000
    brute = 2.0 * sum(theta00_fn(k * Tval, 0.0, 0.0, 0.0) for k in range(1, N + 1))
    closed = float(Ta[0, 0].subs(T, Tval))
    rel = abs(brute - closed) / abs(closed)
    print("#")
    print(f"# numeric cross-check, case (a) 00 component at T=1, brute-force image sum (N={N}):")
    print(f"#     sum_(n!=0) Theta_tt = {brute:.12f}")
    print(f"#     closed form pi^2/30 = {closed:.12f}")
    print(f"#     relative difference = {rel:.3e}   ({'PASS' if rel < 1e-9 else 'FAIL'} at 6+ digits)")
    assert rel < 1e-6

    print("#")
    print("# CONCLUSION: with both benchmarks (b), (c) passing, the timelike identification")
    print("# t ~ t+T gives a FINITE, constant, traceless, conserved stress tensor")
    print("#   <T_mu_nu> = diag(pi^2/(30 T^4), pi^2/(90 T^4), pi^2/(90 T^4), pi^2/(90 T^4)),")
    print("# i.e. identical in form to a thermal bath at temperature 1/T (only even powers")
    print("# of the image separation enter, so the timelike sign drops out of <T_mu_nu>,")
    print("# though it flips the sign of <phi^2> = -1/(12 T^2)). No divergence: there is no")
    print("# compactly generated Cauchy horizon, consistent with Hiscock-Konkowski and the")
    print("# horizon-free conjecture.")

    summary = {
        "timelike_T_mu_nu": [str(Ta[i, i]) for i in range(4)],
        "timelike_phi2": str(phi2_a),
        "casimir_T_mu_nu": [str(Tb[i, i]) for i in range(4)],
        "thermal_T_mu_nu": [str(Tc[i, i]) for i in range(4)],
        "thermal_phi2": str(phi2_c),
        "benchmarks_passed": bool(ok_b and ok_c),
        "traces": [str(tr_a), str(tr_b), str(tr_c)],
        "numeric_check_00_T1": {"brute_force": brute, "closed_form": closed, "rel_diff": rel},
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
