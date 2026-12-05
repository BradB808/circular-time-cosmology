"""Verify the Brown-Cassidy/Bunch-Davies conformally-flat stress tensor formula
as printed in arXiv:2308.11040 (Anderson et al.), MTW conventions:
signature (-,+,+,+), R^r_smn = d_m Gamma^r_ns - d_n Gamma^r_ms + ...,
R_mn = R^r_mrn  (MTW '+++').

Checks, for a spatially flat FRW metric ds^2 = -dt^2 + a(t)^2 dx^2:
 1. (1)H_ab covariant expression  -2 g Box R + 2 nabla nabla R - 2 R R_ab + (1/2) g R^2
    -> compare tt and trace components with the printed component formulas (k=0).
 2. (3)H_ab = -R_a^c R_cb + (2/3) R R_ab + (1/2) g R_cd R^cd - (1/4) g R^2
    -> tt component and trace.
 3. Conservation of T_ab = -(1/6)(1)H_ab + (3)H_ab.
 4. Trace of (1/2880 pi^2)[-(1/6)(1)H + (3)H] vs the anomaly
    (1/2880 pi^2)(Riem^2 - Ric^2 + Box R) with Box R in the SAME MTW
    (-,+,+,+) conventions, for the conformally flat metric.  (Ford/B&D
    quote -(Riem^2 - Ric^2 - Box R) with the (+,-,-,-) Box, which flips
    the sign of the Box R term relative to MTW machinery.)
 5. de Sitter check: (1)H = 0, rho = H^4/(960 pi^2).
"""
import sympy as sp

t, x, y, z = sp.symbols('t x y z')
a = sp.Function('a', positive=True)(t)
coords = [t, x, y, z]
n = 4

g = sp.diag(-1, a**2, a**2, a**2)
ginv = g.inv()

def christoffel(g, ginv, coords):
    n = len(coords)
    G = [[[0]*n for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for m in range(n):
            for nu in range(n):
                s = 0
                for s_ in range(n):
                    s += ginv[r, s_]*(sp.diff(g[s_, m], coords[nu]) + sp.diff(g[s_, nu], coords[m]) - sp.diff(g[m, nu], coords[s_]))
                G[r][m][nu] = sp.simplify(s/2)
    return G

Gam = christoffel(g, ginv, coords)

# Riemann R^r_{s m n} = d_m Gam^r_{n s} - d_n Gam^r_{m s} + Gam^r_{m l} Gam^l_{n s} - Gam^r_{n l} Gam^l_{m s}
def riemann(Gam, coords):
    n = len(coords)
    R = [[[[0]*n for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for s in range(n):
            for m in range(n):
                for nu in range(n):
                    expr = sp.diff(Gam[r][nu][s], coords[m]) - sp.diff(Gam[r][m][s], coords[nu])
                    for l in range(n):
                        expr += Gam[r][m][l]*Gam[l][nu][s] - Gam[r][nu][l]*Gam[l][m][s]
                    R[r][s][m][nu] = sp.simplify(expr)
    return R

Riem = riemann(Gam, coords)
Ric = sp.zeros(n)
for m in range(n):
    for nu in range(n):
        Ric[m, nu] = sp.simplify(sum(Riem[r][m][r][nu] for r in range(n)))
Rs = sp.simplify(sum(ginv[m, nu]*Ric[m, nu] for m in range(n) for nu in range(n)))
print("Ricci scalar R =", sp.simplify(Rs))

# covariant derivative of a scalar twice: nabla_m nabla_n f
def cov2_scalar(f):
    out = sp.zeros(n)
    for m in range(n):
        for nu in range(n):
            expr = sp.diff(f, coords[m], coords[nu])
            for l in range(n):
                expr -= Gam[l][m][nu]*sp.diff(f, coords[l])
            out[m, nu] = sp.simplify(expr)
    return out

ddR = cov2_scalar(Rs)
BoxR = sp.simplify(sum(ginv[m, nu]*ddR[m, nu] for m in range(n) for nu in range(n)))

# (1)H_ab per Anderson et al. (eq. H1-def)
H1 = sp.zeros(n)
for m in range(n):
    for nu in range(n):
        H1[m, nu] = sp.simplify(-2*g[m, nu]*BoxR + 2*ddR[m, nu] - 2*Rs*Ric[m, nu] + sp.Rational(1, 2)*g[m, nu]*Rs**2)

# (3)H_ab per Anderson et al. (eq. H3-def)
RicUp = sp.simplify(ginv*Ric)  # R^a_b  (first index up): RicUp[a,b] = g^{ac} R_{cb}
RicSq = sp.simplify(sum(RicUp[c, d]*RicUp[d, c] for c in range(n) for d in range(n)))  # R_cd R^cd
H3 = sp.zeros(n)
for m in range(n):
    for nu in range(n):
        RaRb = sum(RicUp[c, nu]*Ric[m, c] for c in range(n))  # R_a^c R_cb with a=m,b=nu
        H3[m, nu] = sp.simplify(-RaRb + sp.Rational(2, 3)*Rs*Ric[m, nu] + sp.Rational(1, 2)*g[m, nu]*RicSq - sp.Rational(1, 4)*g[m, nu]*Rs**2)

ad = sp.diff(a, t); add = sp.diff(a, t, 2); a3 = sp.diff(a, t, 3); a4d = sp.diff(a, t, 4)
# Printed component formulas (k=0):
H1tt_paper = sp.simplify(-36*a3*ad/a**2 + 18*add**2/a**2 - 36*add*ad**2/a**3 + 54*ad**4/a**4)
H3tt_paper = sp.simplify(3*ad**4/a**4)
H1tr_paper = sp.simplify(36*a4d/a + 108*a3*ad/a**2 + 36*add**2/a**2 - 180*add*ad**2/a**3)
H3tr_paper = sp.simplify(-12*add*ad**2/a**3)

print("H1_tt match:", sp.simplify(H1[0, 0] - H1tt_paper) == 0)
print("H3_tt match:", sp.simplify(H3[0, 0] - H3tt_paper) == 0)
H1tr = sp.simplify(sum(ginv[m, nu]*H1[m, nu] for m in range(n) for nu in range(n)))
H3tr = sp.simplify(sum(ginv[m, nu]*H3[m, nu] for m in range(n) for nu in range(n)))
print("H1 trace match:", sp.simplify(H1tr - H1tr_paper) == 0)
print("H3 trace match:", sp.simplify(H3tr - H3tr_paper) == 0)
print("H1 trace = -6 BoxR ?", sp.simplify(H1tr + 6*BoxR) == 0)

# T_ab = -(1/6) H1 + H3 ; check conservation nabla^a T_ab = 0
T = sp.zeros(n)
for m in range(n):
    for nu in range(n):
        T[m, nu] = sp.simplify(-sp.Rational(1, 6)*H1[m, nu] + H3[m, nu])

def div_tensor(T):
    # nabla^a T_ab = g^{ac} nabla_c T_ab
    out = []
    for b in range(n):
        expr = 0
        for aidx in range(n):
            for c in range(n):
                d = sp.diff(T[aidx, b], coords[c])
                for l in range(n):
                    d -= Gam[l][c][aidx]*T[l, b] + Gam[l][c][b]*T[aidx, l]
                expr += ginv[aidx, c]*d
        out.append(sp.simplify(expr))
    return out

print("div T:", div_tensor(T))

# trace of T
Ttr = sp.simplify(-sp.Rational(1, 6)*H1tr + H3tr)
# curvature invariants: R_abcd fully lowered
RiemDD = [[[[sp.simplify(sum(g[aa, r]*Riem[r][b][c][d] for r in range(n))) for d in range(n)] for c in range(n)] for b in range(n)] for aa in range(n)]
Riem2 = 0
for aa in range(n):
    for b in range(n):
        for c in range(n):
            for d in range(n):
                Rup = sum(ginv[aa, a2]*ginv[b, b2]*ginv[c, c2]*ginv[d, d2]*RiemDD[a2][b2][c2][d2] for a2 in range(n) for b2 in range(n) for c2 in range(n) for d2 in range(n))
                Riem2 += RiemDD[aa][b][c][d]*Rup
Riem2 = sp.simplify(Riem2)
Ric2 = RicSq
print("Trace of [-(1/6)H1 + H3] =", sp.simplify(Ttr))
anomaly_mtw = sp.simplify(Riem2 - Ric2 + BoxR)
print("Riem^2 - Ric^2 + BoxR (MTW box) =", anomaly_mtw)
trace_residual = sp.simplify(Ttr - anomaly_mtw)
print("Trace - (Riem^2 - Ric^2 + BoxR) =", trace_residual)
assert trace_residual == 0, "trace anomaly check FAILED"
print("Trace anomaly check (MTW conventions): PASS")

# de Sitter: a = exp(H t)
H0 = sp.symbols('H0', positive=True)
subs_dS = {a: sp.exp(H0*t)}
T_dS_tt = sp.simplify(T[0, 0].subs(a, sp.exp(H0*t)).doit())
print("de Sitter T_tt (times 2880 pi^2 factor omitted):", T_dS_tt)
