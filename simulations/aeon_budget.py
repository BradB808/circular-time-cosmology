"""
aeon_budget.py -- the numbers behind the stretch law, entropy by dilution, the images of leftover
matter, the catalogue of internal noise sources, and what an aeon whose matter turns into radiation
hands on.

Background: Planck 2018 as in statistical_loop.py (radiation = photons + N_eff = 3.046 massless
neutrinos). Constants SI (CODATA 2018). Every number printed is stored in results/aeon_budget.json.

(1) Stretch law lambda^4 = m_Sigma / m_bang (m = rho a^4, the radiation constant).
    - Standard-Model thresholds alone (g* = g*s = 106.75 at the bang, entropy conserved):
      m_today/m_bang = g* g*s^(-4/3) today over the same at the bang.
    - Conversion of all of today's matter into radiation at scale factor a_e, energy conserved:
      m_Sigma = m_today (1 + a_e Omega_m/Omega_r); the floor a_e = 1 with and without the thresholds.
    - Late emitters: ln a_e = H_Lambda t for light emitted at time t (Lambda era); Hawking evaporation
      times from Page (Phys. Rev. D 13, 198, 1976): total power 2e-4 hbar c^6/(G^2 M^2) into massless
      neutrinos (81%), photons (17%) and gravitons (2%) for M >> 1e17 g, so t_ev = M^3 G^2/(3 P0 hbar c^4)
      with P0 = 2e-4 x share; quoted with the photon + graviton share (19%), since neutrino masses
      suppress neutrino emission from large holes, and with all three shares for comparison.
(2) Entropy. Photon and neutrino entropy densities today; radiation entropy of today's observable
    universe (comoving radius eta_0); the Egan-Lineweaver black-hole entropy (3.1 +3.0/-1.7 e104 k in
    3.65e80 m^3, an input) against the radiation entropy in the same volume; the second-law floor
    lambda^3 >= S_Sigma/S_bang; the energy that floor needs and the conversion epoch that supplies it;
    the Gibbons-Hawking entropy; the bounce scale factor and temperature with g* = 106.75; how many
    aeons back today's observable universe and the pivot wavelength were below a Planck length at the
    bounce, for several lambda.
(3) Images under Tod's continuation R_hat = -c^-2 / R_check of the conformal Friedmann equation. A
    term K R_hat^j becomes (-1)^j K c^(4-2j) R_check^(4-j): exponent n -> 4 - n (w' = -2/3 - w) and a
    sign flip for odd j (dust). With c^4 = Lambda/m_Sigma and the stretch lambda (R_check = lambda a'),
    dust Omega_left that survives to Sigma appears today in the new aeon with
    rho_image/rho_Lambda = -(Omega_left/Omega_L) (Omega_L/Omega_r)^(1/2) (m_today/m_Sigma)^(1/2) / lambda,
    which is -39.7 for all of today's matter at lambda = 1 and reduces to -39.7 f lambda^-3 when a
    fraction f survives, the rest converts and m_bang = m_today (no thresholds).
    Also: the dark-energy density the next aeon would need if all matter survived (lambda = 1), the
    vanishing exponent p = 2/|1+3w| of the conformal factor for constant w, and the suppression
    exp(-(4-n)N) of an image by N e-folds of inflation.
(2b) The causal past of our last-scattering sphere in the previous aeon: two antipodal points share a
    causal past there from conformal time eta_inf - (chi_* - eta_*)/lambda on (statistical_loop.py has
    lambda = 1), with the redshift of that epoch in the previous aeon.
(4) Internal noise sources at the CMB pivot (k = 0.05/Mpc): the radiation-era conformal vacuum
    2k^4/(pi^2 M^2 omega^2) (omega = H0 sqrt(Omega_r)); de Sitter gravitons 2 H_L^2/(pi^2 M^2);
    the largest Planck-local seam noise (k dtau)^3; the earlier dimensional figure c2 (k dtau)^2;
    shot noise (lambda k)^3/(32 pi^2 n_eff) of carriers converted to radiation; the e-folds of
    amplification a bootstrap from the graviton level would need, ln(A_s/N0)/(1 - n_s); the most a
    dilating chain may inherit per lap, lambda^((1 - n_s)/2) in amplitude; the mass a light field in
    the late de Sitter era needs for the observed tilt, n_s - 1 = 3 - 2 nu, nu^2 = 9/4 - m^2/H_L^2.
(5) Conversion with energy conserved (sudden, on the matter's proper-time slice at a_e): the radiation
    born from dust carries the comoving curvature plus a quarter of the density contrast,
    zeta_e = T_m(k) [1 + k^2 D(a_e)/(10 Omega_m H0^2)] zeta, and free-streams to Sigma:
    T_zeta = zeta_e j0(k Delta_e) - (theta/k) j1(k Delta_e) (post-decay potentials dropped). The
    next aeon's mode k' is the parent's lambda k'. Also the nonlinear scale at a_e, the inherited rms,
    and a constant decay rate Gamma (radiation term clean only for Gamma > H_Lambda), with the
    Poulin-Serpico-Lesgourgues bound f Gamma < 6.3e-3 /Gyr (15.9e-3 in a second combination) as input.

Run:  ../.venv/bin/python aeon_budget.py        Writes results/aeon_budget.json
"""
import json
import os

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import CubicSpline
from scipy.special import spherical_jn

import statistical_loop as SL

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
os.makedirs(RES, exist_ok=True)

# ---------------- constants (SI) and background
c, hbar, G, kB = SL.c_SI, SL.hbar, SL.G, SL.kB
Mpc = SL.Mpc
yr = 365.25 * 86400.0
Msun = 1.98841e30
Gyr = 1e9 * yr
lP = np.sqrt(hbar * G / c**3)
rho_Pl = c**7 / (hbar * G**2)                    # Planck energy density, J/m^3
T_Pl = np.sqrt(hbar * c**5 / G) / kB             # K
Om, Or, OL, Og = SL.Om_m, SL.Om_r, SL.Om_L, SL.Om_g
H0 = 1.0 / SL.DH                                 # 1/Mpc
HL = H0 * np.sqrt(OL)
As = np.exp(SL.lnAs) * 1e-10
ns = SL.n_s
kpiv = 0.05
M_red_inv_Mpc = np.sqrt(hbar * c / (8 * np.pi * G)) * c**2 / (hbar * c) * Mpc   # reduced Planck mass in 1/Mpc
omega_rad = H0 * np.sqrt(Or)                     # da/dtau in the radiation era (a = 1 today), 1/Mpc
DTAU = SL.DTAU_SEAM; C2 = SL.C2_SEAM
EHP = SL.eh_parameters()


def T_eh(k):
    return SL.T_eh_full(np.atleast_1d(np.asarray(k, float)), EHP)


def growth():
    def rhs(x, y):
        a = np.exp(x); E2 = Om / a**3 + OL
        dlnE = (-3 * Om / a**3) / (2 * E2)
        return [y[1], -(2 + dlnE) * y[1] + 1.5 * (Om / a**3) / E2 * y[0]]
    xs = np.linspace(np.log(1e-4), np.log(1e7), 8001)
    s = solve_ivp(rhs, [xs[0], xs[-1]], [1e-4, 1e-4], t_eval=xs, rtol=1e-11, atol=1e-16, method="DOP853")
    return CubicSpline(xs, s.y[0]), CubicSpline(xs, s.y[1] / s.y[0])


D_of_lna, f_of_lna = growth()


def gstar_today(Neff=SL.Neff):
    gs = 2.0 + (7.0 / 8.0) * 2.0 * Neff * (4.0 / 11.0)
    g = 2.0 + (7.0 / 8.0) * 2.0 * Neff * (4.0 / 11.0)**(4.0 / 3.0)
    return g, gs


def section_stretch():
    g, gs = gstar_today()
    gb = 106.75
    fac = (g * gs**(-4.0 / 3.0)) / (gb * gb**(-4.0 / 3.0))
    mu = Om / Or
    conv = {}
    for a_e in (1.0, 10.0, 100.0, 1e4):
        m = 1.0 + mu * a_e
        conv["%g" % a_e] = dict(m_Sigma_over_m_today=m, lam_no_thresholds=m**0.25, lam_with_thresholds=(m * fac)**0.25)
    late = {}
    HLs = HL * c / Mpc                                            # H_Lambda in 1/s
    def ln_a_of_t(t_s):                                           # flat matter + Lambda (radiation negligible late)
        x = 1.5 * HLs * t_s
        return (1.0 / 3.0) * np.log(Om / OL) + (2.0 / 3.0) * (x + np.log1p(-np.exp(-2 * x)) - np.log(2.0))
    for name, t_yr in (("t_1e12_yr", 1e12), ("t_1e13_yr", 1e13)):
        late[name] = dict(ln_a_e=float(ln_a_of_t(t_yr * yr)), H_Lambda_t=HLs * t_yr * yr)
    hawk = {}
    for M in (1.0, 1e6, 1e9):
        Mkg = M * Msun
        row = {}
        for name, share in (("photons_gravitons", 0.19), ("all_massless", 1.0)):
            t_ev = Mkg**3 * G**2 / (3.0 * 2e-4 * share * hbar * c**4)
            row[name] = dict(t_ev_yr=t_ev / yr, ln_a_e=HL * c / Mpc * t_ev)
        hawk["%g_Msun" % M] = row
    # decay of all dark matter at a constant rate Gamma = H_Lambda: fraction decayed since recombination
    t0 = quad(lambda a: 1.0 / (a * H0 * np.sqrt(Or / a**4 + Om / a**3 + OL)), 0.0, 1.0)[0] * Mpc / c       # s
    trec = quad(lambda a: 1.0 / (a * H0 * np.sqrt(Or / a**4 + Om / a**3 + OL)), 0.0, 1.0 / 1090.0)[0] * Mpc / c
    decayed_since_rec = 1.0 - np.exp(-HLs * (t0 - trec))
    out = dict(Omega_m_over_Omega_r=mu, one_plus_ratio=1 + mu, lam_floor_conversion=(1 + mu)**0.25,
               age_Gyr=t0 / Gyr, fraction_decayed_since_recombination_Gamma_eq_HL=float(decayed_since_rec),
               g_today=g, gs_today=gs, g_bang=gb, m_today_over_m_bang_thresholds=fac, lam_thresholds_only=fac**0.25,
               m_floor_with_thresholds=(1 + mu) * fac, lam_floor_with_thresholds=((1 + mu) * fac)**0.25,
               lam3_floor_with_thresholds=((1 + mu) * fac)**0.75,
               conversion_at_a_e=conv, late_light=late, hawking=hawk,
               one_over_H_Lambda_Gyr=1.0 / (HL * c / Mpc) / Gyr)
    print("(1) Omega_m/Omega_r = %.1f; floor lambda = %.4f; SM thresholds m_today/m_bang = %.4f (lambda %.4f);"
          " with thresholds lambda >= %.3f (lambda^3 = %.0f)" % (mu, (1 + mu)**0.25, fac, fac**0.25,
                                                                 ((1 + mu) * fac)**0.25, ((1 + mu) * fac)**0.75))
    print("    conversion at a_e:", {k: round(v["lam_no_thresholds"], 2) for k, v in conv.items()},
          "; light emitted at 1e12 yr: ln a_e = %.2f; age %.2f Gyr; Gamma = H_L decays %.3f of the dark matter since recombination"
          % (late["t_1e12_yr"]["ln_a_e"], t0 / Gyr, decayed_since_rec))
    print("    Hawking (photons+gravitons) t_ev, ln a_e:", {k: ("%.2e yr" % v["photons_gravitons"]["t_ev_yr"], "%.2e" % v["photons_gravitons"]["ln_a_e"]) for k, v in hawk.items()},
          "; all massless:", {k: "%.2e yr" % v["all_massless"]["t_ev_yr"] for k, v in hawk.items()}, " 1/H_L = %.2f Gyr" % out["one_over_H_Lambda_Gyr"])
    return out


def section_entropy(stretch):
    Tc = SL.T_cmb
    s_gamma = (4 * np.pi**2 / 45) * kB * (kB * Tc / (hbar * c))**3 / kB       # in units of k_B per m^3
    s_nu = SL.Neff * (7.0 / 8.0) * (4.0 / 11.0) * s_gamma
    s_rad = s_gamma + s_nu
    eta0 = SL.background()["eta_0_Mpc"]
    V_obs = 4 * np.pi / 3 * (eta0 * Mpc)**3
    S_rad = s_rad * V_obs
    EL = dict(S=3.1e104, S_lo=3.1e104 - 1.7e104, S_hi=3.1e104 + 3.0e104, V=3.65e80)
    ratio = (EL["S"] / EL["V"]) / s_rad
    ratio_lo = (EL["S_lo"] / EL["V"]) / s_rad
    ratio_hi = (EL["S_hi"] / EL["V"]) / s_rad
    lam_SL = ratio**(1 / 3)
    m_need = ratio**(4 / 3)
    a_e_need = m_need / (stretch["m_today_over_m_bang_thresholds"] * (Om / Or))
    rho_r0 = Or * 3 * (SL.H0_SI)**2 * c**2 / (8 * np.pi * G)              # J/m^3
    rho_c = 0.41 * rho_Pl
    aB_nog = (rho_r0 / rho_c)**0.25
    aB = (rho_r0 / (stretch["m_today_over_m_bang_thresholds"] * rho_c))**0.25
    T_B = (30 * rho_c / (np.pi**2 * 106.75))**0.25 / ((kB)**1) * (hbar * c)**0.75 / (hbar * c)**0.75
    # temperature from rho = (pi^2/30) g (kT)^4/(hbar c)^3
    kT_B = (30 * rho_c * (hbar * c)**3 / (np.pi**2 * 106.75))**0.25
    T_B = kT_B / kB
    R_obs_B = aB * eta0 * Mpc
    piv_B = aB * (2 * np.pi / kpiv) * Mpc
    S_GH = np.pi * c**5 / (G * hbar * (HL * c / Mpc)**2)                  # k_B units
    back = {}
    for lam in (stretch["lam_floor_conversion"], stretch["lam_floor_with_thresholds"], lam_SL):
        back["%.4g" % lam] = dict(observable_universe=float(np.log(R_obs_B / lP) / np.log(lam)),
                                  pivot_wavelength=float(np.log(piv_B / lP) / np.log(lam)),
                                  one_unit_of_entropy=float(np.log(S_rad) / (3 * np.log(lam))))
    out = dict(s_gamma_per_m3=s_gamma, s_nu_per_m3=s_nu, eta0_Mpc=eta0, S_rad_observable=S_rad,
               EL_S=EL["S"], EL_V_m3=EL["V"], S_BH_over_S_rad=ratio, S_BH_over_S_rad_range=[ratio_lo, ratio_hi],
               lam_second_law=lam_SL, lam_second_law_range=[ratio_lo**(1 / 3), ratio_hi**(1 / 3)],
               m_Sigma_over_m_bang_needed=m_need, a_e_needed=a_e_need, efolds_needed=float(np.log(a_e_need)),
               time_needed_Gyr=float(np.log(a_e_need) * stretch["one_over_H_Lambda_Gyr"]),
               S_Gibbons_Hawking=S_GH, rho_Lambda_over_rho_Planck=OL * 3 * SL.H0_SI**2 * c**2 / (8 * np.pi * G) / rho_Pl,
               a_B_without_thresholds=aB_nog, a_B=aB, T_B_over_T_Pl=T_B / T_Pl,
               R_observable_at_bounce_m=R_obs_B, R_observable_at_bounce_lP=R_obs_B / lP,
               pivot_wavelength_at_bounce_m=piv_B, pivot_wavelength_at_bounce_lP=piv_B / lP,
               aeons_back=back)
    print("(2) s_gamma = %.4e, s_nu = %.4e k/m^3; S_rad(observable) = %.4e k" % (s_gamma, s_nu, S_rad))
    print("    S_BH/S_rad = %.3e (%.2e..%.2e); second-law floor lambda >= %.4g (%.3g..%.3g); m ratio >= %.3e;"
          " a_e >= %.3e (%.1f e-folds, %.0f Gyr)" % (ratio, ratio_lo, ratio_hi, lam_SL, ratio_lo**(1 / 3), ratio_hi**(1 / 3),
                                                      m_need, a_e_need, np.log(a_e_need), out["time_needed_Gyr"]))
    print("    S_GH = %.3e; a_B = %.3e (no thresholds %.3e); T_B = %.3f T_Pl; R_obs(bounce) = %.3e m = %.3e l_P"
          % (S_GH, aB, aB_nog, T_B / T_Pl, R_obs_B, R_obs_B / lP))
    print("    aeons back:", {k: {kk: round(vv, 1) for kk, vv in v.items()} for k, v in back.items()})
    return out


def section_causal(stretch):
    bg = SL.background()
    eta_inf, eta_s, chi_s = bg["eta_inf_Mpc"], bg["eta_star_Mpc"], bg["chi_star_Mpc"]
    from scipy.optimize import brentq
    out = {}
    for name, lam in (("1", 1.0), ("photons_only_thresholds", 1.1114), ("one_massless_nu", 1.1705),
                      ("three_massless_nu", 1.2675), ("conversion_with_thresholds", stretch["lam_floor_with_thresholds"])):
        eta_ov = eta_inf - (chi_s - eta_s) / lam
        if eta_ov < bg["eta_0_Mpc"]:
            a_ov = brentq(lambda a: SL.eta_of_a(a) - eta_ov, 1e-6, 1.0, xtol=1e-14)
            z = 1 / a_ov - 1
        else:
            z = None
        out[name] = dict(lam=lam, eta_overlap_Mpc=eta_ov, z_overlap=z)
    print("(2b) causal overlap epoch in the previous aeon:", {k: (round(v["eta_overlap_Mpc"]), None if v["z_overlap"] is None else round(v["z_overlap"], 2)) for k, v in out.items()})
    return out


def section_images(stretch):
    pref = np.sqrt(OL / Or)
    eps_dust = Om / OL
    m_nu = 0.06
    Om_nu1 = m_nu / (93.14 * SL.h**2)
    F = {}
    for n in (0.0, 2.0, 3.0, 4.0, 6.0):
        F["%g" % n] = dict(magnitude=(OL / Or)**((n - 2) / 2), sign=int((-1)**int(n)))
    dust_img = -eps_dust * pref
    OL_needed = (1 - Om - Or) / (1 + dust_img)                  # Tod's continuation (negative image)
    OL_needed_reflection = (1 - Om - Or) / (1 - dust_img)        # reflection gauge (positive image)
    Ox_reflection = -dust_img * OL_needed_reflection
    def image(f_left, mS_over_mtoday, lam):
        return -(f_left * Om / OL) * pref * mS_over_mtoday**-0.5 / lam
    fac = stretch["m_today_over_m_bang_thresholds"]
    dil = {}
    for f_left in (1.0, 0.1, 0.01):
        mS = 1.0 + (1.0 - f_left) * Om / Or                       # conversion of the rest at a_e = 1
        lam_no = mS**0.25                                         # m_bang = m_today
        lam_th = (mS * fac)**0.25                                 # m_bang = m_today / 2.58
        dil["f_left_%g" % f_left] = dict(m_Sigma_over_m_today=mS, lam_no_thresholds=lam_no,
                                         image_no_thresholds=image(f_left, mS, lam_no),
                                         check_f_lam_minus3=-39.7 * f_left * lam_no**-3 if f_left < 1 else None,
                                         lam_with_thresholds=lam_th, image_with_thresholds=image(f_left, mS, lam_th))
    dil["one_006eV_neutrino_lambda_1"] = -(Om_nu1 / OL) * pref
    pw = {}
    for w in (-0.9, -0.95, -1.0, -1.05):
        pw["%g" % w] = dict(p=2.0 / abs(1 + 3 * w), w_image=-2.0 / 3.0 - w)
    infl = {}
    for n, nm in ((3.0, "dust"), (2.0, "curvature"), (6.0, "kination")):
        infl[nm] = dict(n=n, factor_N60=float(np.exp(-(4 - n) * 60)))
    out = dict(dust_image_coefficient=dust_img, sqrt_OL_over_Or=pref, eps_dust=eps_dust,
               Omega_Lambda_needed_if_all_dust_survives=OL_needed,
               reflection_gauge=dict(Omega_Lambda_needed=OL_needed_reflection, Omega_image=Ox_reflection),
               Omega_nu_one_006eV=Om_nu1,
               F=F, with_stretch=dil, conformal_factor_exponent=pw, inflation_suppression=infl)
    print("(3) dust image today = %.2f rho_Lambda (lambda = 1, Tod's sign); flat next aeon would need Omega_L = %.4f;"
          " reflection gauge: Omega_L = %.4f with Omega_image = %.3f" % (dust_img, OL_needed, OL_needed_reflection, Ox_reflection))
    print("    images (rest converted at a_e=1):", {k: ("%.3g" % v["image_no_thresholds"], "%.3g" % v["image_with_thresholds"]) for k, v in dil.items() if isinstance(v, dict)},
          "; one 0.06 eV neutrino at lambda=1: %.3g" % dil["one_006eV_neutrino_lambda_1"])
    print("    p(w):", {k: round(v["p"], 4) for k, v in pw.items()}, " w=-0.9 image w' =", round(-2 / 3 + 0.9, 4))
    return out


def section_noise(stretch):
    M = M_red_inv_Mpc
    k = kpiv
    vac = 2 * k**4 / (np.pi**2 * M**2 * omega_rad**2)
    grav = 2 * HL**2 / (np.pi**2 * M**2)
    local = (k * DTAU)**3
    paper = C2 * (k * DTAU)**2
    lam = stretch["lam_floor_conversion"]
    s_gamma = (4 * np.pi**2 / 45) * (kB * SL.T_cmb / (hbar * c))**3 * Mpc**3       # per Mpc^3
    carriers = {"CMB_photons_thermal": 3 * s_gamma / 16, "baryons": 2.51e-1 * Mpc**3,
                "supermassive_black_holes_assumed_1e-2": 1e-2}
    shot = {}
    for nm, n in carriers.items():
        N = (lam * k)**3 / (32 * np.pi**2 * n)
        lam_As = (32 * np.pi**2 * n * As)**(1 / 3) / k
        shot[nm] = dict(n_per_Mpc3=n, N_at_pivot=N, lam_giving_As=lam_As)
    boot = np.log(As / grav) / (1 - ns)
    nu = (3.0 - (ns - 1.0)) / 2.0                       # light field in exact de Sitter: n_s - 1 = 3 - 2 nu
    m2_light = 9.0 / 4.0 - nu**2                         # nu^2 = 9/4 - m^2/H^2
    inherit = {"%.4g" % L: L**((1 - ns) / 2) for L in (lam, stretch["lam_floor_with_thresholds"], 100.0, 1e4)}
    out = dict(M_reduced_per_Mpc=M, H_Lambda_per_Mpc=HL, H_Lambda_over_M=HL / M, omega_rad_per_Mpc=omega_rad,
               conformal_vacuum_pivot=vac, conformal_vacuum_shortfall=As / vac,
               conformal_vacuum_equals_As_at_k=(As * np.pi**2 * M**2 * omega_rad**2 / 2)**0.25,
               de_sitter_gravitons=grav, graviton_shortfall=As / grav, planck_local_max_pivot=local,
               planck_local_shortfall=As / local, earlier_dimensional_figure=paper, shot_noise_at_lam_floor=shot,
               bootstrap_efolds_needed=boot, max_inherited_amplitude_per_lap=inherit, A_s=As, n_s=ns,
               light_field_m2_over_HL2_for_tilt=m2_light)
    print("(4) conformal vacuum %.3e (short %.1e, equals A_s at k = %.2e/Mpc); gravitons %.3e (short %.1e);"
          " Planck-local %.2e; earlier figure %.2e" % (vac, As / vac, out["conformal_vacuum_equals_As_at_k"], grav, As / grav, local, paper))
    print("    shot noise at lambda = %.3f:" % lam, {k: "%.2e" % v["N_at_pivot"] for k, v in shot.items()},
          " bootstrap e-folds %.0f; max inherited amplitude per lap" % boot, {k: round(v, 4) for k, v in inherit.items()},
          "; light-field m^2/H_L^2 for the tilt %.4f" % m2_light)
    return out


def section_conversion():
    Om_ = Om; Or_ = Or

    def Delta_e(a_e, Orad_after):
        return quad(lambda u: 1.0 / np.sqrt(OL + Orad_after * u**4), 0.0, 1.0 / a_e, epsabs=0, epsrel=1e-12)[0] / H0

    def knl(a):
        D = float(D_of_lna(np.log(a)))
        ks = np.logspace(-3, 1, 4000)
        D2 = (4.0 / 25.0) * (ks**2 / (Om_ * H0**2))**2 * T_eh(ks)**2 * D**2 * As * (ks / kpiv)**(ns - 1)
        return float(np.interp(1.0, D2, ks))
    rows = []
    for a_e in (1.0, 10.0, 100.0, 1e4):
        x = np.log(a_e); D, f = float(D_of_lna(x)), float(f_of_lna(x))
        mr = (Or_ + a_e * Om_) / Or_
        lam = mr**0.25
        De = Delta_e(a_e, Or_ + a_e * Om_)
        cHe = a_e * H0 * np.sqrt(Om_ / a_e**3 + OL + Or_ / a_e**4)
        kn = knl(a_e)
        modes = {}
        for kp in (1e-4, 1e-3, 1e-2, 0.05, 0.1):
            kk = lam * kp
            T = float(T_eh(kk)[0])
            ze = T * (1.0 + kk * kk * D / (10.0 * Om_ * H0**2))
            th = -(2.0 / 5.0) * (kk / (Om_ * H0**2)) * T * D * f * cHe
            xk = kk * De
            Tz = ze * spherical_jn(0, xk) - th * spherical_jn(1, xk)
            env = abs(ze) * min(1.0, 1.0 / xk)
            modes["%g" % kp] = dict(T_zeta=float(Tz), envelope=float(env), linear=bool(kk < kn))
        ks = np.logspace(-5, 2, 200001)
        T = T_eh(ks)
        ze = T * (1.0 + ks**2 * D / (10.0 * Om_ * H0**2))
        integ = As * (ks / kpiv)**(ns - 1) * ze**2 * spherical_jn(0, ks * De)**2
        sig = float(np.sqrt(np.trapezoid(integ, np.log(ks))))
        rows.append(dict(a_e=a_e, m_ratio=mr, lam=lam, Delta_e_Mpc=De, k_nl=kn, kprime_nl=kn / lam, modes=modes,
                         sigma_zeta_inherited=sig))
        print("(5) a_e = %g: lambda = %.3f, Delta_e = %.4g Mpc, k'_nl = %.4f; T_zeta(lambda k'):" % (a_e, lam, De, kn / lam),
              {kp: ("%.3g (env %.3g)%s" % (v["T_zeta"], v["envelope"], "" if v["linear"] else " NL")) for kp, v in modes.items()},
              "; inherited rms %.2e" % sig)

    def decay_bg(g):
        Gam = g * HL

        def rhs(x, y):
            Mm, Rr = y
            a = np.exp(x); Hh = H0 * np.sqrt(max(Mm / a**3 + Rr / a**4 + OL, 1e-300))
            return [-Gam * Mm / Hh, Gam * a * Mm / Hh]
        xs = np.linspace(np.log(1e-8), np.log(1e8), 4001)
        s = solve_ivp(rhs, [xs[0], xs[-1]], [Om_, Or_], t_eval=xs, rtol=1e-10, atol=1e-30, method="LSODA")
        return xs, s.y
    rate = []
    for g in (0.1, 0.5, 1.0, 1.5, 3.0, 10.0):
        xs, y = decay_bg(g)
        i1, i2 = np.searchsorted(xs, np.log(1e6)), len(xs) - 1
        slope = (np.log(y[1][i2]) - np.log(y[1][i1])) / (xs[i2] - xs[i1])
        slope = round(float(slope), 10)          # the slope is 0 to round-off for Gamma > H_Lambda; keep it machine-independent
        rate.append(dict(Gamma_over_H_Lambda=g, late_slope=float(slope), w_eff_late=float((1 - slope) / 3),
                         m_ratio_at_1e8=float(y[1][-1] / Or_), matter_left_today=float(np.interp(0.0, xs, y[0]) / Om_)))
    one_over_HL_Gyr = 1.0 / (HL * c / Mpc) / Gyr
    poulin = dict(fGamma_per_Gyr=[6.3e-3, 15.9e-3], Gamma_over_H_Lambda=[6.3e-3 * one_over_HL_Gyr, 15.9e-3 * one_over_HL_Gyr])
    print("    constant rate:", [(r["Gamma_over_H_Lambda"], round(r["w_eff_late"], 3), "%.3g" % r["m_ratio_at_1e8"]) for r in rate],
          "; Poulin bound Gamma/H_L <", ["%.3f" % v for v in poulin["Gamma_over_H_Lambda"]])
    return dict(sudden=rows, constant_rate=rate, poulin_bound=poulin)


def main():
    out = {"inputs": dict(Om_m=Om, Om_r=Or, Om_L=OL, h=SL.h, n_s=ns, A_s=As, T_cmb=SL.T_cmb, Neff=SL.Neff,
                          rho_c_over_rho_Pl=0.41, g_bang=106.75, dtau_seam_Mpc=DTAU, c2_seam=C2)}
    st = section_stretch()
    out["stretch"] = st
    out["entropy"] = section_entropy(st)
    out["causal_overlap"] = section_causal(st)
    out["images"] = section_images(st)
    out["noise"] = section_noise(st)
    out["conversion"] = section_conversion()
    with open(os.path.join(RES, "aeon_budget.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/aeon_budget.json")


if __name__ == "__main__":
    main()
