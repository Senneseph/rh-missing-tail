#!/usr/bin/env python3
"""cert5e3_j2.py — exact-rational simulator + emitter for the J2 point
evaluation at the disk centre C0 = 1/2 + (707/100)i (N1/J2 increment).

Goal: certify
    1 <= (etaEuler C0 50).re
so that, with OnlineZetaFFunCBase.norm_Gamma_C0 and .hden, the engine bound
etaEuler_engine_bound gives ‖ζ(C0)‖ > 0 (the denominator ‖1 - 2^(1-C0)‖
cancels: the correction is (1/2)^50*(2/101 + e^-1)*10^6 / ‖1-2^(1-C0)‖
with numerator factor < 10^-9).

Only the REAL part is certified (‖z‖ >= |z.re| = z.re >= 1 suffices), so
just 49 cos/sin center certificates + 49 exp/trig term enclosures.

Architecture (mirrors the landed cert5e2 layer exactly):
  centers : chat_j = k/113 (nearest 1/113-grid point to (707/100)*Lbar_j);
            Ccos_j, Csin_j, EC_j via the cert5e2_centers quarter-reduction
            (355/226 approximant, range-12 complex Taylor, pi-bound
            Lipschitz absorption).  q >= 0 asserted (needed for the
            qdelta direction).
  logs    : log m in [llo_m, lhi_m] from cert5e2_gen.LB (exact Fractions,
            matching the landed OnlineZetaArcCertBase.log_bound_* literals).
  exp     : q_arg = (1/2)*L in [qlo, qhi]; qmid, h, z = -qmid/4,
            zr = round(z*10^4)/10^4, d = z - zr, Zf = 1/(1-4|d|);
            P = sum_{m<=12} zr^m/m!, Rb = |zr|^13*14/(13!*13);
            e^{-(1/2)L} in [(P-Rb)^4*(1/Zf)*(1-h), (P+Rb)^4*Zf/(1-h)]
            via PieceBase.exp_window_mem_Icc (d-grid point, exact).
  angle   : x = (707/100)*L in [xlo, xhi]; y = x - chat_j; M < 1/4;
            cos y / sin y quadratic enclosures; cos x via Real.cos_add
            corners over [Ccos+-EC] x [Csin+-EC] x cos-y x sin-y.
  term    : (-1)^j c_j * exp * cos corners, sign-flipped (exact Fractions).
  sum     : j=0 term exact (c_0 = 1 - 2^-50); sum_mem_Icc over range 50.

Emitted modules (Lean only replays norm_num/linarith/nlinarith):
  formal/RhAttack/OnlineZetaEtaC0Centers.lean  (namespace OnlineZetaEtaC0Cert)
  formal/RhAttack/OnlineZetaEtaC0Eval.lean     (namespace OnlineZetaEtaC0Eval)

Reproduce with:  python3 scripts/rh/cert5e3_j2.py
NO RH CLAIM: numerical certificate machinery for the local program only.
"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from mpmath import mp, mpf, floor as mfloor, sin as msin, cos as mcos, \
    exp as mexp, log as mlog

import cert5e2_gen as G
import cert5e2_centers as C5
from cert5e2_gen import K, LB

mp.dps = 60

SIG = F(1, 2)            # sigma = C0.re
T0 = F(707, 100)         # t = C0.im
T0_mp = mpf(707) / 100
ZGRID = 10 ** 4          # exp evaluation point grid

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.normpath(os.path.join(HERE, '..', '..', 'formal', 'RhAttack'))


def F2mp(x):
    """exact mpf of a Fraction (never via float: see float-contamination retro)"""
    return mpf(x.numerator) / mpf(x.denominator)


def lit(x):
    assert isinstance(x, F), x
    return f"({x.numerator}/{x.denominator}:ℝ)"


# ---------------------------------------------------------------- exact CJ
def c_j_exact(j):
    return sum((F(math.comb(k, j), 2 ** (k + 1)) for k in range(j, K)), F(0))

CJ = [c_j_exact(j) for j in range(K)]
assert CJ[0] == F(2 ** 50 - 1, 2 ** 50)

# ---------------------------------------------------------------- centers at t0 = 707/100
def center_data_j2(j):
    """mirror of cert5e2_centers.center_data with t0 = 707/100 (the J2 point),
    plus the q >= 0 assertion (the qdelta bound needs q nonnegative)."""
    llo, lhi = LB[j + 1]
    c_ideal = T0 * ((llo + lhi) / 2)
    k = int(mfloor(F2mp(c_ideal) * 113 + mpf(1) / 2))
    chat = F(k, 113)
    q = int(mfloor(F2mp(chat) * 226 / 355 + mpf(1) / 2))
    assert q >= 0, (j, q)
    r = q % 4
    m = (q - r) // 4
    t = chat - F(q) * C5.RHO2
    assert abs(t) <= 1, (j, float(t))
    re = F(0); im = F(0)
    for mm in range(C5.N_TAYLOR):
        term = t ** mm / F(math.factorial(mm))
        if mm % 4 == 0: re += term
        elif mm % 4 == 1: im += term
        elif mm % 4 == 2: re -= term
        else: im -= term
    rem = abs(t) ** C5.N_TAYLOR * (F(C5.N_TAYLOR + 1,
                                     F(math.factorial(C5.N_TAYLOR)) * C5.N_TAYLOR))
    qdelta = F(q) * C5.DELTA_HI
    EC = rem + qdelta
    cos_f = {0: ('cos', +1), 1: ('sin', -1), 2: ('cos', -1), 3: ('sin', +1)}[r]
    sin_f = {0: ('sin', +1), 1: ('cos', +1), 2: ('sin', -1), 3: ('cos', -1)}[r]
    Ccos = F(cos_f[1]) * (re if cos_f[0] == 'cos' else im)
    Csin = F(sin_f[1]) * (im if sin_f[0] == 'sin' else re)
    return dict(j=j, k=k, chat=chat, q=q, r=r, m=m, t=t, re=re, im=im, rem=rem,
                qdelta=qdelta, EC=EC, Ccos=Ccos, Csin=Csin,
                cos_f=cos_f, sin_f=sin_f)

CD = {j: center_data_j2(j) for j in range(1, K)}
assert all(CD[j]['EC'] <= F(3, 10 ** 6) for j in range(1, K))


# ---------------------------------------------------------------- robust Taylor emitter
def emit_taylor_v2(W, fn, tl, val, rem, abs_t):
    """Robust variant of cert5e2_centers.emit_taylor.

    Two failures of the original are fixed:
    (1) `hb.trans (by norm_num)` ran norm_num against a delayed metavariable
        (exposed at the t = 0 centre chat = 2840/113); now pinned by an
        explicit closed-type `have hb'` via `refine le_trans hb ?_`.
    (2) At t = 0 the value literal coincides with the literal inside comp,
        so `rw [← hsum]` also rewrote inside `Complex.exp comp`, corrupting
        the goal; now bridged with a FORWARD rewrite chain inside `hkey`
        (hsum is applied as `part.ri = val`, never backwards)."""
    comp = f"(({tl} : ℂ) * Complex.I)"
    part = f"(∑ m ∈ Finset.range {C5.N_TAYLOR}, {comp} ^ m / m.factorial)"
    ri = 're' if fn == 'cos' else 'im'
    W(f"  have htay{fn} : |{fn} {tl} - {lit(val)}| ≤ {lit(rem)} := by")
    W(f"    have hbridge : {fn} {tl} = (Complex.exp {comp}).{ri} := by")
    W(f"      rw [Complex.exp_{ri}]")
    W(f"      have hre : {comp}.re = 0 := by simp")
    W(f"      have him : {comp}.im = {tl} := by simp")
    W(f"      rw [hre, him, Real.exp_zero, one_mul]")
    W(f"    have hsum : {part}.{ri} = {lit(val)} := by")
    W(f"      norm_num [Finset.sum_range_succ, Complex.ext_iff, pow_succ]")
    W(f"    have hnorm : ‖{comp}‖ = {lit(abs_t)} := by")
    W(f"      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num")
    W(f"    have hb := Complex.exp_bound (x := {comp}) (n := {C5.N_TAYLOR})")
    W(f"      (by rw [hnorm]; norm_num) (by norm_num)")
    W(f"    rw [hnorm] at hb")
    W(f"    have hb' : ‖Complex.exp {comp} - {part}‖ ≤ {lit(rem)} := by")
    W(f"      refine le_trans hb ?_")
    W(f"      norm_num")
    W(f"    have hkey : |{fn} {tl} - {lit(val)}| = |(Complex.exp {comp} - {part}).{ri}| := by")
    W(f"      rw [hbridge, Complex.sub_{ri}, hsum]")
    W(f"    rw [hkey]")
    W(f"    exact (Complex.abs_{ri}_le_norm _).trans hb'")


# patch: emit_center resolves emit_taylor from its own module globals at call time
C5.emit_taylor = emit_taylor_v2

# ---------------------------------------------------------------- per-term exact data (point)
_TD = {}

def j2_term_data(j):
    if j in _TD:
        return _TD[j]
    assert 1 <= j < K
    llo, lhi = LB[j + 1]
    cj = CJ[j]
    # exp part: q_arg = SIG * L
    qlo, qhi = SIG * llo, SIG * lhi
    qmid = (qlo + qhi) / 2
    h = (qhi - qlo) / 2
    assert h < F(1, 5)
    z = -qmid / 4
    kz = math.floor(F2mp(z) * ZGRID + F2mp(F(1, 2)))
    zr = F(kz, ZGRID)
    d = z - zr
    ad = abs(d)
    assert ad <= F(1, 2 * ZGRID)
    Zf = 1 / (1 - 4 * ad)
    assert Zf > 1
    P = sum((zr ** m / F(math.factorial(m)) for m in range(13)), F(0))
    Rb = abs(zr) ** 13 * F(14, math.factorial(13) * 13)
    assert abs(zr) <= 1 and P - Rb > 0
    elo = (P - Rb) ** 4 * (1 - h) / Zf
    ehi = (P + Rb) ** 4 / (1 - h) * Zf
    # angle part: x = T0 * L around the new center
    cd = CD[j]
    chat = cd['chat']
    xlo, xhi = T0 * llo, T0 * lhi
    ylo, yhi = xlo - chat, xhi - chat
    M = max(abs(ylo), abs(yhi))
    assert M < F(1, 4)
    mlo = F(0) if ylo <= 0 <= yhi else min(abs(ylo), abs(yhi))
    cy_lo = 1 - M ** 2 / 2 - 5 * M ** 4 / 96
    cy_hi = 1 - mlo ** 2 / 2 + 5 * mlo ** 4 / 96
    sy_lo = ylo - ylo ** 3 / 6 - M ** 5 / 100
    sy_hi = yhi - yhi ** 3 / 6 + M ** 5 / 100
    a1, a2 = cd['Ccos'] - cd['EC'], cd['Ccos'] + cd['EC']
    b1, b2 = cd['Csin'] - cd['EC'], cd['Csin'] + cd['EC']
    def pmm(p1, p2, q1, q2):
        v = [p1 * q1, p1 * q2, p2 * q1, p2 * q2]
        return min(v), max(v)
    A1, A2 = pmm(a1, a2, cy_lo, cy_hi)
    B1, B2 = pmm(b1, b2, sy_lo, sy_hi)
    cx_lo, cx_hi = A1 - B2, A2 - B1
    # term interval (re only)
    prods = [elo * cx_lo, elo * cx_hi, ehi * cx_lo, ehi * cx_hi]
    plo, phi = min(prods) * cj, max(prods) * cj
    sign = (-1) ** j
    if sign < 0:
        plo, phi = -phi, -plo
    kcj = sign * cj
    wlo, whi = min(kcj * elo, kcj * ehi), max(kcj * elo, kcj * ehi)
    out = dict(j=j, llo=llo, lhi=lhi, cj=cj, qlo=qlo, qhi=qhi, qmid=qmid, h=h,
               z=z, zr=zr, d=d, ad=ad, Zf=Zf, P=P, Rb=Rb, elo=elo, ehi=ehi,
               chat=chat, xlo=xlo, xhi=xhi, ylo=ylo, yhi=yhi, M=M, mlo=mlo,
               cy_lo=cy_lo, cy_hi=cy_hi, sy_lo=sy_lo, sy_hi=sy_hi,
               a1=a1, a2=a2, b1=b1, b2=b2, cx_lo=cx_lo, cx_hi=cx_hi,
               re=(plo, phi), kcj=kcj, wlo=wlo, whi=whi)
    _TD[j] = out
    return out

# ---------------------------------------------------------------- sum + gates
def j2_sum():
    lo, hi = CJ[0], CJ[0]
    for j in range(1, K):
        plo, phi = j2_term_data(j)['re']
        lo += plo; hi += phi
    return lo, hi

LO, HI = j2_sum()
assert LO >= F(1), f"sum lower bound {float(LO)} < 1"

def re_true():
    """true (etaEuler C0 50).re via the binomially-collapsed form (mpmath
    containment sanity only; the Lean side is authoritative)."""
    tot = F2mp(CJ[0])
    for j in range(1, K):
        L = mlog(j + 1)
        e = mexp(-F2mp(SIG) * mlog(j + 1))
        cj = F2mp(CJ[j])
        tot += (-1) ** j * cj * e * mcos(T0_mp * L)
    return tot

TRUE = re_true()
assert F2mp(LO) - mpf(1) / 10 ** 25 <= TRUE <= F2mp(HI) + mpf(1) / 10 ** 25, \
    (float(F2mp(LO)), float(TRUE), float(F2mp(HI)))
# cross-check against the independent mpmath etaEuler evaluation (1.31372)
assert abs(TRUE - mpf('1.31372')) < mpf('1e-4'), float(TRUE)

# ---------------------------------------------------------------- emitters
def hmlo_tactic(td):
    ylo, yhi = td['ylo'], td['yhi']
    if ylo <= 0 <= yhi:
        return ["simp"]
    if ylo > 0:
        return ["rw [abs_of_nonneg (by linarith [hy.1])]", "linarith [hy.1]"]
    assert yhi < 0
    return ["rw [abs_of_nonpos (by linarith [hy.2])]", "linarith [hy.2]"]


def emit_term(j):
    td = j2_term_data(j)
    S = "(1/2:ℝ)"; T = "(707/100:ℝ)"
    plo, phi = td['re']
    L = f"Real.log ((↑({j}:ℕ):ℝ) + 1)"
    LL = f"({L})"
    X = f"{T} * {LL}"
    Xp = f"({X})"
    Y = f"{X} - {lit(td['chat'])}"
    Yp = f"({Y})"
    A = []
    a = A.append
    a(f"/-- term {j} at the J2 point (sigma, t) = (1/2, 707/100). -/")
    a(f"theorem term_{j} :")
    a(f"    OnlineZetaArcPiece.sreTerm {j} {S} {T}"
      f" ∈ Set.Icc {lit(plo)} {lit(phi)} := by")
    a(f"  have hL : {LL} ∈ Set.Icc {lit(td['llo'])} {lit(td['lhi'])} := by")
    a(f"    rw [show ((↑({j}:ℕ):ℝ) + 1) = ({j + 1}:ℝ) by norm_num]")
    a(f"    exact OnlineZetaArcCert.log_bound_{j + 1}")
    a(f"  have hq : {S} * {LL} ∈ Set.Icc {lit(td['qlo'])} {lit(td['qhi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(SIG)} {lit(SIG)}"
      f" {lit(td['llo'])} {lit(td['lhi'])} {S} {LL}"
      f" ⟨le_rfl, le_rfl⟩ hL)")
    a(f"  have hP : (∑ m ∈ Finset.range 13, ({lit(td['zr'])})^m"
      f" / (Nat.factorial m : ℝ)) = {lit(td['P'])} := by")
    a("    norm_num [Finset.sum_range_succ, Nat.factorial]")
    a(f"  have hR : |{lit(td['zr'])}|^13"
      " * ((Nat.succ 13 : ℝ) / ((Nat.factorial 13 : ℝ) * ((13:ℕ):ℝ)))"
      f" = {lit(td['Rb'])} := by")
    a("    norm_num [Nat.factorial]")
    a(f"  have hexp : Real.exp {lit(td['zr'])}"
      f" ∈ Set.Icc ({lit(td['P'])} - {lit(td['Rb'])}) ({lit(td['P'])} + {lit(td['Rb'])}) :=")
    a(f"    OnlineZetaArcPiece.exp_range_bound {lit(td['zr'])} {lit(td['P'])}"
      f" {lit(td['Rb'])} (by norm_num) hP hR")
    a(f"  have hd : Real.exp (4*{lit(td['d'])})"
      f" ∈ Set.Icc (1/{lit(td['Zf'])}) {lit(td['Zf'])} :=")
    a(f"    OnlineZetaArcPiece.exp_four_d_mem {lit(td['d'])} {lit(td['ad'])}"
      f" {lit(td['Zf'])} (by norm_num) (by norm_num) (by norm_num)")
    a(f"  have habs : |{lit(td['qmid'])} - {S} * {LL}| ≤ {lit(td['h'])} := by")
    a("    rw [abs_le]")
    a("    constructor <;> linarith [hq.1, hq.2]")
    a(f"  have hdec : -({S} * {LL}) =")
    a(f"      4*{lit(td['zr'])} + 4*{lit(td['d'])}"
      f" + ({lit(td['qmid'])} - {S} * {LL}) := by")
    a(f"    have h4 : 4*({lit(td['zr'])} + {lit(td['d'])}) = -{lit(td['qmid'])} := by norm_num")
    a("    linarith")
    a(f"  have hex : Real.exp (-({S} * {LL})) ∈ Set.Icc {lit(td['elo'])} {lit(td['ehi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.exp_window_mem_Icc (-({S} * {LL})) {lit(td['zr'])}"
      f" {lit(td['d'])} ({lit(td['qmid'])} - {S} * {LL})")
    a(f"        {lit(td['P'])} {lit(td['Rb'])} {lit(td['Zf'])}"
      f" {lit(td['h'])}")
    a("        hdec habs (by norm_num) (by norm_num) hexp hd (by norm_num))")
    a(f"  have hx : {X} ∈ Set.Icc {lit(td['xlo'])} {lit(td['xhi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(T0)} {lit(T0)}"
      f" {lit(td['llo'])} {lit(td['lhi'])} {T} {LL}"
      f" ⟨le_rfl, le_rfl⟩ hL)")
    a(f"  have hy : {Yp} ∈ Set.Icc {lit(td['ylo'])} {lit(td['yhi'])} := by")
    a("    constructor <;> linarith [hx.1, hx.2]")
    a(f"  have hM : |{Yp}| ≤ {lit(td['M'])} := by")
    a("    rw [abs_le]")
    a("    constructor <;> linarith [hy.1, hy.2]")
    a(f"  have hmlo : {lit(td['mlo'])} ≤ |{Yp}| := by")
    for _tl in hmlo_tactic(td):
        a(f"    {_tl}")
    a(f"  have hcy : Real.cos {Yp} ∈ Set.Icc {lit(td['cy_lo'])} {lit(td['cy_hi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.cos_quad_mem_Icc {Yp} {lit(td['mlo'])}"
      f" {lit(td['M'])}")
    a("        hM hmlo (by norm_num) (by norm_num))")
    a(f"  have hsy : Real.sin {Yp} ∈ Set.Icc {lit(td['sy_lo'])} {lit(td['sy_hi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.sin_quad_mem_Icc {Yp} {lit(td['ylo'])}"
      f" {lit(td['yhi'])} {lit(td['M'])}")
    a("        hy.1 hy.2 hM (by norm_num) (by norm_num) (by norm_num))")
    a(f"  have hcen := OnlineZetaEtaC0Cert.center_eval_{j}")
    a(f"  have hca : Real.cos {lit(td['chat'])} ∈ Set.Icc {lit(td['a1'])} {lit(td['a2'])} := by")
    a("    have := abs_le.mp hcen.1")
    a("    constructor <;> linarith")
    a(f"  have hsa : Real.sin {lit(td['chat'])} ∈ Set.Icc {lit(td['b1'])} {lit(td['b2'])} := by")
    a("    have := abs_le.mp hcen.2")
    a("    constructor <;> linarith")
    a(f"  have hcosx : Real.cos {Xp} ∈ Set.Icc {lit(td['cx_lo'])} {lit(td['cx_hi'])} := by")
    a(f"    have hxy : {X} = {lit(td['chat'])} + {Yp} := by linarith")
    a("    rw [hxy, Real.cos_add]")
    a(f"    have hA := OnlineZetaArcPiece.mul_mem_Icc {lit(td['a1'])} {lit(td['a2'])}"
      f" {lit(td['cy_lo'])} {lit(td['cy_hi'])}")
    a(f"      (Real.cos {lit(td['chat'])}) (Real.cos {Yp}) hca hcy")
    a(f"    have hB := OnlineZetaArcPiece.mul_mem_Icc {lit(td['b1'])} {lit(td['b2'])}"
      f" {lit(td['sy_lo'])} {lit(td['sy_hi'])}")
    a(f"      (Real.sin {lit(td['chat'])}) (Real.sin {Yp}) hsa hsy")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a("      (OnlineZetaArcPiece.sub_mem_Icc _ _ _ _ _ _ hA hB)")
    a(f"  have hc : (-1:ℝ)^({j}:ℕ) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" = {lit(td['kcj'])} := by")
    a("    norm_num [OnlineZetaEtaUpperBand.etaBinomCoeff, Finset.sum_Ico_eq_sum_range,")
    a("      Finset.sum_range_succ, Nat.choose]")
    a(f"  have hw : (-1:ℝ)^({j}:ℕ) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50 *")
    a(f"      Real.exp (-({S} * {LL})) ∈ Set.Icc {lit(td['wlo'])} {lit(td['whi'])} := by")
    a("    rw [hc]")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(td['kcj'])} {lit(td['kcj'])}"
      f" {lit(td['elo'])} {lit(td['ehi'])} _ _ ⟨le_rfl, le_rfl⟩ hex)")
    a("  simp only [OnlineZetaArcPiece.sreTerm]")
    a("  exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"    (OnlineZetaArcPiece.mul_mem_Icc {lit(td['wlo'])} {lit(td['whi'])}"
      f" {lit(td['cx_lo'])} {lit(td['cx_hi'])} _ _ hw hcosx)")
    return "\n".join(A)


def emit_centers_module():
    A = []
    a = A.append
    a("import Mathlib")
    a("open Real")
    a("noncomputable section")
    a("set_option linter.style.longLine false")
    a("set_option linter.style.whitespace false")
    a("")
    a("/- Certified center evaluations at the J2 point t0 = 707/100 (the disk")
    a("   centre C0 = 1/2 + (707/100)i).  Generated by scripts/rh/cert5e3_j2.py")
    a("   from exact rational data; Lean only replays norm_num/linarith/nlinarith")
    a("   steps.  NO RH CLAIM. -/")
    a("namespace OnlineZetaEtaC0Cert")
    a("")
    for j in range(1, K):
        A.extend(C5.emit_center(CD[j]))
    a("end OnlineZetaEtaC0Cert")
    return "\n".join(A) + "\n"


def emit_eval_module():
    A = []
    a = A.append
    a("/- NO RH CLAIM. N1/J2 increment: certified evaluation")
    a("   1 <= (etaEuler C0 50).re at the disk centre C0 = 1/2 + (707/100)i.")
    a("")
    a("   Generated by scripts/rh/cert5e3_j2.py from the exact Fractions in")
    a("   that script; Lean only replays norm_num/linarith over these exact")
    a("   rationals.  Combined with OnlineZetaFFunCBase.norm_Gamma_C0 and")
    a("   .hden through OnlineZetaEta6.etaEuler_engine_bound, this yields")
    a("   riemannZeta C0 != 0 (the denominator norm cancels).")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaArcPieceBase")
    a("import RhAttack.OnlineZetaArcCertBase")
    a("import RhAttack.OnlineZetaEtaC0Centers")
    a("import RhAttack.OnlineZetaEta6")
    a("import RhAttack.OnlineZetaArcMain")
    a("import RhAttack.OnlineZetaFFunCBase")
    a("")
    a("set_option linter.style.longLine false")
    a("set_option linter.style.whitespace false")
    a("-- generated code: defensive simp args and a file-wide heartbeat budget")
    a("set_option linter.unusedSimpArgs false")
    a("set_option linter.style.setOption false")
    a("set_option maxHeartbeats 3200000")
    a("")
    a("open Real")
    a("")
    a("noncomputable section")
    a("namespace OnlineZetaEtaC0Eval")
    a("")
    for j in range(1, K):
        a(emit_term(j))
        a("")
    # match functions collecting per-term brackets (re only)
    for name, idxk in (('ploF', 0), ('phiF', 1)):
        a(f"def {name} : ℕ → ℝ")
        a(f"  | 0 => {lit(CJ[0])}")
        for j in range(1, K):
            plo, phi = j2_term_data(j)['re']
            v = plo if idxk == 0 else phi
            a(f"  | {j} => {lit(v)}")
        a("  | _ => 0")
        a("")
    a("theorem sum_re :")
    a("    (∑ j ∈ Finset.range 50,"
      " OnlineZetaArcPiece.sreTerm j (1/2:ℝ) (707/100:ℝ))"
      f" ∈ Set.Icc {lit(LO)} {lit(HI)} := by")
    a("  have hterm : ∀ j ∈ Finset.range 50,")
    a("      OnlineZetaArcPiece.sreTerm j (1/2:ℝ) (707/100:ℝ)"
      " ∈ Set.Icc (ploF j) (phiF j) := by")
    a("    intro j hj")
    a("    fin_cases hj")
    a("    · simp only [ploF, phiF]")
    a("      simp only [OnlineZetaArcPiece.sreTerm]")
    a("      have h1 : Real.log ((↑(0:ℕ):ℝ) + 1) = 0 := by simp")
    a("      rw [h1]")
    a("      simp only [mul_zero, Real.exp_zero, Real.cos_zero, mul_one, pow_zero, one_mul]")
    a("      refine ⟨?_, ?_⟩ <;> norm_num [OnlineZetaEtaUpperBand.etaBinomCoeff,")
    a("        Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]")
    for j in range(1, K):
        a("    · simp only [ploF, phiF]")
        a(f"      exact term_{j}")
    a(f"  have hsum1 : (∑ j ∈ Finset.range 50, ploF j) = {lit(LO)} := by")
    a("    norm_num [ploF, Finset.sum_range_succ]")
    a(f"  have hsum2 : (∑ j ∈ Finset.range 50, phiF j) = {lit(HI)} := by")
    a("    norm_num [phiF, Finset.sum_range_succ]")
    a("  refine Set.Icc_subset_Icc (by linarith [hsum1]) (by linarith [hsum2])")
    a("    (OnlineZetaArcPiece.sum_mem_Icc (Finset.range 50)")
    a("      (fun j => OnlineZetaArcPiece.sreTerm j (1/2:ℝ) (707/100:ℝ)) ploF phiF")
    a("      (fun j hj => hterm j hj))")
    a("")
    a("theorem one_le_re :")
    a("    (1:ℝ) ≤ (OnlineZetaEta6.etaEuler OnlineZetaFFunCBase.C0 50).re := by")
    a("  rw [OnlineZetaArcMain.etaEuler_re, OnlineZetaFFunCBase.C0_re,")
    a("    OnlineZetaFFunCBase.C0_im]")
    a("  calc (1:ℝ) ≤ " + lit(LO) + " := by norm_num")
    a("    _ ≤ ∑ j ∈ Finset.range 50,"
      " OnlineZetaArcPiece.sreTerm j (1/2:ℝ) (707/100:ℝ) := sum_re.1")
    a("")
    a("end OnlineZetaEtaC0Eval")
    return "\n".join(A) + "\n"


def main():
    p1 = os.path.join(OUT, 'OnlineZetaEtaC0Centers.lean')
    p2 = os.path.join(OUT, 'OnlineZetaEtaC0Eval.lean')
    t1 = emit_centers_module()
    t2 = emit_eval_module()
    with open(p1, 'w') as f:
        f.write(t1)
    with open(p2, 'w') as f:
        f.write(t2)
    print(f"wrote {p1} ({len(t1.splitlines())} lines)")
    print(f"wrote {p2} ({len(t2.splitlines())} lines)")
    print(f"sum re bracket: [{float(LO):.6f}, {float(HI):.6f}]  "
          f"true = {float(TRUE):.6f}  width = {float(HI - LO):.6f}")
    print(f"margin over 1: {float(LO) - 1:.6f}")
    maxw = max(j2_term_data(j)['re'][1] - j2_term_data(j)['re'][0]
               for j in range(1, K))
    maxec = max(CD[j]['EC'] for j in range(1, K))
    print(f"max term width = {float(maxw):.3e}   max center EC = {float(maxec):.3e}")


if __name__ == '__main__':
    main()
