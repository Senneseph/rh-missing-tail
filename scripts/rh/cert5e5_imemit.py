#!/usr/bin/env python3
"""cert5e5_imemit.py — emit the J1-in band im-mechanism Lean modules for the
full N2 gap [0.460937, 0.53125] (region plan v3/v4; 121 validated cells).
NO RH CLAIM.

Two module families, all constants exact Fractions from cert5e4_imcells /
cert5e5_dercells (which mirror cert5e2_pieces); Lean only replays
norm_num/linarith:

  (1) OnlineZetaJ1DerivBox.lean — ONE wide derivative module over the whole
      gap box  sigma in [sa,sb], t in [TLO,THI] (TLO = min tau_in,
      THI = max tau_out): 49 `dterm_j` theorems for simDerivTerm plus the
      `deriv_box` sum theorem  simDerivSum in Icc dlo dhi.  The derivative
      bound is robust (dlo > 0 even for the whole gap), so ONE cell serves
      every band point of every sigma-cell.

  (2) OnlineZetaJ1EdgeNNN.lean — per sigma-cell EDGE module: 49 `etterm_j`
      theorems for simTerm on  sigma in [sa,sb], t in the tau_in range
      [ilo,ihi], plus the `edge` sum theorem  (im sum) in Icc elo ehi.
      The edge is the binding constraint (elo > 0 only for narrow sigma),
      hence one module per cell.

The replays mirror cert5e2_emit_pieces: dterm = the sreTerm (cos) chain with
sign (-1)^(j+1) plus ONE extra mul_mem_Icc for the L_j prefactor; etterm =
the simTerm (sin) chain (sin_add + add_mem_Icc, no L prefactor).  Symbolic
types are kept (the literals kcjim appear only inside `rw [hcim]`).

Usage:
  python3 scripts/rh/cert5e5_imemit.py --mode edge    [--cell N] [--jmax M]
  python3 scripts/rh/cert5e5_imemit.py --mode derivbox [--jmax M]
  [--cover /tmp/imcells_gap.json] [--out DIR] [--suffix S]
"""
import sys, os, json, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

import cert5e4_imcells as C4
import cert5e5_dercells as C5
from cert5e5_dercells import K, DEN, deriv_term_data_full, edge_term_data_full

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.normpath(os.path.join(HERE, '..', '..', 'formal', 'RhAttack'))


def lit(x):
    assert isinstance(x, F), x
    return f"({x.numerator}/{x.denominator}:ℝ)"


def icc_mul(c1, c2, d1, d2):
    """literal (lo,hi) of the product of Icc c1 c2 and Icc d1 d2."""
    v = [c1 * d1, c1 * d2, c2 * d1, c2 * d2]
    return min(v), max(v)


def hmlo_tactic(td):
    """(term_mode, tactic_lines) proving mlo <= |y| from the straddle/sign case."""
    ylo, yhi = td['ylo'], td['yhi']
    if ylo <= 0 <= yhi:
        return (False, ["simp"])
    if ylo > 0:
        return (False, ["rw [abs_of_nonneg (by linarith [hy.1])]",
                        "linarith [hy.1]"])
    assert yhi < 0
    return (False, ["rw [abs_of_nonpos (by linarith [hy.2])]",
                    "linarith [hy.2]"])


def _trig_center_chain(A, a, td, Yp):
    a(f"  have hy : {Yp} ∈ Set.Icc {lit(td['ylo'])} {lit(td['yhi'])} := by")
    a("    constructor <;> linarith [hx.1, hx.2]")
    a(f"  have hM : |{Yp}| ≤ {lit(td['M'])} := by")
    a("    rw [abs_le]")
    a("    constructor <;> linarith [hy.1, hy.2]")
    _tm, _tls = hmlo_tactic(td)
    if _tm:
        a(f"  have hmlo : {lit(td['mlo'])} ≤ |{Yp}| := {_tls[0]}")
    else:
        a(f"  have hmlo : {lit(td['mlo'])} ≤ |{Yp}| := by")
        for _tl in _tls:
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
    a(f"  have hcen := OnlineZetaArcCert.center_eval_{td['j']}")
    a(f"  have hca : Real.cos {lit(td['chat'])} ∈ Set.Icc {lit(td['a1'])} {lit(td['a2'])} := by")
    a("    have := abs_le.mp hcen.1")
    a("    constructor <;> linarith")
    a(f"  have hsa : Real.sin {lit(td['chat'])} ∈ Set.Icc {lit(td['b1'])} {lit(td['b2'])} := by")
    a("    have := abs_le.mp hcen.2")
    a("    constructor <;> linarith")


def _hcim(A, a, j, kcjim):
    a(f"  have hcim : (-1:ℝ)^(({j}:ℕ)+1) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" = {lit(kcjim)} := by")
    a("    norm_num [OnlineZetaEtaUpperBand.etaBinomCoeff, Finset.sum_Ico_eq_sum_range,")
    a("      Finset.sum_range_succ, Nat.choose]")


def emit_dterm(ai, bi, j):
    """theorem dterm_j : simDerivTerm j sigma t in Icc plo phi on the band box."""
    td = deriv_term_data_full(ai, bi, j)
    cj = td['cj']
    kcjim = (-1) ** (j + 1) * cj
    llo, lhi = td['llo'], td['lhi']
    elo, ehi = td['elo'], td['ehi']
    cx_lo, cx_hi = td['cx_lo'], td['cx_hi']
    TLO, THI = td['TLO'], td['THI']
    plo, phi = td['deriv']
    wL = icc_mul(kcjim, kcjim, llo, lhi)
    we = icc_mul(wL[0], wL[1], elo, ehi)
    fin = icc_mul(we[0], we[1], cx_lo, cx_hi)
    assert fin[0] == plo and fin[1] == phi, (float(fin), float(plo), float(phi))
    L = f"Real.log ((↑({j}:ℕ):ℝ) + 1)"
    LL = f"({L})"
    X = f"t * {LL}"
    Y = f"{X} - {lit(td['chat'])}"
    Yp = f"({Y})"
    Xp = f"({X})"
    A = []
    a = A.append
    a(f"theorem dterm_{j} (σ t : ℝ) (hσ : σ ∈ Set.Icc {lit(td['sa'])} {lit(td['sb'])})")
    a(f"    (ht : t ∈ Set.Icc {lit(TLO)} {lit(THI)}) :")
    a(f"    OnlineZetaJ1Deriv.simDerivTerm {j} σ t ∈ Set.Icc {lit(plo)} {lit(phi)} := by")
    # hL, hq, exp window, hx (band box t-range), hy..hsa
    a(f"  have hL : {LL} ∈ Set.Icc {lit(llo)} {lit(lhi)} := by")
    a(f"    rw [show ((↑({j}:ℕ):ℝ) + 1) = ({j + 1}:ℝ) by norm_num]")
    a(f"    exact OnlineZetaArcCert.log_bound_{j + 1}")
    a(f"  have hq : σ * {LL} ∈ Set.Icc {lit(td['qlo'])} {lit(td['qhi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(td['sa'])} {lit(td['sb'])}"
      f" {lit(llo)} {lit(lhi)} σ {LL} hσ hL)")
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
    a(f"  have habs : |{lit(td['qmid'])} - σ * {LL}| ≤ {lit(td['h'])} := by")
    a("    rw [abs_le]")
    a("    constructor <;> linarith [hq.1, hq.2]")
    a(f"  have hdec : -(σ * {LL}) =")
    a(f"      4*{lit(td['zr'])} + 4*{lit(td['d'])}"
      f" + ({lit(td['qmid'])} - σ * {LL}) := by")
    a(f"    have h4 : 4*({lit(td['zr'])} + {lit(td['d'])}) = -{lit(td['qmid'])} := by norm_num")
    a("    linarith")
    a(f"  have hex : Real.exp (-(σ * {LL})) ∈ Set.Icc {lit(elo)} {lit(ehi)} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.exp_window_mem_Icc (-(σ * {LL})) {lit(td['zr'])}"
      f" {lit(td['d'])} ({lit(td['qmid'])} - σ * {LL})")
    a(f"        {lit(td['P'])} {lit(td['Rb'])} {lit(td['Zf'])}"
      f" {lit(td['h'])}")
    a("        hdec habs (by norm_num) (by norm_num) hexp hd (by norm_num))")
    a(f"  have hx : {X} ∈ Set.Icc {lit(td['xlo'])} {lit(td['xhi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(TLO)} {lit(THI)}"
      f" {lit(llo)} {lit(lhi)} t {LL} ht hL)")
    _trig_center_chain(A, a, td, Yp)
    a(f"  have hcosx : Real.cos {Xp} ∈ Set.Icc {lit(cx_lo)} {lit(cx_hi)} := by")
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
    _hcim(A, a, j, kcjim)
    a(f"  have hwL : (-1:ℝ)^(({j}:ℕ)+1) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" * {LL} ∈ Set.Icc {lit(wL[0])} {lit(wL[1])} := by")
    a("    rw [hcim]")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(kcjim)} {lit(kcjim)} {lit(llo)} {lit(lhi)}"
      " _ _ ⟨le_rfl, le_rfl⟩ hL)")
    a(f"  have hw : (-1:ℝ)^(({j}:ℕ)+1) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" * {LL} * Real.exp (-(σ * {LL})) ∈ Set.Icc {lit(we[0])} {lit(we[1])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(wL[0])} {lit(wL[1])}"
      f" {lit(elo)} {lit(ehi)} _ _ hwL hex)")
    a("  simp only [OnlineZetaJ1Deriv.simDerivTerm]")
    a("  exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(we[0])} {lit(we[1])}"
      f" {lit(cx_lo)} {lit(cx_hi)} _ _ hw hcosx)")
    return "\n".join(A)


def emit_etterm(ai, bi, j):
    """theorem etterm_j : simTerm j sigma t in Icc plo phi on the edge box
    (sigma in [sa,sb], t in the tau_in range [ilo,ihi])."""
    td = edge_term_data_full(ai, bi, j)
    cj = td['cj']
    kcjim = (-1) ** (j + 1) * cj
    elo, ehi = td['elo'], td['ehi']
    sx_lo, sx_hi = td['sx_lo'], td['sx_hi']
    ilo, ihi = td['ilo'], td['ihi']
    plo, phi = td['im']
    we = icc_mul(kcjim, kcjim, elo, ehi)
    fin = icc_mul(we[0], we[1], sx_lo, sx_hi)
    assert fin[0] == plo and fin[1] == phi, (float(fin), float(plo), float(phi))
    L = f"Real.log ((↑({j}:ℕ):ℝ) + 1)"
    LL = f"({L})"
    X = f"t * {LL}"
    Y = f"{X} - {lit(td['chat'])}"
    Yp = f"({Y})"
    Xp = f"({X})"
    A = []
    a = A.append
    a(f"theorem etterm_{j} (σ t : ℝ) (hσ : σ ∈ Set.Icc {lit(td['sa'])} {lit(td['sb'])})")
    a(f"    (ht : t ∈ Set.Icc {lit(ilo)} {lit(ihi)}) :")
    a(f"    OnlineZetaArcPiece.simTerm {j} σ t ∈ Set.Icc {lit(plo)} {lit(phi)} := by")
    a(f"  have hL : {LL} ∈ Set.Icc {lit(td['llo'])} {lit(td['lhi'])} := by")
    a(f"    rw [show ((↑({j}:ℕ):ℝ) + 1) = ({j + 1}:ℝ) by norm_num]")
    a(f"    exact OnlineZetaArcCert.log_bound_{j + 1}")
    a(f"  have hq : σ * {LL} ∈ Set.Icc {lit(td['qlo'])} {lit(td['qhi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(td['sa'])} {lit(td['sb'])}"
      f" {lit(td['llo'])} {lit(td['lhi'])} σ {LL} hσ hL)")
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
    a(f"  have habs : |{lit(td['qmid'])} - σ * {LL}| ≤ {lit(td['h'])} := by")
    a("    rw [abs_le]")
    a("    constructor <;> linarith [hq.1, hq.2]")
    a(f"  have hdec : -(σ * {LL}) =")
    a(f"      4*{lit(td['zr'])} + 4*{lit(td['d'])}"
      f" + ({lit(td['qmid'])} - σ * {LL}) := by")
    a(f"    have h4 : 4*({lit(td['zr'])} + {lit(td['d'])}) = -{lit(td['qmid'])} := by norm_num")
    a("    linarith")
    a(f"  have hex : Real.exp (-(σ * {LL})) ∈ Set.Icc {lit(elo)} {lit(ehi)} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.exp_window_mem_Icc (-(σ * {LL})) {lit(td['zr'])}"
      f" {lit(td['d'])} ({lit(td['qmid'])} - σ * {LL})")
    a(f"        {lit(td['P'])} {lit(td['Rb'])} {lit(td['Zf'])}"
      f" {lit(td['h'])}")
    a("        hdec habs (by norm_num) (by norm_num) hexp hd (by norm_num))")
    a(f"  have hx : {X} ∈ Set.Icc {lit(td['xlo'])} {lit(td['xhi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(ilo)} {lit(ihi)}"
      f" {lit(td['llo'])} {lit(td['lhi'])} t {LL} ht hL)")
    _trig_center_chain(A, a, td, Yp)
    a(f"  have hsinx : Real.sin {Xp} ∈ Set.Icc {lit(sx_lo)} {lit(sx_hi)} := by")
    a(f"    have hxy : {X} = {lit(td['chat'])} + {Yp} := by linarith")
    a("    rw [hxy, Real.sin_add]")
    a(f"    have hA := OnlineZetaArcPiece.mul_mem_Icc {lit(td['b1'])} {lit(td['b2'])}"
      f" {lit(td['cy_lo'])} {lit(td['cy_hi'])}")
    a(f"      (Real.sin {lit(td['chat'])}) (Real.cos {Yp}) hsa hcy")
    a(f"    have hB := OnlineZetaArcPiece.mul_mem_Icc {lit(td['a1'])} {lit(td['a2'])}"
      f" {lit(td['sy_lo'])} {lit(td['sy_hi'])}")
    a(f"      (Real.cos {lit(td['chat'])}) (Real.sin {Yp}) hca hsy")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a("      (OnlineZetaArcPiece.add_mem_Icc _ _ _ _ _ _ hA hB)")
    _hcim(A, a, j, kcjim)
    a(f"  have hwim : (-1:ℝ)^(({j}:ℕ)+1) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50 *")
    a(f"      Real.exp (-(σ * {LL})) ∈ Set.Icc {lit(we[0])} {lit(we[1])} := by")
    a("    rw [hcim]")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(kcjim)} {lit(kcjim)} {lit(elo)} {lit(ehi)}"
      " _ _ ⟨le_rfl, le_rfl⟩ hex)")
    a("  simp only [OnlineZetaArcPiece.simTerm]")
    a("  exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(we[0])} {lit(we[1])}"
      f" {lit(sx_lo)} {lit(sx_hi)} _ _ hwim hsinx)")
    return "\n".join(A)


HEADER_OPTS = [
    "set_option linter.style.longLine false",
    "set_option linter.style.whitespace false",
    "set_option linter.unusedSimpArgs false",
    "set_option linter.style.setOption false",
    "set_option maxHeartbeats 3200000",
]


def _match_fns(A, a, names, brackets, jmax):
    """emit `def name : ℕ → ℝ` match functions from per-j bracket lists."""
    for name, idxk in names:
        a(f"def {name} : ℕ → ℝ")
        a(f"  | 0 => {lit(brackets[0][idxk])}")
        for j in range(1, jmax + 1):
            v = brackets[j][idxk]
            a(f"  | {j} => {lit(v)}")
        a("  | _ => 0")
        a("")


def emit_edge_module(idx, ai, bi, jmax, with_sum=None):
    """edge module: etterm theorems (+ sum theorem when with_sum is given)."""
    ns = f"OnlineZetaJ1Edge{idx:03d}"
    sa, sb = F(ai, DEN), F(bi, DEN)
    td1 = edge_term_data_full(ai, bi, 1)
    ilo, ihi = td1['ilo'], td1['ihi']
    brackets = {0: (F(0), F(0))}
    s_lo, s_hi = F(0), F(0)
    for j in range(1, jmax + 1):
        plo, phi = edge_term_data_full(ai, bi, j)['im']
        brackets[j] = (plo, phi)
        s_lo += plo
        s_hi += phi
    if with_sum is not None:
        elo_c, ehi_c = with_sum
        assert jmax == K - 1, "sum theorem requires jmax = K-1"
        assert s_lo == elo_c and s_hi == ehi_c, \
            (float(s_lo), float(elo_c), float(s_hi), float(ehi_c))
    A = []
    a = A.append
    a("/- NO RH CLAIM. J1-in band im mechanism: EDGE certificate (the im of")
    a(f"   `etaEuler (σ + t*I) 50` at the inner arc) for the sigma-piece")
    a(f"   [{ai}/{DEN}, {bi}/{DEN}] of the N2 gap [0.460937, 0.53125].")
    a("")
    a("   Generated by scripts/rh/cert5e5_imemit.py from the exact Fractions in")
    a("   scripts/rh/cert5e5_dercells.py / cert5e4_imcells.py; Lean only replays")
    a("   norm_num/linarith.  The edge brackets feed `etaEuler_im_pos_of_edge`.")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaArcPieceBase")
    a("import RhAttack.OnlineZetaArcCertBase")
    a("import RhAttack.OnlineZetaArcCenters")
    a("")
    for o in HEADER_OPTS:
        a(o)
    a("")
    a("open Real")
    a("")
    a("noncomputable section")
    a(f"namespace {ns}")
    a("")
    for j in range(1, jmax + 1):
        a(emit_etterm(ai, bi, j))
        a("")
    if with_sum is not None:
        elo_c, ehi_c = with_sum
        _match_fns(A, a, [('ploG', 0), ('phiG', 1)], brackets, jmax)
        a(f"theorem edge (σ t : ℝ) (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)})")
        a(f"    (ht : t ∈ Set.Icc {lit(ilo)} {lit(ihi)}) :")
        a(f"    (∑ j ∈ Finset.range 50, OnlineZetaArcPiece.simTerm j σ t)")
        a(f"      ∈ Set.Icc {lit(elo_c)} {lit(ehi_c)} := by")
        a("  have hterm : ∀ j ∈ Finset.range 50,")
        a("      OnlineZetaArcPiece.simTerm j σ t ∈ Set.Icc (ploG j) (phiG j) := by")
        a("    intro j hj")
        a("    fin_cases hj")
        a("    · simp only [ploG, phiG]")
        a("      simp only [OnlineZetaArcPiece.simTerm]")
        a("      have h1 : Real.log ((↑(0:ℕ):ℝ) + 1) = 0 := by simp")
        a("      rw [h1]")
        a("      simp only [mul_zero, Real.exp_zero, Real.sin_zero, mul_one, pow_one]")
        a("      refine ⟨?_, ?_⟩ <;> norm_num")
        for j in range(1, jmax + 1):
            a(f"    · simp only [ploG, phiG]")
            a(f"      exact etterm_{j} σ t hσ ht")
        a(f"  have hsum3 : (∑ j ∈ Finset.range 50, ploG j) = {lit(elo_c)} := by")
        a("    norm_num [ploG, Finset.sum_range_succ]")
        a(f"  have hsum4 : (∑ j ∈ Finset.range 50, phiG j) = {lit(ehi_c)} := by")
        a("    norm_num [phiG, Finset.sum_range_succ]")
        a("  refine Set.Icc_subset_Icc ?_ ?_")
        a("    (OnlineZetaArcPiece.sum_mem_Icc (Finset.range 50)")
        a("      (fun j => OnlineZetaArcPiece.simTerm j σ t) ploG phiG")
        a("      (fun j hj => hterm j hj))")
        a("  · exact le_of_eq hsum3.symm")
        a("  · exact le_of_eq hsum4")
        a("")
    a(f"end {ns}")
    return "\n".join(A) + "\n"


def emit_deriv_box_module(ai, bi, jmax, with_sum=None):
    """ONE wide derivative module over the whole gap box."""
    ns = "OnlineZetaJ1DerivBox"
    sa, sb = F(ai, DEN), F(bi, DEN)
    td1 = deriv_term_data_full(ai, bi, 1)
    TLO, THI = td1['TLO'], td1['THI']
    brackets = {0: (F(0), F(0))}
    s_lo, s_hi = F(0), F(0)
    for j in range(1, jmax + 1):
        plo, phi = deriv_term_data_full(ai, bi, j)['deriv']
        brackets[j] = (plo, phi)
        s_lo += plo
        s_hi += phi
    if with_sum is not None:
        dlo_c, dhi_c = with_sum
        assert jmax == K - 1, "sum theorem requires jmax = K-1"
        assert s_lo == dlo_c and s_hi == dhi_c, \
            (float(s_lo), float(dlo_c), float(s_hi), float(dhi_c))
    A = []
    a = A.append
    a("/- NO RH CLAIM. J1-in band im mechanism: the WIDE derivative certificate")
    a(f"   (simDerivSum on the whole gap box  σ ∈ [{ai}/{DEN}, {bi}/{DEN}],")
    a(f"   t ∈ [{float(TLO):.7f}, {float(THI):.7f}]  =  [min τ_in, max τ_out]).")
    a("")
    a("   The derivative bound is robust (dlo > 0 for the whole gap), so this")
    a("   ONE module serves every band point of every sigma-edge cell: it feeds")
    a("   the `hge` hypothesis of `OnlineZetaJ1Deriv.etaEuler_im_pos_of_edge`.")
    a("")
    a("   Generated by scripts/rh/cert5e5_imemit.py from the exact Fractions in")
    a("   scripts/rh/cert5e5_dercells.py / cert5e4_imcells.py; Lean only replays")
    a("   norm_num/linarith.")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaArcPieceBase")
    a("import RhAttack.OnlineZetaArcCertBase")
    a("import RhAttack.OnlineZetaArcCenters")
    a("import RhAttack.OnlineZetaJ1Deriv")
    a("")
    for o in HEADER_OPTS:
        a(o)
    a("")
    a("open Real")
    a("")
    a("noncomputable section")
    a(f"namespace {ns}")
    a("")
    for j in range(1, jmax + 1):
        a(emit_dterm(ai, bi, j))
        a("")
    if with_sum is not None:
        dlo_c, dhi_c = with_sum
        _match_fns(A, a, [('ploF', 0), ('phiF', 1)], brackets, jmax)
        a(f"theorem deriv_box (σ t : ℝ) (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)})")
        a(f"    (ht : t ∈ Set.Icc {lit(TLO)} {lit(THI)}) :")
        a(f"    (∑ j ∈ Finset.range 50, OnlineZetaJ1Deriv.simDerivTerm j σ t)")
        a(f"      ∈ Set.Icc {lit(dlo_c)} {lit(dhi_c)} := by")
        a("  have hterm : ∀ j ∈ Finset.range 50,")
        a("      OnlineZetaJ1Deriv.simDerivTerm j σ t ∈ Set.Icc (ploF j) (phiF j) := by")
        a("    intro j hj")
        a("    fin_cases hj")
        a("    · simp only [ploF, phiF]")
        a("      simp only [OnlineZetaJ1Deriv.simDerivTerm]")
        a("      have h1 : Real.log ((↑(0:ℕ):ℝ) + 1) = 0 := by simp")
        a("      rw [h1]")
        a("      simp only [mul_zero, zero_mul]")
        a("      refine ⟨?_, ?_⟩ <;> norm_num")
        for j in range(1, jmax + 1):
            a(f"    · simp only [ploF, phiF]")
            a(f"      exact dterm_{j} σ t hσ ht")
        a(f"  have hsum1 : (∑ j ∈ Finset.range 50, ploF j) = {lit(dlo_c)} := by")
        a("    norm_num [ploF, Finset.sum_range_succ]")
        a(f"  have hsum2 : (∑ j ∈ Finset.range 50, phiF j) = {lit(dhi_c)} := by")
        a("    norm_num [phiF, Finset.sum_range_succ]")
        a("  refine Set.Icc_subset_Icc ?_ ?_")
        a("    (OnlineZetaArcPiece.sum_mem_Icc (Finset.range 50)")
        a("      (fun j => OnlineZetaJ1Deriv.simDerivTerm j σ t) ploF phiF")
        a("      (fun j hj => hterm j hj))")
        a("  · exact le_of_eq hsum1.symm")
        a("  · exact le_of_eq hsum2")
        a("")
    a(f"end {ns}")
    return "\n".join(A) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cover', default='/tmp/imcells_gap.json')
    ap.add_argument('--mode', choices=['edge', 'derivbox'], default='edge')
    ap.add_argument('--cell', type=int, default=None)
    ap.add_argument('--jmax', type=int, default=K - 1)
    ap.add_argument('--out', default=OUT)
    ap.add_argument('--suffix', default='')
    ap.add_argument('--no-sum', action='store_true',
                    help='emit term theorems only (smoke tests)')
    args = ap.parse_args()
    cells = json.load(open(args.cover))
    if args.mode == 'edge':
        idxs = [args.cell] if args.cell is not None else list(range(len(cells)))
        for idx in idxs:
            ai, bi = cells[idx][0], cells[idx][1]
            with_sum = None
            if not args.no_sum and args.jmax == K - 1:
                with_sum = C4.edge_cell(ai, bi)[:2]
            text = emit_edge_module(idx, ai, bi, args.jmax, with_sum)
            path = os.path.join(args.out,
                                f"OnlineZetaJ1Edge{idx:03d}{args.suffix}.lean")
            with open(path, 'w') as f:
                f.write(text)
            print(f"wrote {path} ({len(text.splitlines())} lines)")
    else:
        ai, bi = cells[0][0], cells[-1][1]
        with_sum = None
        if not args.no_sum and args.jmax == K - 1:
            dlo, dhi, _box = C4.deriv_cell(ai, bi)
            with_sum = (dlo, dhi)
        text = emit_deriv_box_module(ai, bi, args.jmax, with_sum)
        path = os.path.join(args.out, f"OnlineZetaJ1DerivBox{args.suffix}.lean")
        with open(path, 'w') as f:
            f.write(text)
        print(f"wrote {path} ({len(text.splitlines())} lines)")


if __name__ == '__main__':
    main()