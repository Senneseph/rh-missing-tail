import RhAttack.OnlineZetaAnnulusBound
import RhAttack.OnlineZetaJ1Band

open Complex OnlineZetaDiskGeom OnlineZetaJ1Band

namespace OnlineZetaMpinGap

/-- **GAP floor at the annulus inner radius.**  `704/100 ≤ Real.sqrt (Rin ^ 2 - 1 / 4)`,
via `Real.le_sqrt` at `Rin > 6.97`. -/
lemma sqrt_gap_ge_704 :
    (704 : ℝ) / 100 ≤ Real.sqrt (Rin ^ 2 - 1 / 4) := by
  have hb : (0 : ℝ) ≤ Rin ^ 2 - 1 / 4 := by
    have hRin : (1 / 2 : ℝ) ≤ Rin := by dsimp [Rin, etaBand]; linarith [R_gt_7]
    nlinarith
  refine (Real.le_sqrt (by norm_num) hb).mpr ?_
  have hR709 : (709 : ℝ) / 100 ≤ R := by
    dsimp [R, Δ]
    have h2 : (708 : ℝ) / 100 ≤ Real.sqrt (1 / 4 + T02 ^ 2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num [T02, T0])
    linarith
  have hRin2 : (706 : ℝ) / 100 ≤ Rin := by dsimp [Rin, etaBand]; linarith
  have h2 : ((706 : ℝ) / 100) ^ 2 ≤ Rin ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (by norm_num) hRin2
  have hnum : ((704 : ℝ) / 100) ^ 2 + 1 / 4 ≤ ((706 : ℝ) / 100) ^ 2 := by norm_num
  linarith

/-- **Annulus GAP case-split.**  For `0 < Re s ≤ 1` and `R - 3/100 ≤ ‖s - C‖`
(the assembly annulus, inner radius `Rin = R - 3/100`), `|Im s - T02| ≥
√(Rin²−1/4) ≥ 704/100`, so `Im s ≤ 3/100` or `1411/100 ≤ Im s`. -/
lemma im_le_or_ge_of_annulus {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hlo : R - 3 / 100 ≤ ‖s - C‖) :
    s.im ≤ 3 / 100 ∨ (1411 : ℝ) / 100 ≤ s.im := by
  have hgap := OnlineZetaAnnulusBound.abs_im_sub_T02_ge hσ0 hσ1 (by
    dsimp [Rin, etaBand] at *; linarith [hlo])
  have hfloor : (704 : ℝ) / 100 ≤ |s.im - T02| := le_trans sqrt_gap_ge_704 hgap
  have hT02 : T02 = 707 / 100 := by norm_num [T02, T0]
  rw [hT02] at hfloor
  rcases le_abs.mp hfloor with h | h
  · right; linarith
  · left; linarith

end OnlineZetaMpinGap
