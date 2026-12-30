import RhAttack.OnlineZetaMpinHighBand
import RhAttack.OnlineZetaDiskGeom

open Complex OnlineZetaDiskGeom

namespace OnlineZetaMpinHighBand2

/-- **High-band absolute m-pinning.**  For `s ∈ Metric.sphere C R`, `0 < Re s ≤ 1`
and `T0 ≤ Im s`, `‖ffun s‖ ≥ 707/100000`.

The high-band relative bound `‖ffun s‖ ≥ (1/2000)·‖s - 1‖` and
`‖s - 1‖ ≥ |s.im - 1.im| = s.im ≥ T0 = 14.14` via `abs_im_le_norm`. -/
lemma norm_ffun_ge_high_band_abs {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (hσ : 0 < s.re) (hσ1 : s.re ≤ 1) (him : T0 ≤ s.im) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥ (707 : ℝ) / 100000 := by
  have h1 : s ≠ 1 := by
    intro h
    rw [h] at him
    norm_num [T0] at him
  have hsub : (707 : ℝ) / 50 ≤ ‖s - 1‖ := by
    have hle : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    have him' : (s - 1).im = s.im := by simp
    rw [him'] at hle
    rw [abs_of_nonneg (by linarith [T0_pos] : (0 : ℝ) ≤ s.im)] at hle
    have hT0 : T0 = 14.14 := OnlineZetaDiskGeom.T0_eq
    have h14 : (707 : ℝ) / 50 = 14.14 := by norm_num
    have hle2 : (707 : ℝ) / 50 ≤ s.im := by rw [h14, ← hT0]; exact him
    linarith
  have h := OnlineZetaMpinHighBand.norm_ffun_ge_high_band hs hσ hσ1 him h1
  calc (707 : ℝ) / 100000 = (1 / 2000) * (707 / 50) := by norm_num
    _ ≤ (1 / 2000) * ‖s - 1‖ := mul_le_mul_of_nonneg_left hsub (by norm_num)
    _ ≤ ‖OnlineZetaPoleRemoved.ffun s‖ := h

end OnlineZetaMpinHighBand2
