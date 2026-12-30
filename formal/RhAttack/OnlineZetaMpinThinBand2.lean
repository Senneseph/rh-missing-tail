import RhAttack.OnlineZetaMpinThinBand
import RhAttack.OnlineZetaDiskGeom
import RhAttack.OnlineZetaPoleRemoved

open Complex OnlineZetaDiskGeom

namespace OnlineZetaMpinThinBand2

/-- **Thin-band absolute m-pinning.**  For `0 < Re s ≤ 93/100` and
`|Im s| ≤ 3/100`, `‖ffun s‖ ≥ 7/100000`.

The thin-band relative bound `‖ffun s‖ ≥ (1/1000)·‖s - 1‖` and
`‖s - 1‖ ≥ 1 - s.re ≥ 7/100` (via `(s - 1).re = s.re - 1` and
`abs_re_le_norm`); the pole `s = 1` is excluded by `Re s ≤ 93/100 < 1`. -/
lemma norm_ffun_ge_thin_band_abs {s : ℂ} (hs : 0 < s.re)
    (hσ : s.re ≤ (93 : ℝ) / 100) (ht : |s.im| ≤ 3 / 100) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥ (7 : ℝ) / 100000 := by
  have h1 : s ≠ 1 := by
    intro h
    rw [h] at hσ
    norm_num at hσ
  have hsub : (7 : ℝ) / 100 ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = s.re - 1 := by simp
    have hle : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    rw [hre] at hle
    have h4 : (s.re - 1 : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos h4] at hle
    linarith
  have h := OnlineZetaMpinThinBand.norm_ffun_ge_thin_band hs hσ ht h1
  calc (7 : ℝ) / 100000 = (1 / 1000) * (7 / 100) := by norm_num
    _ ≤ (1 / 1000) * ‖s - 1‖ := mul_le_mul_of_nonneg_left hsub (by norm_num)
    _ ≤ ‖OnlineZetaPoleRemoved.ffun s‖ := h

end OnlineZetaMpinThinBand2
