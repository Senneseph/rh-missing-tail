/- D16d-numeric-9: parametric D-pinning via the Cauchy estimate.
   `norm_deriv_le_of_forall_mem_sphere_norm_le` gives
   `‖deriv hfun t‖ ≤ C / alphaStrip` whenever `‖hfun‖ ≤ C` on the
   sphere of radius `alphaStrip` around `t`.  Parametric in `C`. -/
import RhAttack.OnlineZetaJ3H
import RhAttack.OnlineZetaAnnulusBound

open Complex OnlineZetaDiskGeom OnlineZetaJ3H

namespace OnlineZetaMpinD

/-- **D-pinning (parametric).**  If `‖hfun‖ ≤ C` on every sphere of
radius `alphaStrip` around the strip, then `‖deriv hfun t‖ ≤ C / alphaStrip`
for `|Im t| < alphaStrip`. -/
lemma deriv_hfun_norm_le_of_hfun_bdd {C : ℝ}
    (hC : ∀ (t : ℂ), |t.im| < alphaStrip →
      ∀ z ∈ Metric.sphere t alphaStrip, ‖hfun z‖ ≤ C)
    (hd : ∀ (t : ℂ), |t.im| < alphaStrip →
      DiffContOnCl ℂ hfun (Metric.ball t alphaStrip))
    (hα : 0 < alphaStrip) {t : ℂ} (ht : |t.im| < alphaStrip) :
    ‖deriv hfun t‖ ≤ C / alphaStrip :=
  norm_deriv_le_of_forall_mem_sphere_norm_le hα (hd t ht) (hC t ht)

/-- **`hfun` bound from `ffun` bounds.**  If `‖ffun‖ ≤ B` on the images
of `circleZ` and `circleW` on the strip sphere, then `‖hfun‖ ≤ B²`. -/
lemma norm_hfun_le_of_ffun_bdd {B : ℝ}
    (hB : ∀ (t : ℂ), |t.im| < alphaStrip →
      ∀ z ∈ Metric.sphere t alphaStrip,
        ‖OnlineZetaPoleRemoved.ffun (circleZ z)‖ ≤ B ∧
        ‖OnlineZetaPoleRemoved.ffun (circleW z)‖ ≤ B) {t : ℂ}
    (ht : |t.im| < alphaStrip) {z : ℂ} (hz : z ∈ Metric.sphere t alphaStrip) :
    ‖hfun z‖ ≤ B * B := by
  rw [hfun, norm_mul]
  have h := hB t ht z hz
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) h.1
  exact mul_le_mul h.1 h.2 (norm_nonneg _) hB0

/-- **D-pinning from `ffun` bounds.**  Combining the two: `‖deriv hfun t‖ ≤ B² / alphaStrip`. -/
lemma deriv_hfun_norm_le_of_ffun_bdd {B : ℝ}
    (hB : ∀ (t : ℂ), |t.im| < alphaStrip →
      ∀ z ∈ Metric.sphere t alphaStrip,
        ‖OnlineZetaPoleRemoved.ffun (circleZ z)‖ ≤ B ∧
        ‖OnlineZetaPoleRemoved.ffun (circleW z)‖ ≤ B)
    (hd : ∀ (t : ℂ), |t.im| < alphaStrip →
      DiffContOnCl ℂ hfun (Metric.ball t alphaStrip))
    (hα : 0 < alphaStrip) {t : ℂ} (ht : |t.im| < alphaStrip) :
    ‖deriv hfun t‖ ≤ B * B / alphaStrip :=
  deriv_hfun_norm_le_of_hfun_bdd (C := B * B)
    (fun _t _ht _z _hz => norm_hfun_le_of_ffun_bdd hB _ht _hz) hd hα ht

end OnlineZetaMpinD
