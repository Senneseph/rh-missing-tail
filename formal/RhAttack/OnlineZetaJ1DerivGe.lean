/- NO RH CLAIM. Quantitative sibling of `OnlineZetaJ1Deriv.etaEuler_im_pos_of_edge`:
it keeps the exact increment bound `e + d · (t − a) ≤ im`, which the N1 disk-count
wiring needs (the engine-error contradiction requires a NUMERIC lower bound on
`‖etaEuler‖`, not just positivity).  Lives in its own module so the landed
DerivBox / EdgeW / GapIm chain is not invalidated. -/
import Mathlib
import RhAttack.OnlineZetaJ1Deriv

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 3200000

open Real Complex

noncomputable section

namespace OnlineZetaJ1DerivGe

/-- Quantitative edge mechanism: if the t-derivative of
`(etaEuler (σ+·I) 50).im` is `≥ d` on `(a, t)` and `im ≥ e` at the left
endpoint `a`, then `im ≥ e + d · (t − a)` at `t`. -/
lemma etaEuler_im_ge_of_edge {σ e d a t : ℝ} (hab : a ≤ t)
    (hge : ∀ u ∈ Set.Ioo a t, d ≤ OnlineZetaJ1Deriv.simDerivSum σ u)
    (hedge : e ≤ (OnlineZetaEta6.etaEuler ((σ:ℂ) + (a:ℂ) * Complex.I) 50).im) :
    e + d * (t - a) ≤
      (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).im := by
  have h1 := OnlineZetaJ1Deriv.etaEuler_im_sub_ge hab hge
  linarith

end OnlineZetaJ1DerivGe
