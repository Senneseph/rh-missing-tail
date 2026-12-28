/-
NO RH CLAIM. D16a: Jensen wiring for the disk count.

Part of the D16 chain (docs/ONLINE-FORMALIZATION-SCOPE.md): the Jensen
formula `AnalyticOnNhd.circleAverage_log_norm` (Mathlib
Analysis/Complex/JensenFormula.lean:377) applied to `ffun` on the disk
`D(C, R)`, giving the circular mean of `log‖ffun‖` as the
divisor-weighted zero sum plus the centre value.  The centre `C` is the
J2 point `C0` where `ffun C ≠ 0` (OnlineZetaC0Nonzero).  NO RH CLAIM.
-/
import Mathlib
import RhAttack.OnlineZetaPoleRemoved
import RhAttack.OnlineZetaFFunCBase
import RhAttack.OnlineZetaC0Nonzero
import RhAttack.OnlineZetaDiskGeom

open Complex Set Filter MeromorphicOn Metric BigOperators
open scoped Topology

namespace OnlineZetaJensen

open OnlineZetaDiskGeom (C R T02 T0 Δ R_pos)
open OnlineZetaFFunCBase (C0)

/-- The disk centre `C` (DiskGeom) is the J2 point `C0` (FFunCBase). -/
lemma C_eq_C0 : C = C0 := by
  apply Complex.ext
  · norm_num [C, C0, T02, T0]
  · norm_num [C, C0, T02, T0]

/-- `ffun` is nonzero at the disk centre (J2). -/
lemma ffun_C_ne_zero : OnlineZetaPoleRemoved.ffun C ≠ 0 := by
  rw [C_eq_C0]
  exact OnlineZetaC0Nonzero.ffun_C0_ne_zero

/-- The radius is nonzero. -/
lemma R_ne_zero : (R : ℝ) ≠ 0 := ne_of_gt R_pos

/-- **D16a: Jensen wiring.**  The circular mean of `log‖ffun‖` on `D(C, R)`
equals the divisor-weighted zero sum plus the centre value. -/
lemma circleAverage_log_norm_ffun :
    Real.circleAverage (fun s => Real.log ‖OnlineZetaPoleRemoved.ffun s‖) C R
      = ∑ᶠ u, divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|) u
          * Real.log (R * ‖C - u‖⁻¹) + Real.log ‖OnlineZetaPoleRemoved.ffun C‖ := by
  apply AnalyticOnNhd.circleAverage_log_norm R_ne_zero
  · exact OnlineZetaPoleRemoved.ffun_analyticOnNhd _
  · exact ffun_C_ne_zero

/-- The subtracted form: `A := circleAverage − log‖ffun C‖` equals the
divisor sum. -/
lemma circleAverage_sub_log_norm_ffun :
    Real.circleAverage (fun s => Real.log ‖OnlineZetaPoleRemoved.ffun s‖) C R
      - Real.log ‖OnlineZetaPoleRemoved.ffun C‖
    = ∑ᶠ u, divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|) u
        * Real.log (R * ‖C - u‖⁻¹) := by
  rw [circleAverage_log_norm_ffun]
  ring

end OnlineZetaJensen
