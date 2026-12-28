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
import RhAttack.OnlineZetaJ1Band
import RhAttack.OnlineZetaJ1Annulus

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

open OnlineZetaJ1Band (Rin)

/-- Zeros of `ffun` inside the closed disk `D(C, |R|)` lie strictly inside
the inner radius: the annulus `R - 3/100 ≤ ‖z - C‖ ≤ R + 3/100` is zero-free
(J1 annulus nonvanishing), so a zero in the disk cannot reach `R - 3/100`. -/
lemma norm_sub_C_lt_of_ffun_eq_zero_of_mem_closedBall
    {u : ℂ} (hu0 : OnlineZetaPoleRemoved.ffun u = 0)
    (hu : u ∈ closedBall C |R|) : ‖u - C‖ < R - 3 / 100 := by
  by_contra h
  have hge : R - 3 / 100 ≤ ‖u - C‖ := not_lt.mp h
  have hle : ‖u - C‖ ≤ R := by
    have := Metric.mem_closedBall.mp hu
    rwa [Complex.dist_eq, abs_of_pos R_pos] at this
  exact OnlineZetaJ1Annulus.ffun_nonzero_annulus hge (le_trans hle (by linarith)) hu0

/-- Points of the divisor support are zeros of `ffun`: the divisor of an
entire function records vanishing orders, which are nonzero only at zeros. -/
lemma ffun_eq_zero_of_mem_divisor_support
    {u : ℂ} (hu : u ∈ (divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|)).support) :
    OnlineZetaPoleRemoved.ffun u = 0 := by
  have hDn0 : divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|) u ≠ 0 :=
    Function.mem_support.mp hu
  have huU : u ∈ closedBall C |R| :=
    (divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|)).supportWithinDomain hu
  have hDval : divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|) u
      = ((analyticOrderAt OnlineZetaPoleRemoved.ffun u).map (↑)).untop₀ :=
    (OnlineZetaPoleRemoved.ffun_analyticOnNhd _).divisor_apply huU
  by_contra hfz
  have horn : analyticOrderAt OnlineZetaPoleRemoved.ffun u = 0 :=
    (AnalyticAt.analyticOrderAt_eq_zero
      (OnlineZetaPoleRemoved.ffun_analyticOnNhd _ u huU)).mpr hfz
  rw [hDval, horn] at hDn0
  simp at hDn0

/-- Divisor support points lie strictly inside the inner radius `R - 3/100`. -/
lemma norm_sub_C_lt_of_mem_divisor_support
    {u : ℂ} (hu : u ∈ (divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|)).support) :
    ‖u - C‖ < R - 3 / 100 :=
  norm_sub_C_lt_of_ffun_eq_zero_of_mem_closedBall
    (ffun_eq_zero_of_mem_divisor_support hu)
    ((divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|)).supportWithinDomain hu)

/-- The divisor of the entire function `ffun` is nonnegative everywhere:
inside the disk it is a vanishing order, outside it is zero. -/
lemma divisor_ffun_nonneg (u : ℂ) :
    0 ≤ divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|) u := by
  by_cases huU : u ∈ closedBall C |R|
  · rw [(OnlineZetaPoleRemoved.ffun_analyticOnNhd _).divisor_apply huU]
    have h : ∀ b : ℕ∞, (0 : ℤ) ≤ (b.map (↑)).untop₀ := by
      intro b
      cases b with
      | top => simp
      | coe n => simp
    exact h _
  · rw [MeromorphicOn.divisor_def, if_neg fun h => huU h.2]

/-- **D16b termwise Jensen comparison.**  Every divisor term of `ffun` on
`D(C, |R|)` dominates the constant weight `log (R / Rin)`: the support points
are zeros lying strictly inside `Rin`, so `log (R / ‖C - u‖) > log (R / Rin)`,
and the divisor is nonnegative. -/
lemma divisor_mul_log_ge (u : ℂ) :
    (divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|) u : ℝ)
        * Real.log (R / OnlineZetaJ1Band.Rin)
    ≤ divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|) u
        * Real.log (R * ‖C - u‖⁻¹) := by
  by_cases hdu : divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|) u = 0
  · simp [hdu]
  · have hu : u ∈ (divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|)).support :=
      Function.mem_support.mpr hdu
    have hlt : ‖u - C‖ < R - 3 / 100 :=
      norm_sub_C_lt_of_mem_divisor_support hu
    have hCne : u ≠ C := by
      intro hcontra
      have hzu : OnlineZetaPoleRemoved.ffun u = 0 :=
        ffun_eq_zero_of_mem_divisor_support hu
      rw [hcontra] at hzu
      exact ffun_C_ne_zero hzu
    have hnorm : (0 : ℝ) < ‖C - u‖ := by
      rw [norm_pos_iff]
      intro h
      exact Ne.symm hCne (sub_eq_zero.mp h)
    have hkey : Real.log (R / OnlineZetaJ1Band.Rin)
        < Real.log (R * ‖C - u‖⁻¹) := by
      have h1 : R / OnlineZetaJ1Band.Rin < R * ‖C - u‖⁻¹ := by
        rw [← div_eq_mul_inv, div_lt_div_iff₀ OnlineZetaJ1Band.Rin_pos hnorm]
        have hlt' : ‖C - u‖ < OnlineZetaJ1Band.Rin := by
          rw [norm_sub_rev]
          exact hlt
        exact mul_lt_mul_of_pos_left hlt' R_pos
      exact Real.log_lt_log (div_pos R_pos OnlineZetaJ1Band.Rin_pos) h1
    have hpos : (0 : ℝ) < divisor OnlineZetaPoleRemoved.ffun (closedBall C |R|) u :=
      Int.cast_pos.mpr (lt_of_le_of_ne (divisor_ffun_nonneg u) (Ne.symm hdu))
    exact le_of_lt (mul_lt_mul_of_pos_left hkey hpos)

end OnlineZetaJensen
