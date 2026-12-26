/- NO RH CLAIM. Phase 3 N1 setup: the pole-removed zeta.

Mathlib's `riemannZeta` is analytic on `ℂ ∖ {1}` but has a simple pole at
`s = 1` with residue `1` (`HurwitzZeta.hurwitzZetaEven_residue_one`), and
the regular part `ζ s - 1 / (s - 1) / Gammaℝ s` is differentiable at `1`
(`HurwitzZeta.differentiableAt_hurwitzZetaEven_sub_one_div`).

This module defines
  `Gfun s = riemannZeta s - 1 / (s - 1) / Gammaℝ s`   (regular part),
  `ffun  s = (s - 1) * Gfun s + (Gammaℝ s)⁻¹`,
and proves:
  - `ffun` is entire (differentiable everywhere, hence analytic);
  - `ffun s = (s - 1) * riemannZeta s` for `s ≠ 1`;
  - `ffun 1 = 1` (the residue is `1`);
  - `meromorphicOrderAt ffun x ≠ ⊤` everywhere (identity theorem: a
    local zero of `ffun` would force `ffun ≡ 0`, contradicting `ffun 1 = 1`);
  - `1 ∉ sphere C R` (the pole sits strictly inside the disk, at distance
    exactly `Δ = 1/100` from the center);
  - the N1 engine equation: the circular argument principle for `ffun` on
    the disk circle,
    `(∮ z in C(C, |R|), deriv ffun z / ffun z)
       = 2πi * zeroCount C |R| ffun`,
    assembled from `OnlineZetaDisk.countZerosDisk` with
    `OnlineZetaCircleNonzero.zeta_nonzero_circle` (N2) for the
    boundary nonvanishing.

Together with `zeta_nonzero_circle`, this reduces the disk count (N1) to
the single remaining task of evaluating `zeroCount C |R| ffun`.

Every constant is an exact rational replayed by `norm_num`/`linarith`;
nothing is proved by float arithmetic.  No `sorry`, no `admit`, no new
axioms. -/
import Mathlib
import RhAttack.OnlineZetaDisk
import RhAttack.OnlineZetaDiskGeom
import RhAttack.OnlineZetaArcMain
import RhAttack.OnlineZetaCircleNonzero

open Real Complex Filter Topology OnlineZetaDiskGeom

noncomputable section
namespace OnlineZetaPoleRemoved

/-! ## 1. the pole-removed zeta -/

/-- The regular part of `ζ` at `s = 1`: `ζ` minus its simple pole term
`1 / (s - 1) / Gammaℝ s`. -/
def Gfun : ℂ → ℂ := fun s => riemannZeta s - 1 / (s - 1) / Complex.Gammaℝ s

/-- The pole-removed zeta: entire, equal to `(s - 1) * ζ s` off `{1}`,
with value `1` at `s = 1`. -/
def ffun : ℂ → ℂ := fun s => (s - 1) * Gfun s + (Complex.Gammaℝ s)⁻¹

lemma Gfun_diffAt (s : ℂ) : DifferentiableAt ℂ Gfun s := by
  by_cases hs : s = 1
  · subst hs
    have h := HurwitzZeta.differentiableAt_hurwitzZetaEven_sub_one_div
      (0 : UnitAddCircle)
    convert h using 1
    ext t
    simp [Gfun, ← HurwitzZeta.hurwitzZetaEven_zero]
  · have h1 : DifferentiableAt ℂ riemannZeta s := by
      have h := HurwitzZeta.differentiableAt_hurwitzZetaEven
        (0 : UnitAddCircle) hs
      rwa [HurwitzZeta.hurwitzZetaEven_zero] at h
    have h2 : DifferentiableAt ℂ (fun t : ℂ => 1 / (t - 1) / Complex.Gammaℝ t)
        s := by
      have h3 : DifferentiableAt ℂ (fun t : ℂ => (t - 1)⁻¹) s :=
        (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).inv
          (sub_ne_zero.mpr hs)
      have h5 : (fun t : ℂ => 1 / (t - 1) / Complex.Gammaℝ t)
          = (fun t : ℂ => (t - 1)⁻¹) * (fun t => (Complex.Gammaℝ t)⁻¹) := by
        funext t
        simp only [div_eq_mul_inv, Pi.mul_apply, one_mul]
      rw [h5]
      exact h3.mul Complex.differentiable_Gammaℝ_inv.differentiableAt
    exact h1.sub h2

lemma ffun_diffAt (s : ℂ) : DifferentiableAt ℂ ffun s :=
  ((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).mul
    (Gfun_diffAt s)).add Complex.differentiable_Gammaℝ_inv.differentiableAt

lemma ffun_analyticOnNhd (U : Set ℂ) : AnalyticOnNhd ℂ ffun U :=
  ((Differentiable.differentiableOn ffun_diffAt).analyticOnNhd isOpen_univ).mono
    (Set.subset_univ U)

lemma ffun_one : ffun 1 = 1 := by
  simp [ffun, Complex.Gammaℝ_one]

lemma ffun_eq_off_one {s : ℂ} (hs : s ≠ 1) : ffun s = (s - 1) * riemannZeta s := by
  have h1 : (s - 1) * (1 / (s - 1) / Complex.Gammaℝ s) = (Complex.Gammaℝ s)⁻¹ := by
    rw [one_div, div_eq_mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]
  simp only [ffun, Gfun, mul_sub, h1]
  ring

lemma ffun_zero : ffun 0 = 1 / 2 := by
  rw [ffun_eq_off_one (by norm_num : (0 : ℂ) ≠ 1)]
  rw [riemannZeta_zero]
  norm_num

/-! ## 2. no infinite order: the identity theorem -/

lemma ffun_meromorphicOrderAt_ne_top (x : ℂ) : meromorphicOrderAt ffun x ≠ ⊤ := by
  intro h
  rw [meromorphicOrderAt_eq_top_iff] at h
  -- `h : ∀ᶠ z in 𝓝[≠] x, ffun z = 0`.  Then `ffun` vanishes frequently near `x`,
  -- so by the identity theorem `ffun ≡ 0`, contradicting `ffun 1 = 1`.
  have hf : ∃ᶠ z in 𝓝[≠] x, ffun z = 0 := Filter.Eventually.frequently h
  have hz : Set.EqOn ffun 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (ffun_analyticOnNhd Set.univ) isPreconnected_univ (Set.mem_univ x) hf
  have h1 : ffun 1 = 0 := by simpa using hz (Set.mem_univ 1)
  rw [ffun_one] at h1
  exact one_ne_zero h1

/-! ## 3. the pole sits strictly inside the disk -/

lemma one_notMem_sphere : (1 : ℂ) ∉ Metric.sphere C R := by
  intro h
  have hd : ‖(1 : ℂ) - C‖ = R := by
    rw [← Complex.dist_eq]
    exact Metric.mem_sphere.mp h
  have hsq : ‖(1 : ℂ) - C‖ ^ 2 = 502349 / 10000 := by
    have e : (1 : ℂ) - C = ⟨1 / 2, -(707 / 100)⟩ := by
      apply Complex.ext <;> simp [C, T02, T0] <;> norm_num
    rw [← Complex.normSq_eq_norm_sq, e, Complex.normSq_apply]
    norm_num
  have hR2 : (502349 / 10000 : ℝ) < R ^ 2 := by
    rw [OnlineZetaArcMain.R_sq_expand]
    have hs : (0 : ℝ) < Real.sqrt (502349 / 10000) :=
      Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hR' : R ^ 2 = 502349 / 10000 := by
    rw [← hd, hsq]
  linarith

/-! ## 4. the N1 engine equation (argument principle for `ffun`) -/

theorem circleIntegral_logDeriv_ffun (hR : 0 < R) :
    (∮ z in C(C, |R|), deriv ffun z / ffun z)
      = (2 * Real.pi * Complex.I : ℂ) * (zeroCount C |R| ffun : ℂ) :=
  countZerosDisk C R hR ffun
    (ffun_analyticOnNhd (Metric.closedBall C |R|))
    (fun z hz => by
      have hz' : z ∈ Metric.sphere C R := by rwa [abs_of_pos hR] at hz
      have hz1 : z ≠ 1 := fun hh => one_notMem_sphere (by rw [← hh]; exact hz')
      rw [ffun_eq_off_one hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1)
        (OnlineZetaCircleNonzero.zeta_nonzero_circle z hz'))
    (fun u _ => ffun_meromorphicOrderAt_ne_top u)

end OnlineZetaPoleRemoved
