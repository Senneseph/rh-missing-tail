import Mathlib

/-
Contour-shift Fourier-coefficient decay (J3 machinery; ported from
scripts/rh/validated/contour_shift_fourier_decay.lean into the formal/ build
2026-12-27; originally validated in /tmp).

**NO RH CLAIM.**  Validated Lean mechanism for exponential decay of Fourier-mode
integrals of a `2π`-periodic function analytic and bounded on a strip.  This is the
key estimate controlling the trapezoid-rule aliasing error in the J3 certified
quadrature of `circleAverage (log ‖ffun‖)` (N1 disk count).

Route: shift the contour of the mode-k integral over `[0,2π]` down to `Im t = -α'`
via Cauchy–Goursat on the rectangle with corners `0` and `2π - α'I`; the two vertical
sides cancel by `2π`-periodicity and the bottom edge picks up the factor `e^{-kα'}`.

Verified: `#print axioms` returns only `[propext, Classical.choice, Quot.sound]`
(no `sorry`, no new axioms).  Pinned Mathlib v4.33.1.
-/
open Complex Real Set Filter Topology intervalIntegral

noncomputable section

namespace J3Shift

/-- The strip `|Im t| < α`. -/
def strip (α : ℝ) : Set ℂ := {z | |z.im| < α}

/-- **Contour-shift bound (downward shift, `k ≥ 0`).**  For a `2π`-periodic function `g`
analytic and bounded by `M` on the strip `|Im t| < α`, the Fourier-mode integral
`∫₀^{2π} g(t) e^{-ikt} dt` is bounded by `2π·M·e^{-kα'}` for every `0 ≤ α' < α`.
This is the exponential Fourier-coefficient decay used to control the trapezoid
aliasing error in the J3 certified quadrature.  NO RH CLAIM. -/
theorem norm_integral_exp_mul_le {g : ℂ → ℂ} {α M α' : ℝ}
    (hα' : 0 ≤ α') (hα'l : α' < α)
    (han : AnalyticOnNhd ℂ g (strip α))
    (hper : ∀ t : ℂ, g (t + (2 * π : ℝ)) = g t)
    (hbd : ∀ z ∈ strip α, ‖g z‖ ≤ M)
    (k : ℕ) :
    ‖∫ x in (0 : ℝ)..(2 * π), g (x : ℂ) * exp (-(k : ℂ) * (x : ℂ) * I)‖
      ≤ (2 * π) * M * Real.exp (-(k : ℝ) * α') := by
  set F : ℂ → ℂ := fun t => g t * exp (-(k : ℂ) * t * I) with hFdef
  have h0pi : (0 : ℝ) ≤ 2 * π := by linarith [Real.pi_pos]
  have hna' : -α' ≤ (0 : ℝ) := by linarith
  -- the exp factor is globally continuous / differentiable (entire composition)
  have hexp_cont : Continuous (fun t : ℂ => exp (-(k : ℂ) * t * I)) :=
    continuous_exp.comp (by fun_prop)
  have hexp_diff : Differentiable ℂ (fun t : ℂ => exp (-(k : ℂ) * t * I)) :=
    differentiable_exp.comp (by fun_prop)
  -- F inherits the 2π-periodicity (real period)
  have hFper : ∀ t : ℂ, F (t + (2 * π : ℝ)) = F t := by
    intro t
    simp only [hFdef]
    rw [hper t]
    congr 1
    have hdist : (-(k : ℂ) * (t + (2 * π : ℝ)) * I : ℂ)
        = (-(k : ℂ) * t * I) + (-(k : ℂ) * (2 * π : ℝ) * I) := by ring
    rw [hdist, Complex.exp_add]
    have hone : exp (-(k : ℂ) * (2 * π : ℝ) * I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨-(k : ℤ), ?_⟩
      push_cast
      ring
    rw [hone, mul_one]
  -- F is continuous on the whole strip
  have hF_cont_strip : ContinuousOn F (strip α) :=
    ContinuousOn.mul han.continuousOn hexp_cont.continuousOn
  -- the rectangle's imaginary parts lie in [-α', 0], hence inside the strip
  have hstrip_rect : ∀ p ∈ Set.uIcc (0 : ℝ) (2 * π) ×ℂ Set.uIcc (0 : ℝ) (-α'),
      |p.im| < α := by
    intro p hp
    rw [mem_reProdIm] at hp
    obtain ⟨_, hip⟩ := hp
    have hUI : Set.uIcc (0 : ℝ) (-α') = Set.Icc (-α') 0 := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hna']
    rw [hUI, Set.mem_Icc] at hip
    obtain ⟨hlo, hhi⟩ := hip
    rw [abs_of_nonpos hhi]
    linarith
  -- ContinuousOn on the closed rectangle (the lemma's exact set)
  have hcont : ContinuousOn F (Set.uIcc (0 : ℝ) (2 * π) ×ℂ Set.uIcc (0 : ℝ) (-α')) :=
    ContinuousOn.mul (han.continuousOn.mono hstrip_rect) hexp_cont.continuousOn
  -- DifferentiableOn on the open rectangle (the lemma's exact min/max set)
  have hdiff : DifferentiableOn ℂ F
      (Set.Ioo (min (0 : ℝ) (2 * π)) (max (0 : ℝ) (2 * π))
        ×ℂ Set.Ioo (min (0 : ℝ) (-α')) (max (0 : ℝ) (-α'))) := by
    have hsub : ∀ p ∈ Set.Ioo (0 : ℝ) (2 * π) ×ℂ Set.Ioo (-α') (0 : ℝ), |p.im| < α := by
      intro p hp
      rw [mem_reProdIm] at hp
      obtain ⟨_, hip⟩ := hp
      rw [Set.mem_Ioo] at hip
      obtain ⟨hlo, hhi⟩ := hip
      rw [abs_of_neg hhi]
      linarith
    have h1 : min (0 : ℝ) (2 * π) = 0 := min_eq_left h0pi
    have h2 : max (0 : ℝ) (2 * π) = 2 * π := max_eq_right h0pi
    have h3 : min (0 : ℝ) (-α') = -α' := min_eq_right hna'
    have h4 : max (0 : ℝ) (-α') = 0 := max_eq_left hna'
    rw [h1, h2, h3, h4]
    exact DifferentiableOn.mul (han.differentiableOn.mono hsub) hexp_diff.differentiableOn
  -- Cauchy-Goursat on the rectangle with corners ⟨0,0⟩ and ⟨2π, -α'⟩
  have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (⟨(2 * π : ℝ), (-α' : ℝ)⟩ : ℂ) hcont hdiff
  -- the two vertical sides cancel by 2π-periodicity of F
  have hside : (∫ y in (0 : ℝ)..(-α'), F ((2 * π : ℝ) + (y : ℂ) * I))
      = ∫ y in (0 : ℝ)..(-α'), F ((0 : ℝ) + (y : ℂ) * I) := by
    refine integral_congr (fun y _ => ?_)
    have h1 : F ((2 * π : ℝ) + (y : ℂ) * I) = F ((y : ℂ) * I) := by
      rw [add_comm]
      exact hFper ((y : ℂ) * I)
    have h2 : F ((0 : ℝ) + (y : ℂ) * I) = F ((y : ℂ) * I) := by simp
    rw [h1, h2]
  -- hence top edge = bottom edge
  have htb : (∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ)))
      = ∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ) - (α' : ℂ) * I) := by
    have h1 := hrect
    rw [hside] at h1
    have hcancel : I • (∫ y in (0 : ℝ)..(-α'), F ((0 : ℝ) + (y : ℂ) * I))
        - I • (∫ y in (0 : ℝ)..(-α'), F ((0 : ℝ) + (y : ℂ) * I)) = 0 := by ring
    have h2 : (∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ) + (0 : ℂ) * I))
        - (∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ) + (-α' : ℝ) * I)) = 0 := by
      linear_combination h1 - hcancel
    have ht0 : (∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ) + (0 : ℂ) * I))
        = ∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ)) := by
      refine integral_congr (fun x _ => by simp)
    have hb0 : (∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ) + (-α' : ℝ) * I))
        = ∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ) - (α' : ℂ) * I) := by
      refine integral_congr (fun x _ => by simp; ring)
    rw [ht0, hb0] at h2
    exact sub_eq_zero.mp h2
  -- pointwise bound on the bottom edge
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π),
      ‖F ((x : ℂ) - (α' : ℂ) * I)‖ ≤ M * Real.exp (-(k : ℝ) * α') := by
    intro x _
    have hz : strip α ((x : ℂ) - (α' : ℂ) * I) := by
      have him : ((x : ℂ) - (α' : ℂ) * I).im = -α' := by simp
      have : |((x : ℂ) - (α' : ℂ) * I).im| < α := by
        rw [him, abs_neg, abs_of_nonneg hα']; exact hα'l
      exact this
    have hre : ((-(k : ℂ) * ((x : ℂ) - (α' : ℂ) * I) * I).re) = -(k : ℝ) * α' := by
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.natCast_re, Complex.natCast_im]
    calc ‖F ((x : ℂ) - (α' : ℂ) * I)‖
        = ‖g ((x : ℂ) - (α' : ℂ) * I)‖
          * ‖exp (-(k : ℂ) * ((x : ℂ) - (α' : ℂ) * I) * I)‖ := by
          rw [hFdef, norm_mul]
      _ = ‖g ((x : ℂ) - (α' : ℂ) * I)‖ * Real.exp (-(k : ℝ) * α') := by
          rw [Complex.norm_exp, hre]
      _ ≤ M * Real.exp (-(k : ℝ) * α') :=
          mul_le_mul_of_nonneg_right (hbd _ hz) (Real.exp_pos _).le
  -- integrability of the two integrands in the mono step
  have hseg_maps : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * π), strip α ((x : ℂ) - (α' : ℂ) * I) := by
    intro x _
    have him : ((x : ℂ) - (α' : ℂ) * I).im = -α' := by simp
    have : |((x : ℂ) - (α' : ℂ) * I).im| < α := by
      rw [him, abs_neg, abs_of_nonneg hα']; exact hα'l
    exact this
  have hseg_cont : ContinuousOn (fun x : ℝ => ‖F ((x : ℂ) - (α' : ℂ) * I)‖)
      (Set.uIcc (0 : ℝ) (2 * π)) := by
    have h1 : ContinuousOn (fun x : ℝ => F ((x : ℂ) - (α' : ℂ) * I))
        (Set.uIcc (0 : ℝ) (2 * π)) :=
      hF_cont_strip.comp
        ((Complex.continuous_ofReal.sub continuous_const).continuousOn) hseg_maps
    exact h1.norm
  have hfi : IntervalIntegrable (fun x => ‖F ((x : ℂ) - (α' : ℂ) * I)‖)
      MeasureTheory.volume 0 (2 * π) := hseg_cont.intervalIntegrable
  have hfconst : IntervalIntegrable (fun _ => M * Real.exp (-(k : ℝ) * α'))
      MeasureTheory.volume 0 (2 * π) := continuous_const.intervalIntegrable _ _
  have hIntEq : (∫ x in (0 : ℝ)..(2 * π), g (x : ℂ) * exp (-(k : ℂ) * (x : ℂ) * I))
      = ∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ)) :=
    integral_congr (fun x _ => by simp [hFdef])
  rw [hIntEq]
  calc ‖∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ))‖
      = ‖∫ x in (0 : ℝ)..(2 * π), F ((x : ℂ) - (α' : ℂ) * I)‖ := by rw [htb]
    _ ≤ ∫ x in (0 : ℝ)..(2 * π), ‖F ((x : ℂ) - (α' : ℂ) * I)‖ :=
        norm_integral_le_integral_norm h0pi
    _ ≤ ∫ x in (0 : ℝ)..(2 * π), M * Real.exp (-(k : ℝ) * α') :=
        integral_mono_on h0pi hfi hfconst hpoint
    _ = (2 * π - 0) • (M * Real.exp (-(k : ℝ) * α')) := by rw [integral_const]
    _ = (2 * π) * M * Real.exp (-(k : ℝ) * α') := by
        simp only [smul_eq_mul]
        ring

end J3Shift
