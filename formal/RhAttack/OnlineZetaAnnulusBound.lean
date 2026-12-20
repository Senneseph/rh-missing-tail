import Mathlib

/-
OnlineZetaAnnulusBound.lean — J1-D13a: the Dirichlet-region bound on `ζ`
for `Re s ≥ 107/100`, the first region of the η-annulus `‖ffun‖` bound
needed by the J3 certified quadrature (see the J3 plan in
`docs/ONLINE-FORMALIZATION-SCOPE.md`).

  `norm_zeta_le_of_one_le_re' : 107/100 ≤ s.re → ‖riemannZeta s‖ ≤ 16`

Proof: `zeta_eq_tsum_one_div_nat_add_one_cpow` (valid for `1 < Re s`) gives
`ζ s = ∑' n, 1/(n+1)^s`; then
`‖ζ s‖ ≤ ∑' n, (n+1)^{−Re s} ≤ ∑' n, (n+1)^{−107/100} ≤ 16`, where the last
step is the mean-value-theorem telescoping bound
`(m+1)^{−107/100} ≤ (100/7)·(m^{−7/100} − (m+1)^{−7/100})` for `m ≥ 1`
(from `deriv (x^{−7/100}) = −(7/100)·x^{−107/100}` and antitonicity of
`x^{−107/100}`), summing to `1 + 100/7 = 107/7 ≤ 16`.

NO RH CLAIM: a pure Dirichlet-series norm estimate.
-/

open Real Topology Filter

noncomputable section

namespace OnlineZetaAnnulusBound

set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 400000

/-- **MVT telescoping step.**  For `m ≥ 1`,
`(m+1)^{−107/100} ≤ (100/7)·(m^{−7/100} − (m+1)^{−7/100})`. -/
lemma succ_rpow_le_telescope (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℝ)) ^ (-((107:ℝ)/100))
      ≤ (100/7) * ((m : ℝ) ^ (-((7:ℝ)/100)) - ((m + 1 : ℝ)) ^ (-((7:ℝ)/100))) := by
  have hmR : (1:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-((7:ℝ)/100))) (Set.Icc (m:ℝ) ((m:ℝ)+1)) :=
    continuousOn_id.rpow continuousOn_const
      (fun x hx => Or.inl (by
        have hx1 : (m:ℝ) ≤ x := (Set.mem_Icc.mp hx).1
        have hpos : (0:ℝ) < x := by linarith
        simpa using ne_of_gt hpos))
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ (-((7:ℝ)/100)))
      (Set.Ioo (m:ℝ) ((m:ℝ)+1)) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by linarith [(Set.mem_Ioo.mp hx).1, hmR]
    exact (hasDerivAt_rpow_const (Or.inl (ne_of_gt hx0))).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hc'⟩ :=
    exists_deriv_eq_slope (fun x : ℝ => x ^ (-((7:ℝ)/100))) (by linarith) hcont hdiff
  have hc0 : (0:ℝ) < c := by linarith [hc.1]
  have hcm : c ≤ (m + 1 : ℝ) := by linarith [hc.2]
  have hderiv : deriv (fun x : ℝ => x ^ (-((7:ℝ)/100))) c
      = (-((7:ℝ)/100)) * c ^ (-((107:ℝ)/100)) := by
    rw [Real.deriv_rpow_const, show -((7:ℝ)/100) - 1 = -((107:ℝ)/100) by norm_num]
  rw [hderiv] at hc'
  have hden : (m:ℝ) + 1 - (m:ℝ) = 1 := by ring
  rw [hden, div_one] at hc'
  have h1 : (m : ℝ) ^ (-((7:ℝ)/100)) - ((m + 1 : ℝ)) ^ (-((7:ℝ)/100))
      = (7/100) * c ^ (-((107:ℝ)/100)) := by linarith
  have h2 : ((m + 1 : ℝ)) ^ (-((107:ℝ)/100)) ≤ c ^ (-((107:ℝ)/100)) :=
    Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)
      (Set.mem_Ioi.mpr hc0) (Set.mem_Ioi.mpr (by linarith)) hcm
  calc ((m + 1 : ℝ)) ^ (-((107:ℝ)/100))
      ≤ c ^ (-((107:ℝ)/100)) := h2
    _ = (100/7) * ((7/100) * c ^ (-((107:ℝ)/100))) := by
        rw [← mul_assoc, show (100/7 : ℝ) * (7/100) = 1 by norm_num, one_mul]
    _ = (100/7) * ((m : ℝ) ^ (-((7:ℝ)/100)) - ((m + 1 : ℝ)) ^ (-((7:ℝ)/100))) := by
        rw [h1]

/-- Summability of `∑ (n+1)^{−p}` for `p > 1`. -/
lemma summable_succ_rpow (p : ℝ) (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℝ)) ^ (-p)) := by
  have hbase : Summable (fun m : ℕ => ((m : ℝ)) ^ (-p)) := by
    have h : (fun m : ℕ => ((m : ℝ)) ^ (-p)) = (fun m : ℕ => ((m : ℝ) ^ p)⁻¹) := by
      funext m
      rw [Real.rpow_neg (Nat.cast_nonneg m)]
    rw [h]
    exact (Real.summable_nat_rpow_inv).mpr hp
  have hshift : (fun n : ℕ => ((n + 1 : ℝ)) ^ (-p))
      = (fun m : ℕ => ((m : ℝ)) ^ (-p)) ∘ Nat.succ := by
    funext n
    simp
  rw [hshift]
  exact hbase.comp_injective Nat.succ_injective

/-- Partial-sum bound: `∑_{n<N} (n+1)^{−107/100} ≤ 1 + 100/7`. -/
lemma partial_sum_le (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n + 1 : ℝ)) ^ (-((107:ℝ)/100)) ≤ 1 + 100/7 := by
  have hres : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((n + 1 : ℝ)) ^ (-((107:ℝ)/100))
        ≤ 1 + (100/7) * (1 - (N : ℝ) ^ (-((7:ℝ)/100))) := by
    intro N
    induction N with
    | zero =>
      have hz : ((0 : ℝ)) ^ (-((7:ℝ)/100)) = 0 := Real.zero_rpow (by norm_num)
      simp [Finset.sum_range_zero, hz]
      norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      by_cases hN : N = 0
      · subst hN
        norm_num
      · have hstep := succ_rpow_le_telescope N (Nat.one_le_iff_ne_zero.mpr hN)
        linarith
  exact le_trans (hres N) (by
    have hnonneg : (0:ℝ) ≤ (N : ℝ) ^ (-((7:ℝ)/100)) :=
      Real.rpow_nonneg (Nat.cast_nonneg N) _
    linarith)

/-- `∑' n, (n+1)^{−107/100} ≤ 16` via the partial-sum bound. -/
lemma tsum_succ_rpow_le : ∑' n : ℕ, ((n + 1 : ℝ)) ^ (-((107:ℝ)/100)) ≤ 16 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ)) ^ (-((107:ℝ)/100))) :=
    summable_succ_rpow ((107:ℝ)/100) (by norm_num)
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat ?_
  refine eventually_atTop.mpr ⟨0, fun N _ => ?_⟩
  exact le_trans (partial_sum_le N) (by norm_num)

/-- Base-cast normalization: `(n : ℂ) + 1` is the coercion of the real `n + 1`. -/
lemma base_cast (n : ℕ) : ((n : ℂ) + 1) = ((((n : ℝ) + 1) : ℝ) : ℂ) := by
  push_cast; ring

/-- **Termwise norm**: `‖1/(n+1)^s‖ = (n+1)^{−Re s}`. -/
lemma norm_one_div_cpow (n : ℕ) (s : ℂ) :
    ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = ((n + 1 : ℝ)) ^ (-(s.re)) := by
  have hpos : (0:ℝ) < (n : ℝ) + 1 := by positivity
  rw [base_cast, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, one_div,
    ← Real.rpow_neg hpos.le]

/-- **Dirichlet-region bound**: `‖ζ s‖ ≤ 16` for `Re s ≥ 107/100`. -/
theorem norm_zeta_le_of_one_le_re' {s : ℂ} (hs : (107 : ℝ) / 100 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 16 := by
  have h1 : 1 < s.re := by linarith
  have hsums : Summable (fun n : ℕ => ((n + 1 : ℝ)) ^ (-(s.re))) :=
    summable_succ_rpow (s.re) (by linarith)
  have hnorm : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
    have h : (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖)
        = (fun n : ℕ => ((n + 1 : ℝ)) ^ (-(s.re))) := by
      funext n
      exact norm_one_div_cpow n s
    rw [h]
    exact hsums
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' n : ℕ, ((n + 1 : ℝ)) ^ (-(s.re)) := tsum_congr (fun n => norm_one_div_cpow n s)
    _ ≤ ∑' n : ℕ, ((n + 1 : ℝ)) ^ (-((107:ℝ)/100)) :=
        Summable.tsum_le_tsum (fun n =>
          Real.rpow_le_rpow_of_exponent_le
            (by norm_cast; omega : (1:ℝ) ≤ (n + 1 : ℝ)) (by linarith))
          hsums (summable_succ_rpow ((107:ℝ)/100) (by norm_num))
    _ ≤ 16 := tsum_succ_rpow_le

end OnlineZetaAnnulusBound
