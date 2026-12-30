import Mathlib
import RhAttack.OnlineZetaGammaBound
import RhAttack.OnlineZetaGammaUpperBand
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaEta7
import RhAttack.OnlineZetaGammaWide
import RhAttack.OnlineZetaPoleRemoved
import RhAttack.OnlineZetaJ1Engine
import RhAttack.OnlineZetaJ1Band
import RhAttack.OnlineZetaJ1Annulus
import RhAttack.Ap3Growth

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

Also hosts the D13 SHARED CORE (validated in
`scripts/rh/validated/etaEuler_upper_bound.lean`, integrated here): the
termwise upper bound `‖etaEuler s K‖ ≤ ∑ k < K, ‖(1/2)^{k+1}‖·‖deltaEta s k‖`
and its corollary `‖etaEuler s K‖ ≤ K/2` for `Re s ≥ 0` — the ingredient
for the thin-band (region 3) `‖ζ‖` bound via the eta engine.
-/

open Real Topology Filter OnlineZetaEta6 OnlineZetaDiskGeom OnlineZetaJ1Band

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

/-- Real-Gamma bound on `[107/100, 77/10]`: `Real.Gamma y ≤ 5040 = 7!`. -/
lemma realGamma_le_on {y : ℝ} (hy1 : (107 : ℝ) / 100 ≤ y) (hy2 : y ≤ (77 : ℝ) / 10) :
    Real.Gamma y ≤ 5040 := by
  by_cases hy2' : (2:ℝ) ≤ y
  · have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
    have hmem1 : y ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr hy2'
    have hmem2 : (8:ℝ) ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by norm_num)
    have hle : Real.Gamma y ≤ Real.Gamma (8:ℝ) := hmono hmem1 hmem2 (by linarith)
    have h8 : Real.Gamma (8:ℝ) = 5040 := by
      have h : Real.Gamma ((7:ℝ) + 1) = (Nat.factorial 7 : ℝ) := by
        exact_mod_cast Real.Gamma_nat_eq_factorial 7
      have h71 : (8:ℝ) = (7:ℝ) + 1 := by norm_num
      rw [h71, h]; norm_num [Nat.factorial]
    linarith
  · rw [not_le] at hy2'
    have hrec : Real.Gamma (y + 1) = y * Real.Gamma y := Real.Gamma_add_one (by linarith)
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
    have hmem1 : (y + 1) ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by linarith)
    have hmem2 : (3:ℝ) ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by norm_num)
    have hle : Real.Gamma (y + 1) ≤ Real.Gamma (3:ℝ) := hmono hmem1 hmem2 (by linarith)
    have h3 : Real.Gamma (3:ℝ) = 2 := by
      have h : Real.Gamma ((2:ℝ) + 1) = (Nat.factorial 2 : ℝ) := by
        exact_mod_cast Real.Gamma_nat_eq_factorial 2
      have h21 : (3:ℝ) = (2:ℝ) + 1 := by norm_num
      rw [h21, h]; norm_num [Nat.factorial]
    have hpos : (0:ℝ) < y := by linarith
    have hgy : Real.Gamma y = Real.Gamma (y + 1) / y := by
      rw [eq_div_iff hpos.ne', mul_comm]; exact hrec.symm
    have hle2 : Real.Gamma (y + 1) ≤ 2 := hle.trans h3.le
    rw [hgy]
    calc Real.Gamma (y + 1) / y ≤ 2 / y := div_le_div_of_nonneg_right hle2 hpos.le
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 2 := by norm_num
      _ ≤ 5040 := by norm_num

/-- Power-trick bound: `exp(45/2) ≤ 2.7182818286^22 · (867/500)`. -/
lemma exp_thirty_five : Real.exp (35:ℝ) ≤ (2.7182818286:ℝ)^35 * (867/500) := by
  have hsplit : Real.exp (35:ℝ) = Real.exp 1 ^ 35 := by
    rw [show (35:ℝ) = (35:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
  rw [hsplit]
  calc Real.exp 1 ^ 35 ≤ (2.7182818286:ℝ)^35 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 35
    _ ≤ (2.7182818286:ℝ)^35 * (867/500) := by
        have h : (1:ℝ) ≤ 867/500 := by norm_num
        calc (2.7182818286:ℝ)^35 = (2.7182818286:ℝ)^35 * 1 := by ring
          _ ≤ (2.7182818286:ℝ)^35 * (867/500) :=
              mul_le_mul_of_nonneg_left h (by positivity)

lemma exp_forty_fifths : Real.exp (45/2) ≤ (2.7182818286:ℝ)^22 * (867/500) := by
  have hsplit : Real.exp (45/2) = Real.exp (22:ℝ) * Real.exp (1/2) := by
    rw [show (45/2:ℝ) = (22:ℝ) + 1/2 by norm_num, Real.exp_add]
  have h22 : Real.exp (22:ℝ) = Real.exp 1 ^ 22 := by
    rw [show (22:ℝ) = (22:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
  have hpow : Real.exp 1 ^ 22 ≤ (2.7182818286:ℝ)^22 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 22
  have hhalf : Real.exp (1/2) ≤ 867/500 :=
    (Real.exp_le_exp.mpr (by norm_num : (1/2:ℝ) ≤ 11/20)).trans
      OnlineZetaGammaUpperBand.exp_eleven_twentieths.le
  rw [hsplit, h22]
  exact mul_le_mul hpow hhalf (Real.exp_pos _).le (by positivity)

/-- Cos prefactor bound on the annulus: `‖cos(π(1−s)/2)‖ ≤ 2.7182818286^22·(867/500)`
for `|Im s| ≤ 143/10`. -/
lemma norm_cos_pi_one_sub_div_two_le {s : ℂ} (hIM : |s.im| ≤ 143 / 10) :
    ‖Complex.cos ((π : ℂ) * (1 - s) / 2)‖ ≤ (2.7182818286 : ℝ) ^ 22 * (867 / 500) := by
  have hzim : (((π : ℂ) * (1 - s) / 2).im) = -(π * s.im / 2) := by
    have h1 : ((π : ℂ) * (1 - s) / 2) = ((π / 2 : ℝ) : ℂ) * (1 - s) := by
      push_cast; ring
    rw [h1, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.sub_im,
      Complex.one_im]
    ring
  have hadd : ‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)
      + Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖
      ≤ ‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)‖
        + ‖Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖ := norm_add_le _ _
  have h2 : ‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)‖ = Real.exp (π * s.im / 2) := by
    rw [OnlineZetaGammaUpperBand.norm_exp_mul_I, hzim]; ring
  have h3 : ‖Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖
      = Real.exp (-(π * s.im / 2)) := by
    rw [OnlineZetaGammaUpperBand.norm_exp_mul_I]; simp [hzim]
  have hcos : ‖Complex.cos ((π : ℂ) * (1 - s) / 2)‖
      ≤ (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := by
    calc ‖Complex.cos ((π : ℂ) * (1 - s) / 2)‖
        = ‖(Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)
            + Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)) / 2‖ := by rw [Complex.cos]
      _ = ‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)
            + Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖ / 2 := by
          rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
      _ ≤ (‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)‖
            + ‖Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖) / 2 := by
          apply div_le_div_of_nonneg_right hadd; norm_num
      _ = (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := by rw [h2, h3]
  have hpi45 : π * |s.im| ≤ 45 := by
    have h1 : π * |s.im| ≤ π * (143/10) :=
      mul_le_mul_of_nonneg_left hIM Real.pi_pos.le
    have h2 : π * (143/10) ≤ 45 := by
      nlinarith [Real.pi_lt_d4]
    linarith
  have he1 : Real.exp (π * s.im / 2) ≤ Real.exp (45/2) := by
    apply Real.exp_le_exp.mpr
    calc π * s.im / 2 = (π/2) * s.im := by ring
      _ ≤ (π/2) * |s.im| :=
        mul_le_mul_of_nonneg_left (le_abs_self s.im) (by linarith [Real.pi_pos])
      _ = π * |s.im| / 2 := by ring
      _ ≤ 45 / 2 := by linarith
  have he2 : Real.exp (-(π * s.im / 2)) ≤ Real.exp (45/2) := by
    apply Real.exp_le_exp.mpr
    calc -(π * s.im / 2) = (π/2) * (-s.im) := by ring
      _ ≤ (π/2) * |s.im| :=
        mul_le_mul_of_nonneg_left (neg_le_abs s.im) (by linarith [Real.pi_pos])
      _ = π * |s.im| / 2 := by ring
      _ ≤ 45 / 2 := by linarith
  calc ‖Complex.cos ((π : ℂ) * (1 - s) / 2)‖
      ≤ (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := hcos
    _ ≤ (Real.exp (45/2) + Real.exp (45/2)) / 2 := by gcongr
    _ = Real.exp (45/2) := by ring
    _ ≤ (2.7182818286 : ℝ) ^ 22 * (867 / 500) := exp_forty_fifths

lemma norm_cos_pi_one_sub_div_two_le_22 {s : ℂ} (hIM : |s.im| ≤ (22 : ℝ)) :
    ‖Complex.cos ((π : ℂ) * (1 - s) / 2)‖ ≤ (2.7182818286 : ℝ) ^ 35 * (867 / 500) := by
  have hzim : (((π : ℂ) * (1 - s) / 2).im) = -(π * s.im / 2) := by
    have h1 : ((π : ℂ) * (1 - s) / 2) = ((π / 2 : ℝ) : ℂ) * (1 - s) := by
      push_cast; ring
    rw [h1, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.sub_im,
      Complex.one_im]
    ring
  have hadd : ‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)
      + Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖
      ≤ ‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)‖
        + ‖Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖ := norm_add_le _ _
  have h2 : ‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)‖ = Real.exp (π * s.im / 2) := by
    rw [OnlineZetaGammaUpperBand.norm_exp_mul_I, hzim]; ring
  have h3 : ‖Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖
      = Real.exp (-(π * s.im / 2)) := by
    rw [OnlineZetaGammaUpperBand.norm_exp_mul_I]; simp [hzim]
  have hcos : ‖Complex.cos ((π : ℂ) * (1 - s) / 2)‖
      ≤ (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := by
    calc ‖Complex.cos ((π : ℂ) * (1 - s) / 2)‖
        = ‖(Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)
            + Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)) / 2‖ := by rw [Complex.cos]
      _ = ‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)
            + Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖ / 2 := by
          rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
      _ ≤ (‖Complex.exp (((π:ℂ)*(1-s)/2) * Complex.I)‖
            + ‖Complex.exp (-((π:ℂ)*(1-s)/2) * Complex.I)‖) / 2 := by
          apply div_le_div_of_nonneg_right hadd; norm_num
      _ = (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := by rw [h2, h3]
  have hpi45 : π * |s.im| ≤ 70 := by
    have h1 : π * |s.im| ≤ π * (22:ℝ) :=
      mul_le_mul_of_nonneg_left hIM Real.pi_pos.le
    have h2 : π * (22:ℝ) ≤ 70 := by
      nlinarith [Real.pi_lt_d4]
    linarith
  have he1 : Real.exp (π * s.im / 2) ≤ Real.exp (35:ℝ) := by
    apply Real.exp_le_exp.mpr
    calc π * s.im / 2 = (π/2) * s.im := by ring
      _ ≤ (π/2) * |s.im| :=
        mul_le_mul_of_nonneg_left (le_abs_self s.im) (by linarith [Real.pi_pos])
      _ = π * |s.im| / 2 := by ring
      _ ≤ (35:ℝ) := by linarith
  have he2 : Real.exp (-(π * s.im / 2)) ≤ Real.exp (35:ℝ) := by
    apply Real.exp_le_exp.mpr
    calc -(π * s.im / 2) = (π/2) * (-s.im) := by ring
      _ ≤ (π/2) * |s.im| :=
        mul_le_mul_of_nonneg_left (neg_le_abs s.im) (by linarith [Real.pi_pos])
      _ = π * |s.im| / 2 := by ring
      _ ≤ (35:ℝ) := by linarith
  calc ‖Complex.cos ((π : ℂ) * (1 - s) / 2)‖
      ≤ (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := hcos
    _ ≤ (Real.exp (35:ℝ) + Real.exp (35:ℝ)) / 2 := by gcongr
    _ = Real.exp (35:ℝ) := by ring
    _ ≤ (2.7182818286 : ℝ) ^ 35 * (867 / 500) := exp_thirty_five

/-- **FE-region bound**: `‖ζ s‖ ≤ 2·5040·16·(2.7182818286^22·(867/500))` for
`Re s ≤ −7/100`, `−67/10 ≤ Re s`, `|Im s| ≤ 143/10` (the annulus constraints).
Via `ζ s = 2(2π)^{s−1}Γ(1−s)cos(π(1−s)/2)ζ(1−s)` (functional equation at `1−s`),
bounding each factor: `ζ(1−s) ≤ 16` (Dirichlet, D13a), `‖2(2π)^{s−1}‖ ≤ 2`,
`‖Γ(1−s)‖ ≤ 5040`, `‖cos(π(1−s)/2)‖ ≤ 2.7182818286^22·(867/500)`. -/
lemma realGamma_le_on_142 {y : ℝ} (hy1 : (107 : ℝ) / 100 ≤ y) (hy2 : y ≤ (15 : ℝ)) :
    Real.Gamma y ≤ 87178291200 := by
  by_cases hy2' : (2:ℝ) ≤ y
  · have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
    have hmem1 : y ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr hy2'
    have hmem2 : (15:ℝ) ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by norm_num)
    have hle : Real.Gamma y ≤ Real.Gamma (15:ℝ) := hmono hmem1 hmem2 (by linarith)
    have h15 : Real.Gamma (15:ℝ) = 87178291200 := by
      have h : Real.Gamma ((14:ℝ) + 1) = (Nat.factorial 14 : ℝ) := by
        exact_mod_cast Real.Gamma_nat_eq_factorial 14
      have h71 : (15:ℝ) = (14:ℝ) + 1 := by norm_num
      rw [h71, h]; norm_num [Nat.factorial]
    linarith
  · rw [not_le] at hy2'
    have hrec : Real.Gamma (y + 1) = y * Real.Gamma y := Real.Gamma_add_one (by linarith)
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
    have hmem1 : (y + 1) ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by linarith)
    have hmem2 : (3:ℝ) ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by norm_num)
    have hle : Real.Gamma (y + 1) ≤ Real.Gamma (3:ℝ) := hmono hmem1 hmem2 (by linarith)
    have h3 : Real.Gamma (3:ℝ) = 2 := by
      have h : Real.Gamma ((2:ℝ) + 1) = (Nat.factorial 2 : ℝ) := by
        exact_mod_cast Real.Gamma_nat_eq_factorial 2
      have h21 : (3:ℝ) = (2:ℝ) + 1 := by norm_num
      rw [h21, h]; norm_num [Nat.factorial]
    have hpos : (0:ℝ) < y := by linarith
    have hgy : Real.Gamma y = Real.Gamma (y + 1) / y := by
      rw [eq_div_iff hpos.ne', mul_comm]; exact hrec.symm
    have hle2 : Real.Gamma (y + 1) ≤ 2 := hle.trans h3.le
    rw [hgy]
    calc Real.Gamma (y + 1) / y ≤ 2 / y := div_le_div_of_nonneg_right hle2 hpos.le
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 2 := by norm_num
      _ ≤ 87178291200 := by norm_num

/-- Power-trick bound: `exp(45/2) ≤ 2.7182818286^22 · (867/500)`. -/
theorem norm_zeta_le_of_re_le {s : ℂ} (hσ : s.re ≤ -(7 : ℝ) / 100)
    (hσ' : -(67 : ℝ) / 10 ≤ s.re) (hIM : |s.im| ≤ 143 / 10) :
    ‖riemannZeta s‖ ≤ 2 * 5040 * 16 * ((2.7182818286:ℝ)^22 * (867/500)) := by
  have hnn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n hn
    have hre := congr_arg (·.re) hn
    have h1 : (1 - s : ℂ).re = 1 - s.re := by simp
    have h2 : (-(n : ℂ)).re = -(n : ℝ) := by simp
    rw [h1, h2] at hre
    linarith
  have hsne1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    have hre : (1 - s : ℂ).re = (1 : ℂ).re := congr_arg (·.re) h
    have h1 : (1 - s : ℂ).re = 1 - s.re := by simp
    have h2 : (1 : ℂ).re = 1 := by simp
    rw [h1, h2] at hre
    linarith
  have hFE := riemannZeta_one_sub hnn hsne1
  have hrw : (1 : ℂ) - (1 - s) = s := by ring
  rw [hrw] at hFE
  have hb1 : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  have hb2 : ‖(2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 1 := by
    have hbase : (2 * (π : ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have hre : (-(1 - s) : ℂ).re = s.re - 1 := by simp
    rw [hre]
    calc (2 * π) ^ (s.re - 1) ≤ (2 * π) ^ (0:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hb3 : ‖Complex.Gamma (1 - s)‖ ≤ 5040 := by
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    have hpos : (0:ℝ) < (1 - s).re := by rw [hre]; linarith
    have h1 : ‖Complex.Gamma (1 - s)‖ ≤ Real.Gamma (1 - s).re :=
      OnlineZetaGammaBound.cGammaLeRealGammaRe hpos
    have h2 : Real.Gamma (1 - s).re ≤ 5040 := by
      rw [hre]
      apply realGamma_le_on
      · linarith
      · linarith
    linarith
  have hb4 : ‖Complex.cos (π * (1 - s) / 2)‖ ≤ (2.7182818286:ℝ)^22 * (867/500) :=
    norm_cos_pi_one_sub_div_two_le hIM
  have hb5 : ‖riemannZeta (1 - s)‖ ≤ 16 := by
    apply norm_zeta_le_of_one_le_re'
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    rw [hre]
    linarith
  calc ‖riemannZeta s‖
      = ‖(2:ℂ) * (2*π:ℂ)^(-(1-s)) * Complex.Gamma (1-s) * Complex.cos (π*(1-s)/2)
          * riemannZeta (1-s)‖ := by rw [hFE]
    _ = ‖(2:ℂ)‖ * ‖(2*π:ℂ)^(-(1-s))‖ * ‖Complex.Gamma (1-s)‖
          * ‖Complex.cos (π*(1-s)/2)‖ * ‖riemannZeta (1-s)‖ := by
        simp [norm_mul]
    _ ≤ 2 * 1 * 5040 * ((2.7182818286:ℝ)^22 * (867/500)) * 16 := by
        gcongr
    _ = 2 * 5040 * 16 * ((2.7182818286:ℝ)^22 * (867/500)) := by ring

lemma norm_half_pow (k : ℕ) : ‖(1/2:ℂ)^(k+1)‖ = (1/2:ℝ)^(k+1) := by
  rw [norm_pow]
  congr 1
  simp

lemma norm_deltaEta_le (s : ℂ) (k : ℕ) :
    ‖deltaEta s k‖ ≤ ∑ j ∈ Finset.range (k+1),
      ((k.choose j : ℕ) : ℝ) * (1 / (((j+1):ℝ)^(s.re))) := by
  dsimp only [deltaEta]
  calc ‖∑ j ∈ Finset.range (k+1), (-1:ℂ)^j * ((k.choose j : ℕ):ℂ) * (1 / (((j+1):ℝ):ℂ)^s)‖
      ≤ ∑ j ∈ Finset.range (k+1), ‖(-1:ℂ)^j * ((k.choose j : ℕ):ℂ) * (1 / (((j+1):ℝ):ℂ)^s)‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (k+1), ((k.choose j : ℕ):ℝ) * (1 / (((j+1):ℝ)^(s.re))) := by
        congr 1; ext j
        have h1 : ‖(-1:ℂ)^j * ((k.choose j : ℕ):ℂ) * (1 / (((j+1):ℝ):ℂ)^s)‖
            = ‖(-1:ℂ)^j‖ * ‖((k.choose j : ℕ):ℂ)‖ * ‖(1 / (((j+1):ℝ):ℂ)^s)‖ := by
          simp [norm_mul]
        rw [h1]
        have h2 : ‖(-1:ℂ)^j‖ = 1 := by simp
        have h3 : ‖((k.choose j : ℕ):ℂ)‖ = ((k.choose j : ℕ):ℝ) := by simp
        have h4 : ‖(1 / (((j+1):ℝ):ℂ)^s)‖ = 1 / (((j+1):ℝ)^(s.re)) := by
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), norm_one]
        rw [h2, h3, h4]
        ring

/-- `‖deltaEta s k‖ ≤ 2^k` for `Re s ≥ 0`. -/
lemma norm_deltaEta_le_two_pow {s : ℂ} (hs : 0 ≤ s.re) (k : ℕ) :
    ‖deltaEta s k‖ ≤ (2:ℝ)^k := by
  have h := norm_deltaEta_le s k
  have h2 : ∑ j ∈ Finset.range (k+1), ((k.choose j : ℕ) : ℝ) * (1 / (((j+1):ℝ)^(s.re)))
      ≤ (2:ℝ)^k := by
    have hle : ∑ j ∈ Finset.range (k+1), ((k.choose j : ℕ) : ℝ) * (1 / (((j+1):ℝ)^(s.re)))
        ≤ ∑ j ∈ Finset.range (k+1), ((k.choose j : ℕ) : ℝ) * 1 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : (1:ℝ) ≤ ((j+1:ℝ)^(s.re)) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ j + 1)) hs
      have h0 : (0:ℝ) < ((j+1:ℝ)^(s.re)) := lt_of_lt_of_le zero_lt_one h1
      exact (div_le_one h0).mpr h1
    have h3 : ∑ j ∈ Finset.range (k+1), ((k.choose j : ℕ) : ℝ) * 1 = (2:ℝ)^k := by
      simp only [mul_one, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    linarith
  linarith

lemma norm_etaEuler_le (s : ℂ) (K : ℕ) :
    ‖etaEuler s K‖ ≤ ∑ k ∈ Finset.range K, ‖(1/2:ℂ)^(k+1)‖ * ‖deltaEta s k‖ := by
  dsimp only [etaEuler]
  calc ‖∑ k ∈ Finset.range K, (1/2:ℂ)^(k+1) * deltaEta s k‖
      ≤ ∑ k ∈ Finset.range K, ‖(1/2:ℂ)^(k+1) * deltaEta s k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range K, ‖(1/2:ℂ)^(k+1)‖ * ‖deltaEta s k‖ := by
        congr 1; ext k; exact norm_mul _ _

/-- Main: `‖etaEuler s K‖ ≤ K/2` for `Re s ≥ 0`. -/
lemma norm_etaEuler_le_K_div_two {s : ℂ} (hs : 0 ≤ s.re) (K : ℕ) :
    ‖etaEuler s K‖ ≤ (K:ℝ) / 2 := by
  have h1 : ‖etaEuler s K‖ ≤ ∑ k ∈ Finset.range K, (1/2:ℝ)^(k+1) * ‖deltaEta s k‖ := by
    calc ‖etaEuler s K‖
        ≤ ∑ k ∈ Finset.range K, ‖(1/2:ℂ)^(k+1)‖ * ‖deltaEta s k‖ := norm_etaEuler_le s K
      _ = ∑ k ∈ Finset.range K, (1/2:ℝ)^(k+1) * ‖deltaEta s k‖ := by
          congr 1; ext k; rw [norm_half_pow]
  have h2 : ∑ k ∈ Finset.range K, (1/2:ℝ)^(k+1) * ‖deltaEta s k‖
      ≤ ∑ k ∈ Finset.range K, (1/2:ℝ)^(k+1) * (2:ℝ)^k := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    refine mul_le_mul_of_nonneg_left (norm_deltaEta_le_two_pow hs k) ?_
    exact pow_nonneg (by norm_num) _
  have h3 : ∑ k ∈ Finset.range K, (1/2:ℝ)^(k+1) * (2:ℝ)^k = ∑ k ∈ Finset.range K, (1/2:ℝ) := by
    congr 1; ext k
    rw [pow_succ', mul_assoc, ← mul_pow]
    norm_num
  have h4 : ∑ k ∈ Finset.range K, (1/2:ℝ) = (K:ℝ) * (1/2) := by
    simp [Finset.sum_const, Finset.card_range]
  linarith

/-- Denominator bound for the eta-trick: `‖1 − 2^{1−s}‖ ≥ 6/125` for `Re s ≤ 93/100`
(reverse triangle + `2^{1−Re s} ≥ 2^{7/100} ≥ 1 + (7/100)·log 2 ≥ 1 + 6/125`). -/
lemma norm_one_sub_two_cpow_ge {s : ℂ} (hs : s.re ≤ (93 : ℝ) / 100) :
    ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ ≥ (6 : ℝ) / 125 := by
  have hnorm2 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
    have hb : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; ring
    rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  have hrt : (2 : ℝ) ^ (1 - s.re) - 1 ≤ ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ := by
    have h1 : ‖(2:ℂ)^(1-s)‖ ≤ ‖(2:ℂ)^(1-s) - 1‖ + ‖(1:ℂ)‖ := by
      calc ‖(2:ℂ)^(1-s)‖ = ‖((2:ℂ)^(1-s) - 1) + 1‖ := by congr 1; ring
        _ ≤ ‖(2:ℂ)^(1-s) - 1‖ + ‖(1:ℂ)‖ := norm_add_le _ _
    have h2 : ‖(1:ℂ)‖ = 1 := by simp
    have h3 : ‖(2:ℂ)^(1-s) - 1‖ = ‖(1:ℂ) - (2:ℂ)^(1-s)‖ := by
      rw [← norm_neg]; congr 1; ring
    rw [hnorm2] at h1
    linarith
  have hmono : (2:ℝ) ^ ((7 : ℝ) / 100) ≤ (2:ℝ) ^ (1 - s.re) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hbig : (2:ℝ) ^ ((7 : ℝ) / 100) - 1 ≥ (6 : ℝ) / 125 := by
    have hae : Real.log 2 * ((7 : ℝ) / 100) + 1 ≤
        Real.exp (Real.log 2 * ((7 : ℝ) / 100)) := Real.add_one_le_exp _
    have hrw : (2:ℝ) ^ ((7 : ℝ) / 100) =
        Real.exp (Real.log 2 * ((7 : ℝ) / 100)) :=
      Real.rpow_def_of_pos (by norm_num) _
    have hlt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hmul : (0.6931471803 : ℝ) * ((7 : ℝ) / 100) <
        Real.log 2 * ((7 : ℝ) / 100) := mul_lt_mul_of_pos_right hlt (by norm_num)
    have hnum : (0.6931471803 : ℝ) * ((7 : ℝ) / 100) ≥ (6 : ℝ) / 125 := by norm_num
    linarith
  linarith

/-- D13 region 3 (thin band), eta-engine range `0 < Re s ≤ 93/100`, `|Im s| ≤ 6/100`:
`‖ζ s‖ ≤ 40`. Route: eta engine `ζ = etaEuler s 3/(1−2^{1−s}) + remainder`,
termwise `‖etaEuler s 3‖ ≤ 3/2` (shared core), denominator `≥ 6/125`,
`‖Γ s‖ > 2/5` (D11), engine error `< 625/72`, termwise `≤ 125/4`.
The `Re s ≤ 0` sliver of the thin band is handled separately (pole at s=1 via 1−s). -/
lemma norm_zeta_le_thin_band {s : ℂ} (hσ0 : 0 < s.re) (hσ : s.re ≤ (93 : ℝ) / 100)
    (ht : |s.im| ≤ (6 : ℝ) / 100) : ‖riemannZeta s‖ ≤ 41 := by
  have hden6 : ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ ≥ (6 : ℝ) / 125 :=
    norm_one_sub_two_cpow_ge hσ
  have hden : (1 : ℂ) - (2 : ℂ) ^ (1 - s) ≠ 0 := by
    intro h; rw [h] at hden6; norm_num at hden6
  have hG : ‖Complex.Gamma s‖ > (2 : ℝ) / 5 :=
    OnlineZetaGammaWide.norm_Gamma_lower_band_wide hσ0 (by linarith) ht
  have hK2 : ‖OnlineZetaEta6.etaEuler s 3‖ ≤ (3 : ℝ) / 2 :=
    norm_etaEuler_le_K_div_two (by linarith) 3
  have hengine : ‖riemannZeta s - OnlineZetaEta6.etaEuler s 3 / (1 - (2:ℂ)^(1-s))‖ ≤
      (1/2:ℝ)^3 * (1/(s.re + 3) + Real.exp (-1)) /
        (‖Complex.Gamma s‖ * ‖(1:ℂ) - (2:ℂ)^(1-s)‖) :=
    OnlineZetaEta6.etaEuler_engine_bound s hσ0 (by linarith) 3 hden
  have hterm : ‖OnlineZetaEta6.etaEuler s 3 / (1 - (2:ℂ)^(1-s))‖ ≤ (125 : ℝ) / 4 := by
    rw [norm_div]
    calc ‖OnlineZetaEta6.etaEuler s 3‖ / ‖(1:ℂ) - (2:ℂ)^(1-s)‖
        ≤ ((3:ℝ)/2) / ((6:ℝ)/125) := by gcongr
      _ = (125:ℝ)/4 := by norm_num
  have heng : (1/2:ℝ)^3 * (1/(s.re + 3) + Real.exp (-1)) /
      (‖Complex.Gamma s‖ * ‖(1:ℂ) - (2:ℂ)^(1-s)‖) < (625 : ℝ) / 72 := by
    have hN : (1/2:ℝ)^3 * (1/(s.re + 3) + Real.exp (-1)) < (1:ℝ)/6 := by
      have hinv : 1/(s.re + 3) < (1:ℝ)/3 :=
        one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      have hexp1 : Real.exp (-1) < (1:ℝ) := Real.exp_lt_one_iff.mpr (by norm_num)
      have hp3 : (1/2:ℝ)^3 = 1/8 := by norm_num
      rw [hp3]; nlinarith
    have hD : ‖Complex.Gamma s‖ * ‖(1:ℂ) - (2:ℂ)^(1-s)‖ > (12 : ℝ) / 625 := by
      have hd0 : (0:ℝ) < ‖(1:ℂ) - (2:ℂ)^(1-s)‖ := by linarith
      have h1 : (2/5:ℝ) * ‖(1:ℂ) - (2:ℂ)^(1-s)‖ <
          ‖Complex.Gamma s‖ * ‖(1:ℂ) - (2:ℂ)^(1-s)‖ := mul_lt_mul_of_pos_right hG hd0
      have h2 : (2/5:ℝ) * (6/125:ℝ) ≤ (2/5:ℝ) * ‖(1:ℂ) - (2:ℂ)^(1-s)‖ :=
        mul_le_mul_of_nonneg_left hden6 (by norm_num)
      have h3 : (2/5:ℝ) * (6/125:ℝ) = (12:ℝ)/625 := by norm_num
      linarith
    calc (1/2:ℝ)^3 * (1/(s.re + 3) + Real.exp (-1)) /
        (‖Complex.Gamma s‖ * ‖(1:ℂ) - (2:ℂ)^(1-s)‖)
        < ((1:ℝ)/6) / (‖Complex.Gamma s‖ * ‖(1:ℂ) - (2:ℂ)^(1-s)‖) := by gcongr
      _ < ((1:ℝ)/6) / ((12:ℝ)/625) := by gcongr
      _ = (625:ℝ)/72 := by norm_num
  calc ‖riemannZeta s‖
      ≤ ‖riemannZeta s - OnlineZetaEta6.etaEuler s 3 / (1 - (2:ℂ)^(1-s))‖
        + ‖OnlineZetaEta6.etaEuler s 3 / (1 - (2:ℂ)^(1-s))‖ := by
          have := norm_add_le (riemannZeta s - OnlineZetaEta6.etaEuler s 3 / (1 - (2:ℂ)^(1-s)))
            (OnlineZetaEta6.etaEuler s 3 / (1 - (2:ℂ)^(1-s)))
          have hEq : (riemannZeta s - OnlineZetaEta6.etaEuler s 3 / (1 - (2:ℂ)^(1-s)))
            + OnlineZetaEta6.etaEuler s 3 / (1 - (2:ℂ)^(1-s)) = riemannZeta s := by ring
          rw [hEq] at this; exact this
    _ ≤ (625:ℝ)/72 + (125:ℝ)/4 :=
        add_le_add (hengine.trans_lt heng).le hterm
    _ ≤ 41 := by norm_num

/-- Termwise norm of the complex sine power-series summand. -/
lemma norm_sin_term (z : ℂ) (n : ℕ) :
    ‖(-1 : ℂ) ^ n * z ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℂ)‖
      = ‖z‖ ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  congr 1
  rw [norm_mul, norm_pow]
  simp

/-- Majorant series summability: `∑ ‖z‖^(2n+1)` converges for `‖z‖ < 1`. -/
lemma summable_majorant (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖z‖ ^ (2 * n + 1) : ℕ → ℝ) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_abs_lt_one
      (by have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
          rwa [abs_of_nonneg (sq_nonneg ‖z‖)]))
    (fun n => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖z‖ ^ (2 * n + 1) = ‖z‖ * (‖z‖ ^ 2) ^ n := by
    rw [show (2 * n + 1 : ℕ) = 1 + 2 * n by omega, pow_add, pow_one, ← pow_mul]
  rw [h1]
  calc ‖z‖ * (‖z‖ ^ 2) ^ n
      ≤ 1 * (‖z‖ ^ 2) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith [norm_nonneg z]) (by positivity)
    _ = (‖z‖ ^ 2) ^ n := by ring

/-- Factorial-denominator series summability for `‖z‖ < 1` (comparison). -/
lemma summable_factorial_series (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖z‖ ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) := by
  refine Summable.of_norm_bounded (summable_majorant z hz) (fun n => ?_)
  have hnonneg : (0:ℝ) ≤ ‖z‖ ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hfac1 : (1:ℝ) ≤ (Nat.factorial (2 * n + 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  calc ‖z‖ ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)
      ≤ ‖z‖ ^ (2 * n + 1) / 1 := by gcongr
    _ = ‖z‖ ^ (2 * n + 1) := by ring

/-- **Proportional complex sine bound.**  For `‖z‖ < 1`,
`‖sin z‖ ≤ ‖z‖ / (1 - ‖z‖²)`.  Mathlib has no such bound at this pin (the
`Trigonometric/Bounds.lean` estimates are real-only); derived here from the
power series `sin z = ∑' n, (-1)^n z^{2n+1}/(2n+1)!` with termwise norm
`≤ ‖z‖^{2n+1}` and geometric sum `‖z‖/(1-‖z‖²)`.  Prerequisite for the D13
region-3 `Re s ≤ 0` sliver, where the `cos(π(1−s)/2) = sin(πs/2)` FE factor
must vanish linearly against the pole of `ζ(1−s)` at `s = 0`. -/
lemma norm_sin_le (z : ℂ) (hz : ‖z‖ < 1) :
    ‖Complex.sin z‖ ≤ ‖z‖ / (1 - ‖z‖ ^ 2) := by
  have hsumnorm :
      Summable (fun n : ℕ =>
        ‖(-1 : ℂ) ^ n * z ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℂ)‖) := by
    have hEq : (fun n => ‖(-1 : ℂ) ^ n * z ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℂ)‖)
        = (fun n => ‖z‖ ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) := by
      funext n; exact norm_sin_term z n
    rw [hEq]
    exact summable_factorial_series z hz
  have htsum : ∑' n : ℕ, ‖z‖ ^ (2 * n + 1) = ‖z‖ / (1 - ‖z‖ ^ 2) := by
    have hgeo : HasSum (fun n : ℕ => (‖z‖ ^ 2) ^ n) (1 - ‖z‖ ^ 2)⁻¹ :=
      hasSum_geometric_of_abs_lt_one (by
        have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
        rwa [abs_of_nonneg (sq_nonneg ‖z‖)])
    have hmul : HasSum (fun n : ℕ => ‖z‖ * (‖z‖ ^ 2) ^ n) (‖z‖ * (1 - ‖z‖ ^ 2)⁻¹) :=
      hgeo.mul_left ‖z‖
    have hsum : HasSum (fun n : ℕ => ‖z‖ ^ (2 * n + 1)) (‖z‖ * (1 - ‖z‖ ^ 2)⁻¹) := by
      have hfun : (fun n : ℕ => ‖z‖ ^ (2 * n + 1)) = (fun n : ℕ => ‖z‖ * (‖z‖ ^ 2) ^ n) := by
        funext n
        rw [show (2 * n + 1 : ℕ) = 1 + 2 * n by omega, pow_add, pow_one, ← pow_mul]
      rw [hfun]
      exact hmul
    rw [hsum.tsum_eq, div_eq_mul_inv]
  calc ‖Complex.sin z‖
      = ‖∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℂ)‖ := by
        rw [(Complex.hasSum_sin z).tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(-1 : ℂ) ^ n * z ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsumnorm
    _ = ∑' n : ℕ, ‖z‖ ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) := by
        congr 1; ext n; exact norm_sin_term z n
    _ ≤ ∑' n : ℕ, ‖z‖ ^ (2 * n + 1) :=
        Summable.tsum_le_tsum (fun n => by
          have hfac1 : (1:ℝ) ≤ (Nat.factorial (2 * n + 1) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
          calc ‖z‖ ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)
              ≤ ‖z‖ ^ (2 * n + 1) / 1 := by gcongr
            _ = ‖z‖ ^ (2 * n + 1) := by ring)
        (summable_factorial_series z hz) (summable_majorant z hz)
    _ = ‖z‖ / (1 - ‖z‖ ^ 2) := htsum

/-- D(1, 1/10) ratio bound — J3-D13 region 3, item (v) of the scope plan.

`ffun = (s−1)·η/(1−2^{1−s})` and `1−e^{−w} = w·∫₀¹ e^{−wt} dt` give the
ratio estimate
`‖(s−1)/(1−2^{1−s})‖ ≤ 1/(log 2 · (1 − (1/10) log 2))` on the disk
`D(1, 1/10)` (the s≈1 piece of the thin band, where the eta engine's
denominator `1−2^{1−s}` vanishes linearly at `s = 1`).  This implies the
plan's coarser `≤ 1/(log 2 − 0.051)` because `(1/10)(log 2)² ≤ 0.051`.

Proof (Taylor-remainder route, no Laurent expansion): put `w = (1−s) log 2`,
so `2^{1−s} = exp w` (`cpow_def_of_ne_zero` + `ofReal_log`).  Then
`1−2^{1−s} = −(exp w − 1)`, and the reverse triangle inequality with the
Mathlib Taylor remainder `‖exp w − 1 − w‖ ≤ ‖w‖²` (`norm_exp_sub_one_sub_id_le`,
valid for `‖w‖ ≤ 1`) yields `‖exp w − 1‖ ≥ ‖w‖ − ‖w‖² = ‖w‖(1−‖w‖)`.  Since
`‖w‖ = ‖s−1‖ log 2 ≤ (1/10) log 2`, dividing `‖s−1‖` through and cancelling
`‖s−1‖ ≠ 0` gives the bound.  NO RH CLAIM: a pure local analytic estimate. -/
lemma norm_sdiv_one_sub_two_cpow_le {s : ℂ} (hs1 : s ≠ 1) (hd : ‖s - 1‖ ≤ (1 : ℝ) / 10) :
    ‖(s - 1) / (1 - (2:ℂ)^(1 - s))‖
      ≤ 1 / (Real.log 2 * (1 - (1/10) * Real.log 2)) := by
  have hlog2pos : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- w = (1-s) log 2
  set w := (1 - s) * (Real.log 2 : ℂ) with hw
  have hlog2 : Complex.log (2:ℂ) = (Real.log 2 : ℂ) := by
    have h2 : (2:ℂ) = ((2:ℝ):ℂ) := by norm_num
    rw [h2, ← Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
  have hcpow : (2:ℂ)^(1 - s) = Complex.exp w := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
    congr 1
    rw [hw, hlog2]
    ring
  have hnorm_w : ‖w‖ = ‖s - 1‖ * Real.log 2 := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2pos.le,
      norm_sub_rev]
  have hw_norm_le : ‖w‖ ≤ (1/10) * Real.log 2 := by
    rw [hnorm_w]; gcongr
  have hw_norm_le_one : ‖w‖ ≤ 1 := by
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  -- Taylor remainder: ‖exp w - 1 - w‖ ≤ ‖w‖²
  have hremainder : ‖Complex.exp w - 1 - w‖ ≤ ‖w‖^2 :=
    Complex.norm_exp_sub_one_sub_id_le hw_norm_le_one
  -- reverse triangle: ‖exp w - 1‖ ≥ ‖w‖ - ‖w‖²
  have hlower : ‖Complex.exp w - 1‖ ≥ ‖w‖ - ‖w‖^2 := by
    have h1 : ‖w‖ ≤ ‖Complex.exp w - 1‖ + ‖Complex.exp w - 1 - w‖ := by
      have h := norm_sub_le (Complex.exp w - 1) (Complex.exp w - 1 - w)
      have hwid : (Complex.exp w - 1) - (Complex.exp w - 1 - w) = w := by ring
      rw [hwid] at h
      exact h
    nlinarith
  have hpos : (0:ℝ) < 1 - (1/10) * Real.log 2 := by
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hsn : ‖s - 1‖ ≠ 0 := by
    intro h; apply hs1; rw [← sub_eq_zero]; exact norm_eq_zero.mp h
  have hWpos : (0:ℝ) < ‖w‖ := by
    rw [hnorm_w]
    apply mul_pos
    · exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hsn)
    · exact hlog2pos
  -- ‖w‖ - ‖w‖² = ‖w‖(1 - ‖w‖) ≥ ‖w‖(1 - (1/10) log 2)
  have hlower2 : ‖Complex.exp w - 1‖ ≥ ‖w‖ * (1 - (1/10) * Real.log 2) := by
    have h3 : ‖w‖ - ‖w‖^2 = ‖w‖ * (1 - ‖w‖) := by ring
    calc ‖Complex.exp w - 1‖ ≥ ‖w‖ - ‖w‖^2 := hlower
      _ = ‖w‖ * (1 - ‖w‖) := h3
      _ ≥ ‖w‖ * (1 - (1/10) * Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg w)
        linarith
  calc ‖(s - 1) / (1 - (2:ℂ)^(1 - s))‖
      = ‖s - 1‖ / ‖1 - (2:ℂ)^(1 - s)‖ := by rw [norm_div]
    _ = ‖s - 1‖ / ‖Complex.exp w - 1‖ := by
        have hde : (1:ℂ) - (2:ℂ)^(1 - s) = -(Complex.exp w - 1) := by
          rw [hcpow]; ring
        rw [hde, norm_neg]
    _ ≤ ‖s - 1‖ / (‖w‖ * (1 - (1/10) * Real.log 2)) := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hWpos hpos) hlower2
    _ = ‖s - 1‖ / (‖s - 1‖ * Real.log 2 * (1 - (1/10) * Real.log 2)) := by
        rw [hnorm_w]
    _ = 1 / (Real.log 2 * (1 - (1/10) * Real.log 2)) := by
        field_simp [hsn, hlog2pos.ne', hpos.ne']

/-- η-composition ingredient — J3-D13 region 3 item (v): an explicit upper bound
on `‖η(s)‖ = ‖etaZetaFun s‖ = ‖(1−2^{1−s})·ζ(s)‖` on the eta-engine range
`0 < Re s ≤ 1`, `1−2^{1−s} ≠ 0`.  Route: the engine identity
`‖ζ − etaEuler s K/(1−2^{1−s})‖ ≤ 2^{−K}(1/(Re s+K)+e^{−1})/(‖Γ s‖·‖1−2^{1−s}‖)`
(`etaEuler_engine_bound`), multiplied through by `‖1−2^{1−s}‖` (cancelling the
denominator) using `(1−2^{1−s})·(ζ − etaEuler/(1−2^{1−s})) = etaZetaFun − etaEuler`,
then the triangle inequality.  This is the `‖η‖ ≤ ‖etaEuler s K‖ + tiny` factor
the D(1,0.1) `‖ffun‖` bound composes with `norm_sdiv_one_sub_two_cpow_le`.
NO RH CLAIM: a pure engine-bookkeeping estimate. -/
lemma norm_etaZetaFun_le_etaEuler {s : ℂ} (hs : 0 < s.re) (hσ : s.re ≤ 1)
    (K : ℕ) (hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    ‖OnlineZetaEta4.etaZetaFun s‖
      ≤ ‖etaEuler s K‖
        + (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖ := by
  have hengine := etaEuler_engine_bound s hs hσ K hden
  have hdenorm : ‖(1-(2:ℂ)^(1-s))‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  have hGnorm : ‖Complex.Gamma s‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs)
  have hid : (1-(2:ℂ)^(1-s)) * (riemannZeta s - etaEuler s K / (1-(2:ℂ)^(1-s)))
      = OnlineZetaEta4.etaZetaFun s - etaEuler s K := by
    dsimp [OnlineZetaEta4.etaZetaFun]
    field_simp [hden]
  have hmul : ‖OnlineZetaEta4.etaZetaFun s - etaEuler s K‖
      ≤ ‖(1-(2:ℂ)^(1-s))‖ * ‖riemannZeta s - etaEuler s K / (1-(2:ℂ)^(1-s))‖ := by
    have h := norm_mul_le (1-(2:ℂ)^(1-s))
      (riemannZeta s - etaEuler s K / (1-(2:ℂ)^(1-s)))
    rwa [hid] at h
  have hrem : ‖OnlineZetaEta4.etaZetaFun s - etaEuler s K‖
      ≤ (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖ := by
    calc ‖OnlineZetaEta4.etaZetaFun s - etaEuler s K‖
        ≤ ‖(1-(2:ℂ)^(1-s))‖
          * ‖riemannZeta s - etaEuler s K / (1-(2:ℂ)^(1-s))‖ := hmul
      _ ≤ ‖(1-(2:ℂ)^(1-s))‖
          * ((1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1))
            / (‖Complex.Gamma s‖ * ‖(1-(2:ℂ)^(1-s))‖)) :=
          mul_le_mul_of_nonneg_left hengine (norm_nonneg _)
      _ = (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖ := by
          field_simp [hdenorm, hGnorm]
  calc ‖OnlineZetaEta4.etaZetaFun s‖
      = ‖(OnlineZetaEta4.etaZetaFun s - etaEuler s K) + etaEuler s K‖ := by
        congr 1; ring
    _ ≤ ‖OnlineZetaEta4.etaZetaFun s - etaEuler s K‖ + ‖etaEuler s K‖ := norm_add_le _ _
    _ = ‖etaEuler s K‖ + ‖OnlineZetaEta4.etaZetaFun s - etaEuler s K‖ := by ring
    _ ≤ ‖etaEuler s K‖
        + (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖ := by
        gcongr

/-- Concrete corollary of `norm_etaZetaFun_le_etaEuler`: folding in the shared-core
termwise bound `‖etaEuler s K‖ ≤ K/2` (valid for `Re s ≥ 0`) gives an explicit
`‖η(s)‖ ≤ K/2 + 2^{−K}(1/(Re s+K)+e^{−1})/‖Γ s‖` on the eta-engine range.
NO RH CLAIM. -/
lemma norm_etaZetaFun_le_half_K {s : ℂ} (hs : 0 < s.re) (hσ : s.re ≤ 1)
    (K : ℕ) (hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    ‖OnlineZetaEta4.etaZetaFun s‖
      ≤ (K : ℝ) / 2
        + (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖ := by
  have h1 := norm_etaZetaFun_le_etaEuler hs hσ K hden
  have h2 := norm_etaEuler_le_K_div_two (le_of_lt hs) K
  linarith

/-- **J3-D13 region 3, D(1,1/10) `ffun` assembly** (composes 0556 ratio + 0557 η).
For `s ≠ 1`, `‖s−1‖ ≤ 1/10`, `0 < Re s ≤ 1`, `1−2^{1−s} ≠ 0`:
`ffun s = ((s−1)/(1−2^{1−s}))·etaZetaFun s`, hence
`‖ffun s‖ ≤ [1/(log 2·(1−(1/10)log 2))]·(K/2 + 2^{−K}(1/(Re s+K)+e^{−1})/‖Γ s‖)`. NO RH CLAIM. -/
lemma norm_ffun_le_ratio_mul_eta {s : ℂ} (hs1 : s ≠ 1) (hd : ‖s - 1‖ ≤ (1 : ℝ) / 10)
    (hs : 0 < s.re) (hσ : s.re ≤ 1) (hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) (K : ℕ) :
    ‖OnlineZetaPoleRemoved.ffun s‖
      ≤ (1 / (Real.log 2 * (1 - (1/10) * Real.log 2)))
        * ((K : ℝ) / 2
          + (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖) := by
  have hkey : OnlineZetaPoleRemoved.ffun s
      = ((s - 1) / (1 - (2 : ℂ) ^ (1 - s))) * OnlineZetaEta4.etaZetaFun s := by
    rw [OnlineZetaPoleRemoved.ffun_eq_off_one hs1]
    have heta : OnlineZetaEta4.etaZetaFun s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := rfl
    rw [heta]
    field_simp [hden]
  have hlog2pos : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpos : (0:ℝ) < 1 - (1/10) * Real.log 2 := by
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hratio : (0:ℝ) ≤ 1 / (Real.log 2 * (1 - (1/10) * Real.log 2)) := by positivity
  calc ‖OnlineZetaPoleRemoved.ffun s‖
      = ‖((s - 1) / (1 - (2 : ℂ) ^ (1 - s))) * OnlineZetaEta4.etaZetaFun s‖ := by rw [hkey]
    _ = ‖(s - 1) / (1 - (2 : ℂ) ^ (1 - s))‖ * ‖OnlineZetaEta4.etaZetaFun s‖ := by
        rw [Complex.norm_mul]
    _ ≤ (1 / (Real.log 2 * (1 - (1/10) * Real.log 2))) * ‖OnlineZetaEta4.etaZetaFun s‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact norm_sdiv_one_sub_two_cpow_le hs1 hd
    _ ≤ (1 / (Real.log 2 * (1 - (1/10) * Real.log 2)))
        * ((K : ℝ) / 2
          + (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖) := by
        apply mul_le_mul_of_nonneg_left _ hratio
        exact norm_etaZetaFun_le_half_K hs hσ K hden

/-- **J3-D13 region-3, D(1,1/10) `‖ffun‖` bound, `tiny` made explicit.** Composes
`norm_ffun_le_ratio_mul_eta` (0558) with the wide-band Γ lower bound
`OnlineZetaGammaWide.norm_Gamma_lower_band_wide` (`‖Γ s‖ > 2/5` on `0 < Re s ≤ 1`,
`|Im s| ≤ 6/100`), replacing the engine-error factor
`2^{−K}(1/(Re s+K)+e^{−1})/‖Γ s‖` by `(5/2)·2^{−K}(1/(Re s+K)+e^{−1})`. NO RH CLAIM. -/
lemma norm_ffun_le_D1_explicit {s : ℂ} (hs1 : s ≠ 1) (hd : ‖s - 1‖ ≤ (1 : ℝ) / 10)
    (hs : 0 < s.re) (hσ : s.re ≤ 1) (ht : |s.im| ≤ (6 : ℝ) / 100)
    (hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) (K : ℕ) :
    ‖OnlineZetaPoleRemoved.ffun s‖
      ≤ (1 / (Real.log 2 * (1 - (1/10) * Real.log 2)))
        * ((K : ℝ) / 2 + (5 / 2) * ((1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)))) := by
  have h1 := norm_ffun_le_ratio_mul_eta hs1 hd hs hσ hden K
  have hG : ‖Complex.Gamma s‖ > (2 : ℝ) / 5 :=
    OnlineZetaGammaWide.norm_Gamma_lower_band_wide hs hσ ht
  have hA : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) := by positivity
  have htiny : (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖
      ≤ (5 / 2) * ((1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1))) := by
    have hG' : (2 : ℝ) / 5 ≤ ‖Complex.Gamma s‖ := le_of_lt hG
    calc (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖
        ≤ (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ((2 : ℝ) / 5) :=
          div_le_div_of_nonneg_left hA (by norm_num) hG'
      _ = (5 / 2) * ((1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1))) := by
          field_simp
  have hlog2pos : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpos : (0:ℝ) < 1 - (1/10) * Real.log 2 := by
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hratio : (0 : ℝ) ≤ 1 / (Real.log 2 * (1 - (1/10) * Real.log 2)) := by positivity
  calc ‖OnlineZetaPoleRemoved.ffun s‖
      ≤ (1 / (Real.log 2 * (1 - (1/10) * Real.log 2)))
          * ((K : ℝ) / 2
            + (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖) := h1
    _ ≤ (1 / (Real.log 2 * (1 - (1/10) * Real.log 2)))
          * ((K : ℝ) / 2 + (5 / 2)
            * ((1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)))) := by
        apply mul_le_mul_of_nonneg_left _ hratio
        linarith [htiny]

/-- **J3-D13 region-3 `Re s ≤ 0` sliver: cancellation factor bound.** On the
sliver `−7/100 < Re s ≤ 0`, `|Im s| ≤ 6/100`, `s ≠ 0`, the functional-equation
factor `sin(πs/2)` (vanishing linearly at `s = 0`) over the eta-engine
denominator `1 − 2^s` (also vanishing linearly at `s = 0`) is `≤ 3`: the
`‖s‖` cancels.  Route: `‖sin(πs/2)‖ ≤ (π‖s‖/2)/(1−(π‖s‖/2)²)` via
`norm_sin_le`, and `‖1−2^s‖ ≥ ‖s‖·log 2·(1−‖s‖·log 2)` via the Taylor
remainder `norm_exp_sub_one_sub_id_le`; cancelling `‖s‖` and bounding at
`‖s‖ = 13/100` gives `3`.  Prerequisite for the sliver `‖ζ‖` bound (the pole
of `ζ(1−s)` at `s = 0` cancels against `sin(πs/2)`).  NO RH CLAIM. -/
lemma norm_sin_pi_s_div_two_sdiv_one_sub_two_cpow_le {s : ℂ} (hs0 : s ≠ 0)
    (hσ : -(7 : ℝ) / 100 < s.re) (hσ' : s.re ≤ 0) (hIM : |s.im| ≤ (6 : ℝ) / 100) :
    ‖Complex.sin ((π : ℂ) * s / 2) / (1 - (2 : ℂ) ^ s)‖ ≤ 3 := by
  have hlog2pos : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- shared positivity helpers
  have h13pi_pos : (0:ℝ) < 1 - (13 * Real.pi / 200)^2 := by
    have h1 : (13:ℝ) * Real.pi / 200 < 1 := by nlinarith [Real.pi_lt_d4]
    have h2 : (0:ℝ) < 1 - 13 * Real.pi / 200 := by linarith
    have h3 : (0:ℝ) < 1 + 13 * Real.pi / 200 := by positivity
    have h4 : (0:ℝ) < (1 - 13 * Real.pi / 200) * (1 + 13 * Real.pi / 200) := mul_pos h2 h3
    have h5 : (1 - 13 * Real.pi / 200) * (1 + 13 * Real.pi / 200)
        = 1 - (13 * Real.pi / 200)^2 := by ring
    linarith
  have h13log_pos : (0:ℝ) < 1 - (13/100) * Real.log 2 := by
    have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Real.log_two_gt_d9]
  -- ‖s‖ ≤ 13/100
  have hnorm_s : ‖s‖ ≤ (13 : ℝ) / 100 := by
    have hre : |s.re| ≤ (7:ℝ)/100 := by
      rw [abs_of_nonpos hσ']; linarith
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ (7:ℝ)/100 + (6:ℝ)/100 := add_le_add hre hIM
      _ = (13:ℝ)/100 := by norm_num
  have hnorm_s_pos : (0:ℝ) < ‖s‖ := norm_pos_iff.mpr hs0
  -- v = s * log 2 ; ‖1 − 2^s‖ ≥ ‖v‖(1 − ‖v‖) = ‖s‖ log2 (1 − ‖s‖ log2)
  set v := s * (Real.log 2 : ℂ) with hv
  have hnorm_v : ‖v‖ = ‖s‖ * Real.log 2 := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2pos.le]
  have hv_norm_le : ‖v‖ ≤ (13:ℝ)/100 * Real.log 2 := by
    rw [hnorm_v]; gcongr
  have hv_norm_le_one : ‖v‖ ≤ 1 := by
    have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hcpow : (2:ℂ) ^ s = Complex.exp v := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
    have hlog2 : Complex.log (2:ℂ) = (Real.log 2 : ℂ) := by
      have h2 : (2:ℂ) = ((2:ℝ):ℂ) := by norm_num
      rw [h2, ← Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
    rw [hlog2, hv]; congr 1; ring
  have hremainder : ‖Complex.exp v - 1 - v‖ ≤ ‖v‖^2 :=
    Complex.norm_exp_sub_one_sub_id_le hv_norm_le_one
  have hlower : ‖Complex.exp v - 1‖ ≥ ‖v‖ - ‖v‖^2 := by
    have h1 : ‖v‖ ≤ ‖Complex.exp v - 1‖ + ‖Complex.exp v - 1 - v‖ := by
      have h := norm_sub_le (Complex.exp v - 1) (Complex.exp v - 1 - v)
      have hwid : (Complex.exp v - 1) - (Complex.exp v - 1 - v) = v := by ring
      rw [hwid] at h; exact h
    nlinarith
  have hlower2 : ‖Complex.exp v - 1‖ ≥ ‖v‖ * (1 - ‖v‖) := by
    have h3 : ‖v‖ - ‖v‖^2 = ‖v‖ * (1 - ‖v‖) := by ring
    calc ‖Complex.exp v - 1‖ ≥ ‖v‖ - ‖v‖^2 := hlower
      _ = ‖v‖ * (1 - ‖v‖) := h3
  have hden : ‖(1:ℂ) - (2:ℂ)^s‖ ≥ ‖s‖ * Real.log 2 * (1 - ‖s‖ * Real.log 2) := by
    have hde : (1:ℂ) - (2:ℂ)^s = -(Complex.exp v - 1) := by rw [hcpow]; ring
    have h1 : ‖(1:ℂ) - (2:ℂ)^s‖ = ‖Complex.exp v - 1‖ := by rw [hde, norm_neg]
    have h3 : ‖v‖ * (1 - ‖v‖) = ‖s‖ * Real.log 2 * (1 - ‖s‖ * Real.log 2) := by
      rw [hnorm_v]
    linarith
  -- sin bound
  have hz_norm : ‖(π:ℂ) * s / 2‖ = Real.pi / 2 * ‖s‖ := by
    have h1 : (π:ℂ) * s / 2 = ((Real.pi / 2 : ℝ) : ℂ) * s := by push_cast; ring
    rw [h1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [Real.pi_pos] : (0:ℝ) ≤ Real.pi / 2)]
  have hz_norm_lt_one : ‖(π:ℂ) * s / 2‖ < 1 := by
    rw [hz_norm]
    calc Real.pi / 2 * ‖s‖ ≤ Real.pi / 2 * ((13:ℝ)/100) := by gcongr
      _ < 1 := by nlinarith [Real.pi_lt_d4]
  have hsin : ‖Complex.sin ((π:ℂ) * s / 2)‖
      ≤ (Real.pi / 2 * ‖s‖) / (1 - (Real.pi / 2 * ‖s‖)^2) := by
    have h := norm_sin_le ((π:ℂ) * s / 2) hz_norm_lt_one
    rw [hz_norm] at h; exact h
  -- denominator factors positive
  have hA_pos : (0:ℝ) < 1 - (Real.pi / 2 * ‖s‖)^2 := by
    have h1 : Real.pi / 2 * ‖s‖ = ‖(π:ℂ) * s / 2‖ := hz_norm.symm
    rw [h1]
    nlinarith [hz_norm_lt_one, norm_nonneg ((π:ℂ) * s / 2)]
  have hB_pos : (0:ℝ) < 1 - ‖s‖ * Real.log 2 := by
    have : ‖s‖ * Real.log 2 < 1 := by
      have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      nlinarith
    nlinarith
  have hD_pos : (0:ℝ) < ‖s‖ * Real.log 2 * (1 - ‖s‖ * Real.log 2) := by positivity
  -- main chain
  calc ‖Complex.sin ((π:ℂ) * s / 2) / (1 - (2:ℂ)^s)‖
      = ‖Complex.sin ((π:ℂ) * s / 2)‖ / ‖(1:ℂ) - (2:ℂ)^s‖ := by rw [norm_div]
    _ ≤ ((Real.pi / 2 * ‖s‖) / (1 - (Real.pi / 2 * ‖s‖)^2)) / ‖(1:ℂ) - (2:ℂ)^s‖ := by
        apply div_le_div_of_nonneg_right hsin (norm_nonneg _)
    _ ≤ ((Real.pi / 2 * ‖s‖) / (1 - (Real.pi / 2 * ‖s‖)^2))
          / (‖s‖ * Real.log 2 * (1 - ‖s‖ * Real.log 2)) := by
        apply div_le_div_of_nonneg_left _ hD_pos hden
        exact div_nonneg (by positivity) (by linarith [hA_pos])
    _ = (Real.pi / 2)
          / ((1 - (Real.pi / 2 * ‖s‖)^2) * Real.log 2 * (1 - ‖s‖ * Real.log 2)) := by
        field_simp [hnorm_s_pos.ne', hA_pos.ne', hlog2pos.ne', hB_pos.ne']
    _ ≤ (Real.pi / 2)
          / ((1 - (13 * Real.pi / 200)^2) * Real.log 2 * (1 - (13/100) * Real.log 2)) := by
        apply div_le_div_of_nonneg_left _ _ _
        · linarith [Real.pi_pos]
        · exact mul_pos (mul_pos h13pi_pos hlog2pos) h13log_pos
        · -- D' ≤ D  (denominator decreases as ‖s‖ grows to 13/100)
          have hsq : (Real.pi / 2 * ‖s‖)^2 ≤ (13 * Real.pi / 200)^2 := by
            have hle : Real.pi / 2 * ‖s‖ ≤ 13 * Real.pi / 200 := by
              have h1 : Real.pi / 2 * ‖s‖ ≤ Real.pi / 2 * ((13:ℝ)/100) := by gcongr
              have h2 : Real.pi / 2 * ((13:ℝ)/100) = 13 * Real.pi / 200 := by ring
              linarith
            have hnn1 : (0:ℝ) ≤ Real.pi / 2 * ‖s‖ := by positivity
            have hnn2 : (0:ℝ) ≤ 13 * Real.pi / 200 := by positivity
            calc (Real.pi / 2 * ‖s‖)^2 = (Real.pi / 2 * ‖s‖) * (Real.pi / 2 * ‖s‖) := by ring
              _ ≤ (13 * Real.pi / 200) * (Real.pi / 2 * ‖s‖) := by
                  apply mul_le_mul_of_nonneg_right hle hnn1
              _ ≤ (13 * Real.pi / 200) * (13 * Real.pi / 200) := by
                  apply mul_le_mul_of_nonneg_left hle hnn2
              _ = (13 * Real.pi / 200)^2 := by ring
          have h1 : (1:ℝ) - (13 * Real.pi / 200)^2 ≤ 1 - (Real.pi / 2 * ‖s‖)^2 := by
            linarith
          have h2 : (1:ℝ) - (13/100) * Real.log 2 ≤ 1 - ‖s‖ * Real.log 2 := by
            have hmul : ‖s‖ * Real.log 2 ≤ (13/100) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hnorm_s hlog2pos.le
            linarith
          calc (1 - (13 * Real.pi / 200)^2) * Real.log 2 * (1 - (13/100) * Real.log 2)
              = ((1 - (13 * Real.pi / 200)^2) * Real.log 2) * (1 - (13/100) * Real.log 2) := by
                ring
            _ ≤ ((1 - (Real.pi / 2 * ‖s‖)^2) * Real.log 2) * (1 - (13/100) * Real.log 2) := by
                apply mul_le_mul_of_nonneg_right
                · exact mul_le_mul_of_nonneg_right h1 hlog2pos.le
                · linarith [h13log_pos]
            _ ≤ ((1 - (Real.pi / 2 * ‖s‖)^2) * Real.log 2) * (1 - ‖s‖ * Real.log 2) := by
                apply mul_le_mul_of_nonneg_left h2
                positivity
            _ = (1 - (Real.pi / 2 * ‖s‖)^2) * Real.log 2 * (1 - ‖s‖ * Real.log 2) := by ring
    _ ≤ 3 := by
        have hD : (0:ℝ) <
          (1 - (13 * Real.pi / 200)^2) * Real.log 2 * (1 - (13/100) * Real.log 2) :=
          mul_pos (mul_pos h13pi_pos hlog2pos) h13log_pos
        rw [div_le_iff₀ hD]
        nlinarith [Real.pi_lt_d4, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.pi_pos,
          sq_nonneg (Real.pi - 3), sq_nonneg (Real.log 2 - 693 / 1000)]

/-- Real-Gamma bound on `[1, 2]`: `Real.Gamma y ≤ 2`.  Mirrors the `y < 2`
branch of `realGamma_le_on` with lower endpoint `1`; the sliver has
`Re (1 - s) = 1 - Re s ∈ [1, 107/100]`.  NO RH CLAIM. -/
lemma realGamma_le_two_of_one_le {y : ℝ} (hy1 : (1 : ℝ) ≤ y) (hy2 : y ≤ 2) :
    Real.Gamma y ≤ 2 := by
  have hpos : (0:ℝ) < y := by linarith
  have hrec : Real.Gamma (y + 1) = y * Real.Gamma y := Real.Gamma_add_one (by linarith)
  have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
  have hmem1 : (y + 1) ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by linarith)
  have hmem2 : (3:ℝ) ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by norm_num)
  have hle : Real.Gamma (y + 1) ≤ Real.Gamma (3:ℝ) := hmono hmem1 hmem2 (by linarith)
  have h3 : Real.Gamma (3:ℝ) = 2 := by
    have h : Real.Gamma ((2:ℝ) + 1) = (Nat.factorial 2 : ℝ) := by
      exact_mod_cast Real.Gamma_nat_eq_factorial 2
    have h21 : (3:ℝ) = (2:ℝ) + 1 := by norm_num
    rw [h21, h]; norm_num [Nat.factorial]
  have hle2 : Real.Gamma (y + 1) ≤ 2 := hle.trans h3.le
  have hgy : Real.Gamma y = Real.Gamma (y + 1) / y := by
    rw [eq_div_iff hpos.ne', mul_comm]; exact hrec.symm
  rw [hgy]
  calc Real.Gamma (y + 1) / y ≤ 2 / y := div_le_div_of_nonneg_right hle2 hpos.le
    _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _ = 2 := by norm_num

/-- Sliver Gamma bound: for `−7/100 < Re s ≤ 0`, `‖Complex.Gamma (1 - s)‖ ≤ 2`.
Route: `cGammaLeRealGammaRe` reduces to `Real.Gamma (1 - s).re` and
`realGamma_le_two_of_one_le` bounds it on `Re (1 - s) ∈ [1, 107/100]`.
NO RH CLAIM. -/
lemma norm_Gamma_one_sub_le_two_on_sliver {s : ℂ} (hσ : -(7 : ℝ) / 100 < s.re)
    (hσ' : s.re ≤ 0) : ‖Complex.Gamma (1 - s)‖ ≤ 2 := by
  have hrew : (1 - s : ℂ).re = 1 - s.re := by simp
  have hpos : (0:ℝ) < (1 - s).re := by rw [hrew]; linarith
  have h1 : ‖Complex.Gamma (1 - s)‖ ≤ Real.Gamma (1 - s).re :=
    OnlineZetaGammaBound.cGammaLeRealGammaRe hpos
  have h2 : Real.Gamma (1 - s).re ≤ 2 := by
    rw [hrew]; apply realGamma_le_two_of_one_le <;> linarith
  linarith

/-- Sliver denominator nonvanishing: for `s ≠ 0` with `|Im s| ≤ 6/100`,
`1 - (2 : ℂ) ^ s ≠ 0`.  Route: `2^s = exp (s log 2)`; `exp z = 1` forces
`z = 2πk i`; the imaginary part `Im s · log 2 = 2πk` with `|Im s| ≤ 6/100`
gives `|k| < 1`, so `k = 0` and `s = 0`, contradiction.  NO RH CLAIM. -/
lemma one_sub_two_cpow_ne_zero_of_sliver {s : ℂ} (hs0 : s ≠ 0)
    (hIM : |s.im| ≤ (6 : ℝ) / 100) :
    (1 : ℂ) - (2 : ℂ) ^ s ≠ 0 := by
  intro h
  have h2s : (2 : ℂ) ^ s = 1 := sub_eq_zero.mp h |>.symm
  have hlog2pos : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcpow : (2:ℂ) ^ s = Complex.exp (s * (Real.log 2 : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
    have hlog2 : Complex.log (2:ℂ) = (Real.log 2 : ℂ) := by
      have h2 : (2:ℂ) = ((2:ℝ):ℂ) := by norm_num
      rw [h2, ← Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
    rw [hlog2]; congr 1; ring
  rw [hcpow] at h2s
  rcases Complex.exp_eq_one_iff.mp h2s with ⟨n, hn⟩
  have him : s.im * Real.log 2 = (n : ℝ) * (2 * Real.pi) := by
    have hcon := congr_arg Complex.im hn
    have hL : (s * (Real.log 2 : ℂ)).im = s.im * Real.log 2 := by
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; ring
    have hR : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      rw [Complex.mul_im]; simp
    rw [hL, hR] at hcon
    exact hcon
  have h2pi : (0:ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have heq : |(n : ℝ)| * (2 * Real.pi) = |s.im| * Real.log 2 := by
    have h1 : (n : ℝ) * (2 * Real.pi) = s.im * Real.log 2 := him.symm
    have h3 : |(n : ℝ) * (2 * Real.pi)| = |(n:ℝ)| * (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos h2pi]
    have h4 : |s.im * Real.log 2| = |s.im| * Real.log 2 := by
      rw [abs_mul, abs_of_pos hlog2pos]
    calc |(n:ℝ)| * (2 * Real.pi) = |(n:ℝ) * (2 * Real.pi)| := h3.symm
      _ = |s.im * Real.log 2| := by rw [h1]
      _ = |s.im| * Real.log 2 := h4
  have hle2 : |s.im| * Real.log 2 ≤ (6/100) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hIM hlog2pos.le
  have hlt2 : (6/100) * Real.log 2 < 2 * Real.pi := by
    have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Real.pi_gt_three]
  have hlt : |(n : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by linarith
  have hbound : |(n : ℝ)| < 1 := by
    by_contra hb
    have hb' : (1:ℝ) ≤ |(n:ℝ)| := by linarith
    have hge : (2:ℝ) * Real.pi ≤ |(n:ℝ)| * (2 * Real.pi) := by
      calc (2:ℝ) * Real.pi = (1:ℝ) * (2 * Real.pi) := by ring
        _ ≤ |(n:ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right hb' h2pi.le
    linarith
  have hn0 : n = 0 := by
    have h1 : (-1:ℝ) < (n : ℝ) ∧ (n : ℝ) < (1:ℝ) := abs_lt.mp hbound
    have h2 : (-1:ℤ) < n := by exact_mod_cast h1.1
    have h3 : n < (1:ℤ) := by exact_mod_cast h1.2
    omega
  have hsz : s * (Real.log 2 : ℂ) = 0 := by
    rw [hn, hn0]; simp
  have hs : s = 0 := by
    have hlog2ne : (Real.log 2 : ℂ) ≠ 0 :=
      fun hc => hlog2pos.ne' (Complex.ofReal_eq_zero.mp hc)
    exact mul_eq_zero.mp hsz |>.resolve_right hlog2ne
  exact hs0 hs

/-- Sliver engine identity: for `s ≠ 0` with `Re s ≤ 0`, the eta-engine
identity at `w = 1 - s` (where `Re w ≥ 1`):
`(1 - 2^s) · ζ(1 - s) = etaEuler (1-s) K + etaRemK (1-s) K / Γ(1-s)`.
From `etaIdentityStrip` (`etaStrip w = etaZetaFun w = (1 - 2^(1-w)) ζ w`) and
`etaEuler_split`.  The engine's `Re ≤ 1` hypothesis is NOT needed (it is used
only for the remainder BOUND, not the identity).  NO RH CLAIM. -/
lemma etaEuler_engine_identity_sliver {s : ℂ} (hs0 : s ≠ 0)
    (hσ' : s.re ≤ 0) (K : ℕ) :
    (1 - (2 : ℂ) ^ s) * riemannZeta (1 - s)
      = OnlineZetaEta6.etaEuler (1 - s) K
        + OnlineZetaEta6.etaRemK (1 - s) K / Complex.Gamma (1 - s) := by
  have hrew : (1 - s : ℂ).re = 1 - s.re := by simp
  have hw : (0:ℝ) < (1 - s).re := by rw [hrew]; linarith
  have hs1 : (1:ℂ) - s ≠ 1 := by
    intro h
    apply hs0
    calc s = (1:ℂ) - (1 - s) := by ring
      _ = (1:ℂ) - 1 := by rw [h]
      _ = 0 := by ring
  have h12s : (1:ℂ) - (1 - s) = s := by ring
  have hze : OnlineZetaEta4.etaZetaFun (1 - s)
      = (1 - (2 : ℂ) ^ s) * riemannZeta (1 - s) := by
    simp only [OnlineZetaEta4.etaZetaFun, h12s]
  calc (1 - (2 : ℂ) ^ s) * riemannZeta (1 - s)
      = OnlineZetaEta4.etaZetaFun (1 - s) := hze.symm
    _ = OnlineZetaEta3.etaStrip (1 - s) :=
        (OnlineZetaEta4.etaIdentityStrip (1 - s) hw hs1).symm
    _ = OnlineZetaEta6.etaEuler (1 - s) K
        + OnlineZetaEta6.etaRemK (1 - s) K / Complex.Gamma (1 - s) :=
        OnlineZetaEta6.etaEuler_split (1 - s) hw K

/-- Sliver `‖ζ` assembly: for `s ≠ 0`, `−7/100 < Re s ≤ 0`, `|Im s| ≤ 6/100`,
`‖riemannZeta s‖ ≤ 24`.  Route: FE at `1−s` (D13b template), rewrite
`cos(π(1−s)/2) = sin(πs/2)`, pair `sin(πs/2)` with `1−2^s` via the 0560
cancellation factor (`≤ 3`), multiply through the 0561 engine identity for
`(1−2^s)·ζ(1−s)`, and bound the factors (etaEuler `≤ K/2`, Γ `≤ 2`,
remainder `≤ 1` by the left/right case split).  NO RH CLAIM. -/
theorem norm_zeta_le_on_sliver {s : ℂ} (hs0 : s ≠ 0) (hσ : -(7 : ℝ) / 100 < s.re)
    (hσ' : s.re ≤ 0) (hIM : |s.im| ≤ (6 : ℝ) / 100) :
    ‖riemannZeta s‖ ≤ 24 := by
  -- Re(1-s) facts
  have hrew : (1 - s : ℂ).re = 1 - s.re := by simp
  have hw1 : (1:ℝ) ≤ (1 - s).re := by rw [hrew]; linarith
  have hw2 : (1 - s).re ≤ (107:ℝ) / 100 := by rw [hrew]; linarith
  have hwp : (0:ℝ) < (1 - s).re := by linarith
  -- FE side conditions
  have hnn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n hn
    have hre := congr_arg (·.re) hn
    have h1 : (1 - s : ℂ).re = 1 - s.re := by simp
    have h2 : (-(n : ℂ)).re = -(n : ℝ) := by simp
    rw [h1, h2] at hre
    linarith
  have hsne1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    apply hs0
    calc s = (1:ℂ) - (1 - s) := by ring
      _ = (1:ℂ) - 1 := by rw [h]
      _ = 0 := by ring
  have hFE := riemannZeta_one_sub hnn hsne1
  have hrw : (1 : ℂ) - (1 - s) = s := by ring
  rw [hrw] at hFE
  -- cos(π(1-s)/2) = sin(πs/2)
  have hcos : Complex.cos (π * (1 - s) / 2) = Complex.sin ((π : ℂ) * s / 2) := by
    have h1 : π * (1 - s) / 2 = π / 2 - (π : ℂ) * s / 2 := by
      ring
    rw [h1, Complex.cos_pi_div_two_sub]
  -- engine identity (0561) at K = 3
  have hident := etaEuler_engine_identity_sliver hs0 hσ' 3
  -- denominator nonzero (0561)
  have hden := one_sub_two_cpow_ne_zero_of_sliver hs0 hIM
  -- cancellation factor (0560)
  have hcancel := norm_sin_pi_s_div_two_sdiv_one_sub_two_cpow_le hs0 hσ hσ' hIM
  -- etaEuler bound
  have hetaE := norm_etaEuler_le_K_div_two (by linarith : (0:ℝ) ≤ (1 - s).re) 3
  -- Gamma bound (0561)
  have hgam := norm_Gamma_one_sub_le_two_on_sliver hσ hσ'
  -- Gamma nonzero
  have hGnz : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hwp
  -- (2pi) factor bound (D13b hb2)
  have hb2 : ‖(2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 1 := by
    have hbase : (2 * (π : ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have hre : (-(1 - s) : ℂ).re = s.re - 1 := by simp
    rw [hre]
    calc (2 * π) ^ (s.re - 1) ≤ (2 * π) ^ (0:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hb1 : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  -- remainder bound (case analysis on Re s = 0 vs Re s < 0)
  have hrem : ‖etaRemK (1 - s) 3‖ ≤ 1 := by
    by_cases h : (1 - s).re = 1
    · -- Re s = 0: left remainder bound
      have hL : ‖etaRemK (1 - s) 3‖
          ≤ (1/2:ℝ)^3 * (1/((1 - s).re + 3) + Real.exp (-1)) :=
        etaRemK_norm_bound (1 - s) hwp (by linarith) 3
      have hexp : Real.exp (-1) ≤ 1 := by
        have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        linarith
      calc ‖etaRemK (1 - s) 3‖
          ≤ (1/2:ℝ)^3 * (1/((1 - s).re + 3) + Real.exp (-1)) := hL
        _ ≤ (1/2:ℝ)^3 * (1/((1:ℝ) + 3) + 1) := by gcongr
        _ ≤ 1 := by norm_num
    · -- Re s < 0: Re(1-s) > 1, right remainder bound
      have hgt : (1:ℝ) < (1 - s).re := by
        by_contra hc
        have hle : (1 - s).re ≤ 1 := by linarith
        have heq : (1 - s).re = 1 := by linarith
        exact h heq
      have hR : ‖etaRemK (1 - s) 3‖
          ≤ (1/2:ℝ)^3 * (1/((1 - s).re + 3)
            + (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-1)
            + 2 * (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-(2 * (1 - s).re))) :=
        etaRemK_norm_bound_right hgt 3
      have ht1 : 1/((1 - s).re + 3) ≤ 1/4 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
        linarith
      have hrpow : (2 * (1 - s).re)^((1 - s).re - 1) ≤ 2 * (1 - s).re := by
        calc (2 * (1 - s).re)^((1 - s).re - 1) ≤ (2 * (1 - s).re)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 2 * (1 - s).re := Real.rpow_one _
      have hexp1 : Real.exp (-1) ≤ 1 := by
        have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        linarith
      have hexp2 : Real.exp (-(2 * (1 - s).re)) ≤ 1 := by
        have h1 : Real.exp (-(2 * (1 - s).re)) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hp2 : (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-1) ≤ (214:ℝ)/100 := by
        calc (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-1)
            ≤ (2 * (1 - s).re) * Real.exp (-1) :=
              mul_le_mul_of_nonneg_right hrpow (by positivity)
          _ ≤ (2 * (1 - s).re) * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (by linarith)
          _ = 2 * (1 - s).re := by ring
          _ ≤ (214:ℝ)/100 := by linarith
      have hstep : (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-(2 * (1 - s).re))
          ≤ (214:ℝ)/100 := by
        calc (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-(2 * (1 - s).re))
            ≤ (2 * (1 - s).re) * Real.exp (-(2 * (1 - s).re)) :=
              mul_le_mul_of_nonneg_right hrpow (by positivity)
          _ ≤ (2 * (1 - s).re) * 1 :=
              mul_le_mul_of_nonneg_left hexp2 (by linarith)
          _ = 2 * (1 - s).re := by ring
          _ ≤ (214:ℝ)/100 := by linarith
      have hp3 : 2 * (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-(2 * (1 - s).re))
          ≤ 2 * ((214:ℝ)/100) := by
        calc 2 * (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-(2 * (1 - s).re))
            = 2 * ((2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-(2 * (1 - s).re))) := by ring
          _ ≤ 2 * ((214:ℝ)/100) :=
              mul_le_mul_of_nonneg_left hstep (by norm_num)
      calc ‖etaRemK (1 - s) 3‖
          ≤ (1/2:ℝ)^3 * (1/((1 - s).re + 3)
            + (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-1)
            + 2 * (2 * (1 - s).re)^((1 - s).re - 1) * Real.exp (-(2 * (1 - s).re))) := hR
        _ ≤ (1/2:ℝ)^3 * (1/4 + (214:ℝ)/100 + 2 * ((214:ℝ)/100)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            linarith [ht1, hp2, hp3]
        _ ≤ 1 := by norm_num
  -- pointwise identity
  have hζ1 : riemannZeta (1 - s)
      = (etaEuler (1 - s) 3 + etaRemK (1 - s) 3 / Complex.Gamma (1 - s))
        / (1 - (2:ℂ)^s) := by
    rw [eq_div_iff hden, mul_comm]
    exact hident
  have hpoint : riemannZeta s
      = (2:ℂ) * (2 * (π:ℂ))^(-(1 - s))
        * (Complex.sin ((π:ℂ) * s / 2) / (1 - (2:ℂ)^s))
        * (Complex.Gamma (1 - s) * etaEuler (1 - s) 3 + etaRemK (1 - s) 3) := by
    rw [hFE, hcos, hζ1]
    field_simp [hGnz, hden]
  have hlast : ‖Complex.Gamma (1 - s) * etaEuler (1 - s) 3 + etaRemK (1 - s) 3‖
      ≤ 2 * ((3:ℝ)/2) + 1 := by
    calc ‖Complex.Gamma (1 - s) * etaEuler (1 - s) 3 + etaRemK (1 - s) 3‖
        ≤ ‖Complex.Gamma (1 - s) * etaEuler (1 - s) 3‖ + ‖etaRemK (1 - s) 3‖ :=
          norm_add_le _ _
      _ = ‖Complex.Gamma (1 - s)‖ * ‖etaEuler (1 - s) 3‖ + ‖etaRemK (1 - s) 3‖ := by
          rw [norm_mul]
      _ ≤ 2 * ((3:ℝ)/2) + 1 := by
          have h1 : ‖Complex.Gamma (1 - s)‖ * ‖etaEuler (1 - s) 3‖ ≤ 2 * ((3:ℝ)/2) :=
            mul_le_mul hgam hetaE (norm_nonneg _) (by norm_num)
          linarith [h1, hrem]
  calc ‖riemannZeta s‖
      = ‖(2:ℂ) * (2 * (π:ℂ))^(-(1 - s))
          * (Complex.sin ((π:ℂ) * s / 2) / (1 - (2:ℂ)^s))
          * (Complex.Gamma (1 - s) * etaEuler (1 - s) 3 + etaRemK (1 - s) 3)‖ := by
        rw [hpoint]
    _ = ‖(2:ℂ)‖ * ‖(2 * (π:ℂ))^(-(1 - s))‖
          * ‖Complex.sin ((π:ℂ) * s / 2) / (1 - (2:ℂ)^s)‖
          * ‖Complex.Gamma (1 - s) * etaEuler (1 - s) 3 + etaRemK (1 - s) 3‖ := by
        simp
    _ ≤ 2 * 1 * 3 * (2 * ((3:ℝ)/2) + 1) := by
        gcongr
    _ = 24 := by norm_num

/-- The imaginary part of `2 ^ s`: `Im(2^s) = 2^{Re s} · sin(Im s · log 2)`,
via `2^s = exp(log 2 · s) = exp(Re s · log 2) · (cos + I·sin)`.  Helper for
the high-band eta-engine denominator lower bound.  NO RH CLAIM. -/
lemma two_cpow_im (s : ℂ) :
    ((2 : ℂ) ^ s).im = (2 : ℝ) ^ s.re * Real.sin (s.im * Real.log 2) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [Complex.cpow_def_of_ne_zero h2]
  have hlog : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.ofReal_re]
      congr 1
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [Complex.log_im, Complex.ofReal_im]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
  rw [hlog, Complex.exp_im]
  have hre : (((Real.log 2 : ℝ) : ℂ) * s).re = Real.log 2 * s.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have him : (((Real.log 2 : ℝ) : ℂ) * s).im = Real.log 2 * s.im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hre, him]
  have hexp : Real.exp (Real.log 2 * s.re) = (2 : ℝ) ^ s.re := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [hexp, mul_comm (Real.log 2 : ℝ) s.im]

/-- **High-band eta-engine denominator lower bound.**  For any `s : ℂ`,

`‖1 − 2^s‖ ≥ 2^{Re s} · |sin(Im s · log 2)|`,

via `‖1 − z‖ ≥ |Im z|` and `Im(2^s) = 2^{Re s} sin(Im s log 2)`
(`two_cpow_im`).  This is the denominator lower bound the region-4 (annulus
high band `|Im s| ≈ 14`) eta-engine route needs: there `2^s` oscillates on a
circle of radius `2^{Re s}`, so the thin-band bound `2^{1−σ} − 1` (which needs
small `|Im|`) does not apply, but the imaginary-part bound does.  NO RH CLAIM. -/
lemma norm_one_sub_two_cpow_ge_im (s : ℂ) :
    ‖(1 : ℂ) - (2 : ℂ) ^ s‖ ≥ (2 : ℝ) ^ s.re * |Real.sin (s.im * Real.log 2)| := by
  have h1 : |((1 : ℂ) - (2 : ℂ) ^ s).im| ≤ ‖(1 : ℂ) - (2 : ℂ) ^ s‖ :=
    Complex.abs_im_le_norm _
  have h2 : ((1 : ℂ) - (2 : ℂ) ^ s).im = -((2 : ℂ) ^ s).im := by
    rw [Complex.sub_im, Complex.one_im]; ring
  rw [h2, abs_neg, two_cpow_im] at h1
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ s.re := by positivity
  rw [abs_mul, abs_of_nonneg hpos] at h1
  exact h1

/-- **High-band sine certification.**  For `1411/100 ≤ t ≤ 71/5`,

`|sin(t·log 2)| ≥ 1/3`.

Route: reduce `sin(t·log 2) = −sin(t·log 2 − 3π)` (via `sin_sub_two_pi` +
`sin_sub_pi`); the reduced angle `t·log 2 − 3π ∈ [7/20, π/2]` (numeric bounds
`log_two_gt_d9`/`log_two_lt_d9`, `pi_gt_d4`/`pi_lt_d4`), so by monotonicity
`sin(t·log 2 − 3π) ≥ sin(7/20) ≥ 7/20 − (7/20)³/6 ≥ 1/3` (`sin_ge_sub_cube`).
This certifies the high-band eta-engine denominator `‖1−2^{1−s}‖ ≥ 1/3`
(`norm_one_sub_two_cpow_ge_high_band`).  NO RH CLAIM. -/
lemma abs_sin_im_mul_log_two_ge {t : ℝ} (ht1 : (1411 : ℝ) / 100 ≤ t) (ht2 : t ≤ (71 : ℝ) / 5) :
    |Real.sin (t * Real.log 2)| ≥ (1:ℝ)/3 := by
  set x := t * Real.log 2 with hx
  have hlog2pos : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hred : Real.sin (x - 3*Real.pi) = -Real.sin x := by
    have h : x - 3*Real.pi = (x - Real.pi) - 2*Real.pi := by ring
    rw [h, Real.sin_sub_two_pi, Real.sin_sub_pi]
  have hlo : (7:ℝ)/20 ≤ x - 3*Real.pi := by
    have h1 : (1411:ℝ)/100 * Real.log 2 ≤ t * Real.log 2 :=
      mul_le_mul_of_nonneg_right ht1 hlog2pos.le
    have h2 : (1411:ℝ)/100 * (0.6931471803:ℝ) < (1411:ℝ)/100 * Real.log 2 :=
      mul_lt_mul_of_pos_left Real.log_two_gt_d9 (by norm_num)
    have h3 : 3 * Real.pi < 3 * (3.1416:ℝ) := by linarith [Real.pi_lt_d4]
    have h4 : (1411:ℝ)/100 * (0.6931471803:ℝ) - 3*(3.1416:ℝ) ≥ (7:ℝ)/20 := by norm_num
    linarith
  have hhi : x - 3*Real.pi ≤ Real.pi/2 := by
    have h1 : t * Real.log 2 ≤ (71:ℝ)/5 * Real.log 2 :=
      mul_le_mul_of_nonneg_right ht2 hlog2pos.le
    have h2 : (71:ℝ)/5 * Real.log 2 < (71:ℝ)/5 * (0.6931471808:ℝ) :=
      mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by norm_num)
    have h3 : (7:ℝ) * Real.pi / 2 > (7:ℝ) * (3.1415:ℝ) / 2 := by linarith [Real.pi_gt_d4]
    have h4 : (71:ℝ)/5 * (0.6931471808:ℝ) ≤ (7:ℝ) * (3.1415:ℝ) / 2 := by norm_num
    linarith
  have hmono : Real.sin ((7:ℝ)/20) ≤ Real.sin (x - 3*Real.pi) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhi hlo
  have hcubic : Real.sin ((7:ℝ)/20) ≥ (1:ℝ)/3 := by
    have h := Real.sin_ge_sub_cube (show (0:ℝ) ≤ 7/20 by norm_num)
    have hnum : (7:ℝ)/20 - (7/20:ℝ)^3/6 ≥ (1:ℝ)/3 := by norm_num
    linarith
  have hnn : (0:ℝ) ≤ Real.sin (x - 3*Real.pi) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
  have habs : |Real.sin x| = Real.sin (x - 3*Real.pi) := by
    have hsgn : Real.sin x = -Real.sin (x - 3*Real.pi) := by linarith [hred]
    rw [hsgn, abs_neg, abs_of_nonneg hnn]
  rw [habs]
  linarith [hmono, hcubic]

/-- **J3-D13 region-4 high-band eta-engine denominator lower bound.**  For
`Re s ≤ 1` and `1411/100 ≤ Im s ≤ 71/5` (the annulus high band),

`‖1 − 2^{1−s}‖ ≥ 1/3`.

Composes the 0563 imaginary-part bound `norm_one_sub_two_cpow_ge_im` at `1−s`
(`‖1−2^{1−s}‖ ≥ 2^{1−Re s}·|sin(Im(1−s)·log 2)|`) with the sine certification
`abs_sin_im_mul_log_two_ge` (`|sin(Im s·log 2)| ≥ 1/3`, using `sin` oddness) and
`2^{1−Re s} ≥ 1` (from `Re s ≤ 1`).  This is the denominator lower bound the
region-4 eta-engine `‖ζ‖` upper bound needs.  NO RH CLAIM. -/
lemma norm_one_sub_two_cpow_ge_high_band {s : ℂ} (hσ : s.re ≤ 1)
    (ht1 : (1411 : ℝ) / 100 ≤ s.im) (ht2 : s.im ≤ (71 : ℝ) / 5) :
    ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ ≥ (1:ℝ)/3 := by
  have h0563 := norm_one_sub_two_cpow_ge_im (1 - s)
  have hre : (1 - s : ℂ).re = 1 - s.re := by simp
  have him : (1 - s : ℂ).im = -s.im := by simp
  rw [hre, him] at h0563
  have hpow : (1:ℝ) ≤ (2:ℝ) ^ (1 - s.re) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hsin : |Real.sin ((-s.im) * Real.log 2)| = |Real.sin (s.im * Real.log 2)| := by
    have : (-s.im) * Real.log 2 = -(s.im * Real.log 2) := by ring
    rw [this, Real.sin_neg, abs_neg]
  have hsinGe : |Real.sin (s.im * Real.log 2)| ≥ (1:ℝ)/3 :=
    abs_sin_im_mul_log_two_ge ht1 ht2
  calc ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖
      ≥ (2:ℝ) ^ (1 - s.re) * |Real.sin ((-s.im) * Real.log 2)| := h0563
    _ = (2:ℝ) ^ (1 - s.re) * |Real.sin (s.im * Real.log 2)| := by rw [hsin]
    _ ≥ (1:ℝ) * ((1:ℝ)/3) := by gcongr
    _ = (1:ℝ)/3 := by ring

/-- **J3-D13 region-4 `‖ζ‖` upper bound (high band, tight-Γ sub-band).**  For
`0 < Re s ≤ 1` and `1414/100 ≤ Im s ≤ 709/50`,

`‖riemannZeta s‖ ≤ 76`.

Route: the eta engine at K = 50 (`etaEuler_engine_bound`, height-free on
`0 < Re s ≤ 1`), the denominator lower bound `‖1−2^{1−s}‖ ≥ 1/3`
(`norm_one_sub_two_cpow_ge_high_band`), the TIGHT Gamma lower bound
`OnlineZetaGammaUpperBand.norm_Gamma_upper_band` (`‖Γ s‖ > 41/10^15`), and the
termwise `‖etaEuler s 50‖ ≤ 25`.  Main term `≤ 25/(1/3) = 75`; the engine error
`2^{-50}(1/(Re s+50)+e^{-1})/(‖Γ s‖·‖1−2^{1−s}‖) ≤ 1` by exact rational
arithmetic (`2^50 = 1125899906842624`).  Total `≤ 76`.  This covers the
sub-band where the tight Gamma bound lives; the full high band extends via the
J1-out engine Gamma bound at larger K.  NO RH CLAIM. -/
theorem norm_zeta_le_high_band {s : ℂ} (hσ0 : 0 < s.re) (hσ : s.re ≤ 1)
    (ht1 : (1414 : ℝ) / 100 ≤ s.im) (ht2 : s.im ≤ (709 : ℝ) / 50) :
    ‖riemannZeta s‖ ≤ 76 := by
  have hden3 : ‖(1:ℂ) - (2:ℂ)^(1-s)‖ ≥ (1:ℝ)/3 :=
    norm_one_sub_two_cpow_ge_high_band hσ (by linarith) (by linarith)
  have hden : (1:ℂ) - (2:ℂ)^(1-s) ≠ 0 := by
    intro h; rw [h] at hden3; norm_num at hden3
  have hG : ‖Complex.Gamma s‖ > (41:ℝ)/10^15 :=
    OnlineZetaGammaUpperBand.norm_Gamma_upper_band hσ0 hσ ht1 ht2
  have hK2 : ‖etaEuler s 50‖ ≤ (25:ℝ) := by
    have h := norm_etaEuler_le_K_div_two (le_of_lt hσ0) 50
    norm_num at h ⊢; linarith
  have hengine : ‖riemannZeta s - etaEuler s 50/(1-(2:ℂ)^(1-s))‖ ≤
      (1/2:ℝ)^50 * (1/(s.re + (50:ℝ)) + Real.exp (-1)) /
        (‖Complex.Gamma s‖ * ‖(1:ℂ) - (2:ℂ)^(1-s)‖) :=
    etaEuler_engine_bound s hσ0 hσ 50 hden
  have hterm : ‖etaEuler s 50/(1-(2:ℂ)^(1-s))‖ ≤ (75:ℝ) := by
    rw [norm_div]
    calc ‖etaEuler s 50‖ / ‖(1:ℂ)-(2:ℂ)^(1-s)‖ ≤ (25:ℝ)/((1:ℝ)/3) := by gcongr
      _ = (75:ℝ) := by norm_num
  have heng : (1/2:ℝ)^50 * (1/(s.re+(50:ℝ)) + Real.exp (-1)) /
      (‖Complex.Gamma s‖ * ‖(1:ℂ)-(2:ℂ)^(1-s)‖) ≤ (1:ℝ) := by
    have hN : (1/2:ℝ)^50 * (1/(s.re+(50:ℝ)) + Real.exp (-1))
        ≤ (1/2:ℝ)^50 * ((51:ℝ)/50) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : 1/(s.re+(50:ℝ)) ≤ (1:ℝ)/50 := by
        apply one_div_le_one_div_of_le (by linarith)
        linarith
      have h2 : Real.exp (-1) ≤ (1:ℝ) := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hD : ‖Complex.Gamma s‖ * ‖(1:ℂ)-(2:ℂ)^(1-s)‖
        > ((41:ℝ)/10^15) * ((1:ℝ)/3) := by
      have hdpos : (0:ℝ) < ‖(1:ℂ)-(2:ℂ)^(1-s)‖ := by linarith
      have h1 : ((41:ℝ)/10^15) * ‖(1:ℂ)-(2:ℂ)^(1-s)‖
          < ‖Complex.Gamma s‖ * ‖(1:ℂ)-(2:ℂ)^(1-s)‖ :=
        mul_lt_mul_of_pos_right hG hdpos
      have h2 : ((41:ℝ)/10^15) * ((1:ℝ)/3)
          ≤ ((41:ℝ)/10^15) * ‖(1:ℂ)-(2:ℂ)^(1-s)‖ :=
        mul_le_mul_of_nonneg_left hden3 (by norm_num)
      linarith
    calc (1/2:ℝ)^50 * (1/(s.re+(50:ℝ)) + Real.exp (-1)) /
        (‖Complex.Gamma s‖ * ‖(1:ℂ)-(2:ℂ)^(1-s)‖)
        ≤ (1/2:ℝ)^50 * ((51:ℝ)/50) / (((41:ℝ)/10^15)*((1:ℝ)/3)) := by gcongr
      _ ≤ (1:ℝ) := by
          have h2pow : (2:ℝ)^50 = 1125899906842624 := by norm_num
          have hmain : (1/2:ℝ)^50 * ((51:ℝ)/50) / (((41:ℝ)/10^15)*((1:ℝ)/3))
              ≤ 1 := by
            rw [show (1/2:ℝ)^50 = 1/(2:ℝ)^50 by
              rw [one_div, inv_pow]; norm_num]
            rw [h2pow]
            norm_num
          exact hmain
  calc ‖riemannZeta s‖
      ≤ ‖riemannZeta s - etaEuler s 50/(1-(2:ℂ)^(1-s))‖
        + ‖etaEuler s 50/(1-(2:ℂ)^(1-s))‖ := by
          have h := norm_add_le (riemannZeta s - etaEuler s 50/(1-(2:ℂ)^(1-s)))
            (etaEuler s 50/(1-(2:ℂ)^(1-s)))
          have hEq : (riemannZeta s - etaEuler s 50/(1-(2:ℂ)^(1-s)))
            + etaEuler s 50/(1-(2:ℂ)^(1-s)) = riemannZeta s := by ring
          rw [hEq] at h; exact h
    _ ≤ (1:ℝ) + (75:ℝ) := by
        have h1 : ‖riemannZeta s - etaEuler s 50/(1-(2:ℂ)^(1-s))‖ ≤ (1:ℝ) :=
          by linarith [hengine, heng]
        linarith [h1, hterm]
    _ = (76:ℝ) := by norm_num
/-- **J3-D13 region-4 `‖ζ‖` upper bound, FULL J1-out high band.**  For
`0 < Re s ≤ 1` and `t_lo ≤ Im s ≤ t_hi2` (the J1-out engine band
`[14.1199499, 14.2]`, which contains the α-annulus high band
`[14.12022, 14.19753]`),

`‖riemannZeta s‖ ≤ 121`.

Route: the eta engine at K = 80 (height-free on `0 < Re s ≤ 1`), the J1-out
engine Γ lower bound `OnlineZetaJ1Engine.norm_Gamma_lower_J1out`
(`Glo2 = 3.32e-24 ≤ ‖Γ s‖`), the denominator bound `‖1−2^{1−s}‖ ≥ 1/3`
(`norm_one_sub_two_cpow_ge_high_band`, whose band `[14.11, 14.2]` contains the
J1-out band), and termwise `‖etaEuler s 80‖ ≤ 40`.  Main term `≤ 40/(1/3) = 120`;
the engine error `2^{-80}(1/(Re s+80)+e^{-1})/(‖Γ s‖·‖1−2^{1−s}‖) ≤ 1` via the
chain `(1/2)^80·(81/80) ≤ Glo2·(1/3) ≤ ‖Γ s‖·‖1−2^{1−s}‖` and exact rational
arithmetic (`2^80 = 1208925819614629174706176`).  Total `≤ 121`.  This completes
the region-4 high-band `‖ζ‖` upper bound on the band the Fourier contour shift
needs.  NO RH CLAIM. -/
theorem norm_zeta_le_high_band_J1out {s : ℂ} (hσ0 : 0 < s.re) (hσ : s.re ≤ 1)
    (htlo : OnlineZetaJ1Engine.t_lo ≤ s.im) (hthi : s.im ≤ OnlineZetaJ1Engine.t_hi2) :
    ‖riemannZeta s‖ ≤ 121 := by
  have htlo' : (1411:ℝ)/100 ≤ s.im := by
    have h : (1411:ℝ)/100 ≤ OnlineZetaJ1Engine.t_lo := by
      have hv : OnlineZetaJ1Engine.t_lo = (141199499053:ℝ)/10000000000 := rfl
      rw [hv]
      norm_num
    linarith
  have hthi' : s.im ≤ (71:ℝ)/5 := by
    have h : OnlineZetaJ1Engine.t_hi2 = (71:ℝ)/5 := rfl
    linarith
  have hden3 : ‖(1:ℂ) - (2:ℂ)^(1-s)‖ ≥ (1:ℝ)/3 :=
    norm_one_sub_two_cpow_ge_high_band hσ htlo' hthi'
  have hden : (1:ℂ) - (2:ℂ)^(1-s) ≠ 0 := by
    intro h; rw [h] at hden3; norm_num at hden3
  have hG : OnlineZetaJ1Engine.Glo2 ≤ ‖Complex.Gamma s‖ :=
    OnlineZetaJ1Engine.norm_Gamma_lower_J1out hσ0 hσ htlo hthi
  have hK2 : ‖etaEuler s 80‖ ≤ (40:ℝ) := by
    have h := norm_etaEuler_le_K_div_two (le_of_lt hσ0) 80
    norm_num at h ⊢; linarith
  have hengine : ‖riemannZeta s - etaEuler s 80/(1-(2:ℂ)^(1-s))‖ ≤
      (1/2:ℝ)^80 * (1/(s.re + (80:ℝ)) + Real.exp (-1)) /
        (‖Complex.Gamma s‖ * ‖(1:ℂ) - (2:ℂ)^(1-s)‖) :=
    etaEuler_engine_bound s hσ0 hσ 80 hden
  have hterm : ‖etaEuler s 80/(1-(2:ℂ)^(1-s))‖ ≤ (120:ℝ) := by
    rw [norm_div]
    calc ‖etaEuler s 80‖ / ‖(1:ℂ)-(2:ℂ)^(1-s)‖ ≤ (40:ℝ)/((1:ℝ)/3) := by gcongr
      _ = (120:ℝ) := by norm_num
  have heng : (1/2:ℝ)^80 * (1/(s.re+(80:ℝ)) + Real.exp (-1)) /
      (‖Complex.Gamma s‖ * ‖(1:ℂ)-(2:ℂ)^(1-s)‖) ≤ (1:ℝ) := by
    have hN : (1/2:ℝ)^80 * (1/(s.re+(80:ℝ)) + Real.exp (-1))
        ≤ (1/2:ℝ)^80 * ((81:ℝ)/80) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : 1/(s.re+(80:ℝ)) ≤ (1:ℝ)/80 := by
        apply one_div_le_one_div_of_le (by linarith)
        linarith
      have h2 : Real.exp (-1) ≤ (1:ℝ) := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hD : OnlineZetaJ1Engine.Glo2 * ((1:ℝ)/3)
        ≤ ‖Complex.Gamma s‖ * ‖(1:ℂ)-(2:ℂ)^(1-s)‖ :=
      mul_le_mul hG hden3 (by norm_num) (norm_nonneg _)
    have hNumGlo : (1/2:ℝ)^80 * ((81:ℝ)/80)
        ≤ OnlineZetaJ1Engine.Glo2 * ((1:ℝ)/3) := by
      have hGlo : OnlineZetaJ1Engine.Glo2
          = (16611811990177:ℝ)/5000000000000000000000000 := rfl
      rw [hGlo]
      have h2pow : (2:ℝ)^80 = 1208925819614629174706176 := by norm_num
      rw [show (1/2:ℝ)^80 = 1/(2:ℝ)^80 by rw [one_div, inv_pow]; norm_num, h2pow]
      norm_num
    have hdenomPos : (0:ℝ) < ‖Complex.Gamma s‖ * ‖(1:ℂ)-(2:ℂ)^(1-s)‖ :=
      mul_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hσ0))
        (norm_pos_iff.mpr hden)
    have hfinal : (1/2:ℝ)^80 * (1/(s.re+(80:ℝ)) + Real.exp (-1))
        ≤ ‖Complex.Gamma s‖ * ‖(1:ℂ)-(2:ℂ)^(1-s)‖ := by
      linarith [hN, hNumGlo, hD]
    exact (div_le_one hdenomPos).mpr hfinal
  calc ‖riemannZeta s‖
      ≤ ‖riemannZeta s - etaEuler s 80/(1-(2:ℂ)^(1-s))‖
        + ‖etaEuler s 80/(1-(2:ℂ)^(1-s))‖ := by
          have h := norm_add_le (riemannZeta s - etaEuler s 80/(1-(2:ℂ)^(1-s)))
            (etaEuler s 80/(1-(2:ℂ)^(1-s)))
          have hEq : (riemannZeta s - etaEuler s 80/(1-(2:ℂ)^(1-s)))
            + etaEuler s 80/(1-(2:ℂ)^(1-s)) = riemannZeta s := by ring
          rw [hEq] at h; exact h
    _ ≤ (1:ℝ) + (120:ℝ) := by
        have h1 : ‖riemannZeta s - etaEuler s 80/(1-(2:ℂ)^(1-s))‖ ≤ (1:ℝ) :=
          by linarith [hengine, heng]
        linarith [h1, hterm]
    _ = (121:ℝ) := by norm_num

/-- Helper: lift a `‖ζ s‖ ≤ M` bound to the ffun level off `s = 1`. -/
lemma norm_ffun_le_of_norm_zeta_le {s : ℂ} (hs1 : s ≠ 1) {M : ℝ}
    (h : ‖riemannZeta s‖ ≤ M) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * M := by
  rw [OnlineZetaPoleRemoved.ffun_eq_off_one hs1, norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- Region 1 (Re s ≥ 1.07) ffun-level lift. -/
lemma norm_ffun_le_of_one_le_re {s : ℂ} (hs : (107 : ℝ) / 100 ≤ s.re) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * 16 := by
  apply norm_ffun_le_of_norm_zeta_le
  · intro h; rw [h] at hs; norm_num at hs
  · exact norm_zeta_le_of_one_le_re' hs

/-- Region 2 (Re s ≤ −0.07) ffun-level lift. -/
lemma norm_ffun_le_of_re_le {s : ℂ} (hσ : s.re ≤ -(7 : ℝ) / 100)
    (hσ' : -(67 : ℝ) / 10 ≤ s.re) (hIM : |s.im| ≤ 143 / 10) :
    ‖OnlineZetaPoleRemoved.ffun s‖
      ≤ ‖s - 1‖ * (2 * 5040 * 16 * ((2.7182818286:ℝ)^22 * (867/500))) := by
  apply norm_ffun_le_of_norm_zeta_le
  · intro h; rw [h] at hσ; norm_num at hσ
  · exact norm_zeta_le_of_re_le hσ hσ' hIM

/-- Region 3 thin band (0 < Re s ≤ 93/100, |Im| ≤ 6/100) ffun-level lift. -/
lemma norm_ffun_le_thin_band {s : ℂ} (hσ0 : 0 < s.re) (hσ : s.re ≤ (93 : ℝ) / 100)
    (ht : |s.im| ≤ (6 : ℝ) / 100) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * 41 := by
  apply norm_ffun_le_of_norm_zeta_le
  · intro h; rw [h] at hσ; norm_num at hσ
  · exact norm_zeta_le_thin_band hσ0 hσ ht

/-- Region 3 sliver (−7/100 < Re s ≤ 0, |Im| ≤ 6/100) ffun-level lift. -/
lemma norm_ffun_le_on_sliver {s : ℂ} (hs0 : s ≠ 0) (hσ : -(7 : ℝ) / 100 < s.re)
    (hσ' : s.re ≤ 0) (hIM : |s.im| ≤ (6 : ℝ) / 100) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * 24 := by
  apply norm_ffun_le_of_norm_zeta_le
  · intro h; rw [h] at hσ'; norm_num at hσ'
  · exact norm_zeta_le_on_sliver hs0 hσ hσ' hIM

/-- Region 4 full J1-out high band ffun-level lift. -/
lemma norm_ffun_le_high_band_J1out {s : ℂ} (hσ0 : 0 < s.re) (hσ : s.re ≤ 1)
    (htlo : OnlineZetaJ1Engine.t_lo ≤ s.im) (hthi : s.im ≤ OnlineZetaJ1Engine.t_hi2) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * 121 := by
  apply norm_ffun_le_of_norm_zeta_le
  · intro h; rw [h] at htlo
    have : OnlineZetaJ1Engine.t_lo ≤ (0 : ℝ) := by simpa using htlo
    have : (0 : ℝ) < OnlineZetaJ1Engine.t_lo := by
      have hv : OnlineZetaJ1Engine.t_lo = (141199499053:ℝ)/10000000000 := rfl
      rw [hv]; norm_num
    linarith
  · exact norm_zeta_le_high_band_J1out hσ0 hσ htlo hthi

/-- Region 4 high-band left gap `-(7/100) < Re s ≤ 0`, `1 ≤ Im s ≤ 709/50` (0568). The
functional equation maps `s ↦ 1 - s` with `Re (1 - s) ∈ [1, 107/100]`; there
`riemannZeta_linear_growth` (δ = 1) gives `‖ζ (1 - s)‖ ≤ (7/2) * Im s`. The constant is crude
but keeps the whole-annulus `‖ffun‖` assembly finite on this edge. -/
lemma norm_zeta_le_high_band_left {s : ℂ} (hσ : -(7 : ℝ) / 100 < s.re) (hσ' : s.re ≤ 0)
    (hIM : (1 : ℝ) ≤ s.im) (hIM' : s.im ≤ (709 : ℝ) / 50) :
    ‖riemannZeta s‖
      ≤ 2 * 1 * 2 * ((2.7182818286:ℝ)^22 * (867/500)) * ((7/2) * (709/50)) := by
  have hnn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n hn
    have hre := congr_arg (·.re) hn
    have h1 : (1 - s : ℂ).re = 1 - s.re := by simp
    have h2 : (-(n : ℂ)).re = -(n : ℝ) := by simp
    rw [h1, h2] at hre
    linarith
  have hsne1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    have him : (1 - s : ℂ).im = (1 : ℂ).im := congr_arg (·.im) h
    have h3 : (1 - s : ℂ).im = -s.im := by simp
    have h4 : (1 : ℂ).im = 0 := by simp
    rw [h3, h4] at him
    linarith
  have hFE := riemannZeta_one_sub hnn hsne1
  have hrw : (1 : ℂ) - (1 - s) = s := by ring
  rw [hrw] at hFE
  have hb1 : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  have hb2 : ‖(2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 1 := by
    have hbase : (2 * (π : ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have hre : (-(1 - s) : ℂ).re = s.re - 1 := by simp
    rw [hre]
    calc (2 * π) ^ (s.re - 1) ≤ (2 * π) ^ (0:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hb3 : ‖Complex.Gamma (1 - s)‖ ≤ 2 := by
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    have hpos : (0:ℝ) < (1 - s).re := by rw [hre]; linarith
    have h1 : ‖Complex.Gamma (1 - s)‖ ≤ Real.Gamma (1 - s).re :=
      OnlineZetaGammaBound.cGammaLeRealGammaRe hpos
    have h2 : Real.Gamma (1 - s).re ≤ 2 := by
      rw [hre]
      apply realGamma_le_two_of_one_le <;> linarith
    linarith
  have hb4 : ‖Complex.cos (π * (1 - s) / 2)‖ ≤ (2.7182818286:ℝ)^22 * (867/500) :=
    norm_cos_pi_one_sub_div_two_le (by
      have hpos' : (0:ℝ) ≤ s.im := by linarith
      rw [abs_of_nonneg hpos']; linarith)
  have hb5 : ‖riemannZeta (1 - s)‖ ≤ (7/2) * (709/50) := by
    have hlg := Ap3.RvM.riemannZeta_linear_growth (by norm_num : (0:ℝ) < 1)
      (show (1:ℝ) ≤ (1 - s).re by
        have hre : (1 - s : ℂ).re = 1 - s.re := by simp
        rw [hre]; linarith)
      (show (1:ℝ) ≤ |(1 - s).im| by
        have him : (1 - s : ℂ).im = -s.im := by simp
        rw [him, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ s.im)]
        linarith)
    have hre_im : |(1 - s).im| = s.im := by
      have him : (1 - s : ℂ).im = -s.im := by simp
      rw [him, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ s.im)]
    have hcoef : (5/2 : ℝ) + (1:ℝ)⁻¹ = 7/2 := by norm_num
    calc ‖riemannZeta (1 - s)‖ ≤ (5/2 + (1:ℝ)⁻¹) * |(1 - s).im| := hlg
      _ = (7/2) * |(1 - s).im| := by rw [hcoef]
      _ = (7/2) * s.im := by rw [hre_im]
      _ ≤ (7/2) * (709/50) := by gcongr
  calc ‖riemannZeta s‖
      = ‖(2:ℂ) * (2 * (π:ℂ))^(-(1 - s))
          * Complex.Gamma (1 - s) * Complex.cos (π*(1-s)/2)
          * riemannZeta (1-s)‖ := by rw [hFE]
    _ = ‖(2:ℂ)‖ * ‖(2 * (π:ℂ))^(-(1 - s))‖ * ‖Complex.Gamma (1 - s)‖
          * ‖Complex.cos (π*(1-s)/2)‖ * ‖riemannZeta (1-s)‖ := by
        simp
    _ ≤ 2 * 1 * 2 * ((2.7182818286:ℝ)^22 * (867/500)) * ((7/2) * (709/50)) := by
        gcongr
    _ = 2 * 1 * 2 * ((2.7182818286:ℝ)^22 * (867/500)) * ((7/2) * (709/50)) := by ring

/-- Region 4 high-band right gap `1 ≤ Re s`, `1 ≤ Im s ≤ 709/50` (0568). Direct
specialization of `riemannZeta_linear_growth` (δ = 1); covers the `Re s ∈ (1, 107/100)` edge
the J1-out bound (`Re s ≤ 1`) and region 1 (`Re s ≥ 107/100`) leave open. -/
lemma norm_zeta_le_high_band_right {s : ℂ} (hσ : (1 : ℝ) ≤ s.re)
    (hIM : (1 : ℝ) ≤ s.im) (hIM' : s.im ≤ (709 : ℝ) / 50) :
    ‖riemannZeta s‖ ≤ (7/2) * (709/50) := by
  have hlg := Ap3.RvM.riemannZeta_linear_growth (by norm_num : (0:ℝ) < 1) hσ
    (show (1:ℝ) ≤ |s.im| by rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s.im)]; linarith)
  have hcoef : (5/2:ℝ) + (1:ℝ)⁻¹ = 7/2 := by norm_num
  have him : |s.im| = s.im := abs_of_nonneg (by linarith : (0:ℝ) ≤ s.im)
  calc ‖riemannZeta s‖ ≤ (5/2 + (1:ℝ)⁻¹) * |s.im| := hlg
    _ = (7/2) * |s.im| := by rw [hcoef]
    _ = (7/2) * s.im := by rw [him]
    _ ≤ (7/2) * (709/50) := by gcongr

/-- Thin-band right edge `1 ≤ Re s ≤ 107/100`, `|Im s| ≤ 6/100`, `s ≠ 1` (0569).
Closes the last `‖ffun‖` upper-bound gap before the whole-annulus assembly: the
D(1,1/10) ffun disk bounds (0558/0559) require `Re s ≤ 1`, leaving this `Re s > 1`
edge near `s = 1`. Route: the Laurent-type half-plane bound
`Ap3.RvM.norm_riemannZeta_le_of_re_pos` gives
`‖ζ s‖ ≤ 1/2 + 1/‖1-s‖ + ‖s‖/Re s`;
multiplying by `‖s-1‖` cancels the pole term `‖s-1‖/‖1-s‖ = 1` exactly, and
`‖s-1‖ ≤ 93/1000`, `‖s‖/Re s ≤ ‖s‖ ≤ ‖s-1‖+1` bound the rest, giving
`‖ffun s‖ ≤ 2`.
An ABSOLUTE bound (not `‖s-1‖·M`), as befits the pole-removed `ffun` near `s = 1`. -/
lemma norm_ffun_le_thin_band_right_edge {s : ℂ} (hs1 : s ≠ 1)
    (hσ : (1 : ℝ) ≤ s.re) (hσ' : s.re ≤ (107 : ℝ) / 100)
    (ht : |s.im| ≤ (6 : ℝ) / 100) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ 2 := by
  have hb1 : ‖s - 1‖ ≤ (93 : ℝ) / 1000 := by
    have h1 : ‖(s - 1 : ℂ)‖ = Real.sqrt ((s.re - 1) ^ 2 + s.im ^ 2) := by
      rw [Complex.norm_def]
      congr 1
      rw [Complex.normSq_apply]
      have hr : (s - 1 : ℂ).re = s.re - 1 := by simp
      have hi : (s - 1 : ℂ).im = s.im := by simp
      rw [hr, hi]
      ring
    have ha : (s.re - 1) ^ 2 ≤ ((7 : ℝ) / 100) ^ 2 := by
      have hlo : (0 : ℝ) ≤ s.re - 1 := by linarith
      have hhi : s.re - 1 ≤ (7 : ℝ) / 100 := by linarith
      nlinarith
    have hb : s.im ^ 2 ≤ ((6 : ℝ) / 100) ^ 2 := by
      have := abs_le.mp ht
      nlinarith
    have hsum : (s.re - 1) ^ 2 + s.im ^ 2 ≤ ((7 : ℝ) / 100) ^ 2 + ((6 : ℝ) / 100) ^ 2 :=
      add_le_add ha hb
    have hnum : ((7 : ℝ) / 100) ^ 2 + ((6 : ℝ) / 100) ^ 2 ≤ ((93 : ℝ) / 1000) ^ 2 := by
      norm_num
    have h2 : (s.re - 1) ^ 2 + s.im ^ 2 ≤ ((93 : ℝ) / 1000) ^ 2 := le_trans hsum hnum
    calc ‖(s - 1 : ℂ)‖ = Real.sqrt ((s.re - 1) ^ 2 + s.im ^ 2) := h1
      _ ≤ Real.sqrt (((93 : ℝ) / 1000) ^ 2) := Real.sqrt_le_sqrt h2
      _ = (93 : ℝ) / 1000 := Real.sqrt_sq (by norm_num)
  have hratio : ‖s‖ / s.re ≤ (93 : ℝ) / 1000 + 1 := by
    have h1 : ‖s‖ / s.re ≤ ‖s‖ := div_le_self (norm_nonneg _) hσ
    have h2 : ‖s‖ ≤ ‖s - 1‖ + 1 := by
      have hadd := norm_add_le (s - 1 : ℂ) (1 : ℂ)
      have hsum : (s - 1 : ℂ) + 1 = s := by ring
      have hone : ‖(1 : ℂ)‖ = 1 := by norm_num
      rw [hsum, hone] at hadd
      exact hadd
    linarith [h1, h2, hb1]
  have hprod : ‖s - 1‖ * (‖s‖ / s.re) ≤ (93 / 1000) * ((93 : ℝ) / 1000 + 1) :=
    mul_le_mul hb1 hratio (by positivity) (by norm_num)
  have hx : ‖s - 1‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact sub_ne_zero.mpr hs1
  have h1s : ‖(1 : ℂ) - s‖ = ‖s - 1‖ := norm_sub_rev _ _
  have hz := Ap3.RvM.norm_riemannZeta_le_of_re_pos (by linarith) hs1
  rw [h1s] at hz
  calc ‖OnlineZetaPoleRemoved.ffun s‖
      = ‖s - 1‖ * ‖riemannZeta s‖ := by
        rw [OnlineZetaPoleRemoved.ffun_eq_off_one hs1, norm_mul]
    _ ≤ ‖s - 1‖ * (1 / 2 + 1 / ‖s - 1‖ + ‖s‖ / s.re) :=
        mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = ‖s - 1‖ / 2 + 1 + ‖s - 1‖ * (‖s‖ / s.re) := by
        field_simp [hx]
    _ ≤ (93 / 1000) / 2 + 1 + (93 / 1000) * ((93 : ℝ) / 1000 + 1) := by
        have t1 : ‖s - 1‖ / 2 ≤ (93 / 1000) / 2 := by linarith [hb1]
        linarith [t1, hprod]
    _ ≤ 2 := by norm_num

/-! ## D13 whole-annulus assembly prerequisites

The region `‖ffun‖` bounds above cover every annulus point individually.  The
remaining assembly step bounds `‖s - 1‖` on the annulus, splits the
`Re s ∈ (0, 1]` slice by the imaginary-part GAP forced by the inner circle
(`Rin ≤ ‖s - C‖`), and handles the special points `s = 0` (`ffun 0 = 1/2`,
see `OnlineZetaPoleRemoved.ffun_zero`) and `s = 1` (`ffun 1 = 1`).  These
lemmas are those ingredients; the numeric max `M` and the full region
case-split are the final assembly.  NO RH CLAIM: pure annulus geometry and
norm estimates. -/

/-- On the outer disk `‖s - C‖ ≤ R` (in particular on the η-annulus), the
distance to the pole is bounded: `‖s - 1‖ ≤ R + Real.sqrt (1/4 + T02^2)`,
numerically ≈ 14.185.  Triangle inequality plus `cornerDist_one`. -/
theorem norm_sub_one_le_of_norm_sub_C_le {s : ℂ} (h : ‖s - C‖ ≤ R) :
    ‖s - 1‖ ≤ R + Real.sqrt (1 / 4 + T02 ^ 2) := by
  have hadd : s - 1 = (s - C) + (C - 1) := by ring
  calc ‖s - 1‖ = ‖(s - C) + (C - 1)‖ := by rw [hadd]
    _ ≤ ‖s - C‖ + ‖C - 1‖ := norm_add_le _ _
    _ ≤ R + ‖C - 1‖ := by linarith
    _ = R + ‖(1 : ℂ) - C‖ := by rw [norm_sub_rev]
    _ = R + Real.sqrt (1 / 4 + T02 ^ 2) := by rw [cornerDist_one]

/-- Gap lemma: an annulus point with `0 < Re s ≤ 1` lies at distance at least
`Real.sqrt (Rin^2 - 1/4)` ≈ 7.04995 from the critical height `T02 = 7.07`.
The inner circle `‖s - C‖ ≥ Rin` excludes the middle heights of the strip. -/
lemma abs_im_sub_T02_ge_low {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hlo : R - 6 / 100 ≤ ‖s - C‖) :
    Real.sqrt ((R - 6 / 100 : ℝ) ^ 2 - 1 / 4) ≤ |s.im - T02| := by
  have hCre : C.re = 1 / 2 := by simp [C]
  have hCit : C.im = T02 := by simp [C]
  have hnn : ‖s - C‖ ^ 2 = (s.re - 1 / 2) ^ 2 + (s.im - T02) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hr : (s - C).re = s.re - 1 / 2 := by simp [hCre]
    have hi : (s - C).im = s.im - T02 := by simp [hCit]
    rw [hr, hi]; ring
  have h1 : (R - 6 / 100 : ℝ) ^ 2 ≤ ‖s - C‖ ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self (by linarith [R_gt_7] : (0:ℝ) ≤ R - 6 / 100) hlo
  have h2 : (s.re - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have habs : |s.re - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith
  have h3 : (R - 6 / 100 : ℝ) ^ 2 - 1 / 4 ≤ (s.im - T02) ^ 2 := by
    rw [hnn] at h1; linarith
  have h4 : (0 : ℝ) ≤ (R - 6 / 100 : ℝ) ^ 2 - 1 / 4 := by
    have hRin : (6 : ℝ) ≤ (R - 6 / 100 : ℝ) := by
      have hR : (7 : ℝ) < R := R_gt_7
      linarith
    nlinarith
  calc Real.sqrt ((R - 6 / 100 : ℝ) ^ 2 - 1 / 4)
      ≤ Real.sqrt ((s.im - T02) ^ 2) := Real.sqrt_le_sqrt h3
    _ = |s.im - T02| := Real.sqrt_sq_eq_abs _

/-- The gap floor clears the J1-out low edge: `Real.sqrt ((R - 6 / 100 : ℝ)^2 - 1/4) ≥
t_lo - T02`.  The margin is ≈ 8.9e-11; it is resolved exactly by clearing the
nested radical, the inequality being equivalent to `1/4 + T02^2 ≤ (25 K)^2`
for `K = T02^2 + 1/2500 - (t_lo - T02)^2`, a `norm_num` check (margin 4.5e-7). -/
lemma abs_im_sub_T02_ge {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hlo : Rin ≤ ‖s - C‖) :
    Real.sqrt (Rin ^ 2 - 1 / 4) ≤ |s.im - T02| := by
  have hCre : C.re = 1 / 2 := by simp [C]
  have hCit : C.im = T02 := by simp [C]
  have hnn : ‖s - C‖ ^ 2 = (s.re - 1 / 2) ^ 2 + (s.im - T02) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hr : (s - C).re = s.re - 1 / 2 := by simp [hCre]
    have hi : (s - C).im = s.im - T02 := by simp [hCit]
    rw [hr, hi]; ring
  have h1 : Rin ^ 2 ≤ ‖s - C‖ ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (le_of_lt Rin_pos) hlo
  have h2 : (s.re - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have habs : |s.re - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith
  have h3 : Rin ^ 2 - 1 / 4 ≤ (s.im - T02) ^ 2 := by
    rw [hnn] at h1; linarith
  have h4 : (0 : ℝ) ≤ Rin ^ 2 - 1 / 4 := by
    have hRin : (1 / 2 : ℝ) ≤ Rin := by dsimp [Rin, etaBand]; linarith [R_gt_7]
    nlinarith
  calc Real.sqrt (Rin ^ 2 - 1 / 4)
      ≤ Real.sqrt ((s.im - T02) ^ 2) := Real.sqrt_le_sqrt h3
    _ = |s.im - T02| := Real.sqrt_sq_eq_abs _

/-- The gap floor at the widened inner radius `R - 6/100` still clears the
assembly threshold: `693/100 ≤ Real.sqrt ((R - 6/100)^2 - 1/4)`, i.e. the GAP
top edge `T02 + sqrt(...) ≥ 14`.  A crude rational bound (margin ≈ 0.09), used
in place of the `Rin`-tuned `sqrt_gap_ge_tlo_sub_T02` whose floor exactly meets
`t_lo - T02`. -/
lemma sqrt_gap_ge_693_sub_T02_low :
    (693 : ℝ) / 100 ≤ Real.sqrt ((R - 6 / 100 : ℝ) ^ 2 - 1 / 4) := by
  have hb : (0 : ℝ) ≤ (R - 6 / 100 : ℝ) ^ 2 - 1 / 4 := by
    have hRin : (6 : ℝ) ≤ (R - 6 / 100 : ℝ) := by
      have hR : (7 : ℝ) < R := R_gt_7
      linarith
    nlinarith
  refine (Real.le_sqrt (by norm_num) hb).mpr ?_
  have hR709 : (709 : ℝ) / 100 ≤ R := by
    dsimp [R, Δ]
    have h2 : (708 : ℝ) / 100 ≤ Real.sqrt (1 / 4 + T02 ^ 2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num [T02, T0])
    linarith
  have h1 : (703 : ℝ) / 100 ≤ R - 6 / 100 := by linarith
  have h2 : ((703 : ℝ) / 100) ^ 2 ≤ (R - 6 / 100) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (by norm_num) h1
  have hnum : ((693 : ℝ) / 100) ^ 2 + 1 / 4 ≤ ((703 : ℝ) / 100) ^ 2 := by norm_num
  linarith

/-- The gap floor also sits below the thin band: `T02 - Real.sqrt ((R - 6 / 100 : ℝ)^2 - 1/4)
≤ 6/100`, so the bottom band of the GAP lies in `|Im s| ≤ 6/100`. -/
lemma sqrt_gap_ge_tlo_sub_T02 :
    OnlineZetaJ1Engine.t_lo - T02 ≤ Real.sqrt (Rin ^ 2 - 1 / 4) := by
  have hnonneg : (0 : ℝ) ≤ OnlineZetaJ1Engine.t_lo - T02 := by
    have hv : OnlineZetaJ1Engine.t_lo = (141199499053 : ℝ) / 10000000000 := rfl
    rw [hv]; norm_num [T02, T0]
  have hkey : (OnlineZetaJ1Engine.t_lo - T02) ^ 2 ≤ Rin ^ 2 - 1 / 4 := by
    have hRin : Rin = Real.sqrt (1 / 4 + T02 ^ 2) - 1 / 50 := by
      dsimp [Rin, etaBand, R, Δ]; ring
    have hRin2 : Rin ^ 2 = (1 / 4 + T02 ^ 2) - (1 / 25) * Real.sqrt (1 / 4 + T02 ^ 2)
        + 1 / 2500 := by
      rw [hRin]
      have hs : Real.sqrt (1 / 4 + T02 ^ 2) ^ 2 = 1 / 4 + T02 ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith [hs]
    have hsqrt : Real.sqrt (1 / 4 + T02 ^ 2)
        ≤ 25 * (T02 ^ 2 + 1 / 2500 - (OnlineZetaJ1Engine.t_lo - T02) ^ 2) := by
      calc Real.sqrt (1 / 4 + T02 ^ 2)
          ≤ Real.sqrt ((25 * (T02 ^ 2 + 1 / 2500
              - (OnlineZetaJ1Engine.t_lo - T02) ^ 2)) ^ 2) := by
            apply Real.sqrt_le_sqrt
            have hv : OnlineZetaJ1Engine.t_lo = (141199499053 : ℝ) / 10000000000 := rfl
            rw [hv]; norm_num [T02, T0]
        _ = 25 * (T02 ^ 2 + 1 / 2500
            - (OnlineZetaJ1Engine.t_lo - T02) ^ 2) := Real.sqrt_sq (by
              have hv : OnlineZetaJ1Engine.t_lo = (141199499053 : ℝ) / 10000000000 := rfl
              rw [hv]; norm_num [T02, T0])
    nlinarith [hRin2, hsqrt]
  have hnonneg2 : (0 : ℝ) ≤ Rin ^ 2 - 1 / 4 := by
    have hRin : (1 / 2 : ℝ) ≤ Rin := by dsimp [Rin, etaBand]; linarith [R_gt_7]
    nlinarith
  exact (Real.le_sqrt hnonneg hnonneg2).mpr hkey

/-- The gap floor also sits below the thin band: `T02 - Real.sqrt (Rin^2 - 1/4)
≤ 6/100`, so the bottom band of the GAP lies in `|Im s| ≤ 6/100`. -/
lemma T02_sub_sqrt_gap_le_low :
    T02 - Real.sqrt ((R - 6 / 100 : ℝ) ^ 2 - 1 / 4) ≤ (6 : ℝ) / 100 := by
  have hb : (0 : ℝ) ≤ (R - 6 / 100 : ℝ) ^ 2 - 1 / 4 := by
    have hRin : (6 : ℝ) ≤ (R - 6 / 100 : ℝ) := by
      have hR : (7 : ℝ) < R := R_gt_7
      linarith
    nlinarith
  have hRin703 : (703 : ℝ) / 100 ≤ (R - 6 / 100 : ℝ) := by
    dsimp [R, Δ]
    have h2 : (708 : ℝ) / 100 ≤ Real.sqrt (1 / 4 + T02 ^ 2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num [T02, T0])
    linarith
  have hsq703 : ((703 : ℝ) / 100) ^ 2 ≤ (R - 6 / 100 : ℝ) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (by norm_num) hRin703
  have hnum : ((701 : ℝ) / 100) ^ 2 + 1 / 4 ≤ ((703 : ℝ) / 100) ^ 2 := by norm_num
  have hsqrt : (701 : ℝ) / 100 ≤ Real.sqrt ((R - 6 / 100 : ℝ) ^ 2 - 1 / 4) :=
    (Real.le_sqrt (by norm_num) hb).mpr (by linarith)
  have hT2 : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  linarith

/-- The case-split engine: an annulus point with `0 < Re s ≤ 1` lies either in
the thin band (`Im s ≤ 6/100`) or above the J1-out low edge (`t_lo ≤ Im s`).
The middle heights are excluded by the GAP, so an assembly threshold (e.g.
`1411/100`) splits the annulus cleanly. -/
lemma T02_sub_sqrt_gap_le : T02 - Real.sqrt (Rin ^ 2 - 1 / 4) ≤ (6 : ℝ) / 100 := by
  have hb : (0 : ℝ) ≤ Rin ^ 2 - 1 / 4 := by
    have hRin : (1 / 2 : ℝ) ≤ Rin := by dsimp [Rin, etaBand]; linarith [R_gt_7]
    nlinarith
  have hRin703 : (703 : ℝ) / 100 ≤ Rin := by
    dsimp [Rin, etaBand, R, Δ]
    have h2 : (705 : ℝ) / 100 ≤ Real.sqrt (1 / 4 + T02 ^ 2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num [T02, T0])
    linarith
  have hsq703 : ((703 : ℝ) / 100) ^ 2 ≤ Rin ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (by norm_num) hRin703
  have hnum : ((701 : ℝ) / 100) ^ 2 + 1 / 4 ≤ ((703 : ℝ) / 100) ^ 2 := by norm_num
  have hsqrt : (701 : ℝ) / 100 ≤ Real.sqrt (Rin ^ 2 - 1 / 4) :=
    (Real.le_sqrt (by norm_num) hb).mpr (by linarith)
  have hT2 : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  linarith

/-- The case-split engine: an annulus point with `0 < Re s ≤ 1` lies either in
the thin band (`Im s ≤ 6/100`) or above the J1-out low edge (`t_lo ≤ Im s`).
The middle heights are excluded by the GAP, so an assembly threshold (e.g.
`1411/100`) splits the annulus cleanly. -/
lemma abs_im_sub_T02_ge_wide_low {s : ℂ} (hwide : (s.re - 1 / 2) ^ 2 ≤ ((57 : ℝ) / 100) ^ 2)
    (hlo : R - 6 / 100 ≤ ‖s - C‖) :
    Real.sqrt ((R - 6 / 100) ^ 2 - ((57 : ℝ) / 100) ^ 2) ≤ |s.im - T02| := by
  have h1 : (R - 6 / 100 : ℝ) ^ 2 ≤ ‖s - C‖ ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self (by linarith [R_gt_7] : (0:ℝ) ≤ R - 6 / 100) hlo
  have h3 : (R - 6 / 100 : ℝ) ^ 2 - ((57 : ℝ) / 100) ^ 2 ≤ (s.im - T02) ^ 2 := by
    rw [norm_sub_C_sq] at h1; linarith
  calc Real.sqrt ((R - 6 / 100) ^ 2 - ((57 : ℝ) / 100) ^ 2)
      ≤ Real.sqrt ((s.im - T02) ^ 2) := Real.sqrt_le_sqrt h3
    _ = |s.im - T02| := Real.sqrt_sq_eq_abs _

/-- Wide-gap bottom floor: `T02 - Real.sqrt (Rin^2 - (57/100)^2) ≤ 6/100`.  The exact
reduction is `502349 * 16 ≤ 7703^2`. -/
lemma T02_sub_wide_gap_le_low :
    T02 - Real.sqrt ((R - 6 / 100 : ℝ) ^ 2 - ((57 : ℝ) / 100) ^ 2) ≤ (6 : ℝ) / 100 := by
  have hb : (0 : ℝ) ≤ (R - 6 / 100 : ℝ) ^ 2 - ((57 : ℝ) / 100) ^ 2 := by
    have h1 : (57 : ℝ) / 100 ≤ R - 6 / 100 := by linarith [R_gt_7]
    nlinarith [h1, sq_nonneg ((R - 6 / 100 : ℝ) - 57 / 100)]
  have hs : Real.sqrt ((R - 6 / 100 : ℝ) ^ 2 - ((57 : ℝ) / 100) ^ 2)
      ≥ (707 : ℝ) / 100 - (6 : ℝ) / 100 := by
    apply Real.le_sqrt_of_sq_le
    have hR : (7.097 : ℝ) ≤ R := by
      dsimp [R, Δ]
      have h1 : (7.087 : ℝ) ≤ Real.sqrt (1 / 4 + T02 ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        have hv : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
        rw [hv]; norm_num
      linarith
    have h1 : ((707 : ℝ) / 100 - (6 : ℝ) / 100) ^ 2
        ≤ (R - 6 / 100 : ℝ) ^ 2 - (57 / 100 : ℝ) ^ 2 := by
      nlinarith [hR]
    exact h1
  have hv : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  rw [hv]
  have h1 : (707 : ℝ) / 100 - (6 : ℝ) / 100
      ≤ Real.sqrt ((R - 6 / 100 : ℝ) ^ 2 - ((57 : ℝ) / 100) ^ 2) := hs
  linarith [h1]

lemma im_le_or_one_le_low {s : ℂ} (hwide : (s.re - 1 / 2) ^ 2 ≤ ((57 : ℝ) / 100) ^ 2)
    (hlo : R - 6 / 100 ≤ ‖s - C‖) :
    s.im ≤ (6 : ℝ) / 100 ∨ (1 : ℝ) ≤ s.im := by
  by_cases hT : s.im ≤ T02
  · left
    have hgap := abs_im_sub_T02_ge_wide_low hwide hlo
    have habs : |s.im - T02| = T02 - s.im := by
      rw [abs_of_nonpos (show s.im - T02 ≤ 0 by linarith)]; ring
    rw [habs] at hgap
    linarith [T02_sub_wide_gap_le_low]
  · right
    have hgap := abs_im_sub_T02_ge_wide_low hwide hlo
    have habs : |s.im - T02| = s.im - T02 := by
      rw [abs_of_nonneg (show (0 : ℝ) ≤ s.im - T02 by linarith)]
    rw [habs] at hgap
    have hg : (0 : ℝ)
        ≤ Real.sqrt ((R - 6 / 100 : ℝ) ^ 2 - ((57 : ℝ) / 100) ^ 2) := Real.sqrt_nonneg _
    have hT2 : (1 : ℝ) ≤ T02 := by norm_num [T02, T0]
    linarith

lemma im_le_or_t_lo_le {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hlo : Rin ≤ ‖s - C‖) :
    s.im ≤ (6 : ℝ) / 100 ∨ OnlineZetaJ1Engine.t_lo ≤ s.im := by
  by_cases hT : s.im ≤ T02
  · left
    have hgap := abs_im_sub_T02_ge hσ0 hσ1 hlo
    have habs : |s.im - T02| = T02 - s.im := by
      rw [abs_of_nonpos (show s.im - T02 ≤ 0 by linarith)]; ring
    rw [habs] at hgap
    linarith [T02_sub_sqrt_gap_le]
  · right
    have hgap := abs_im_sub_T02_ge hσ0 hσ1 hlo
    have habs : |s.im - T02| = s.im - T02 := by
      rw [abs_of_nonneg (show (0 : ℝ) ≤ s.im - T02 by linarith)]
    rw [habs] at hgap
    linarith [sqrt_gap_ge_tlo_sub_T02]

/-! ## D13 whole-annulus assembly: annulus geometry, the wide GAP for the
sliver / right-edge slices, and ffun lifts of the high-band edge bounds.
These close the `Re s` cases the `0 < Re s ≤ 1` GAP engine (`im_le_or_t_lo_le`)
does not reach.  NO RH CLAIM: pure geometry and norm estimates. -/

/-! ## Shared geometry helpers -/

lemma norm_sub_C_sq (s : ℂ) :
    ‖s - C‖ ^ 2 = (s.re - 1 / 2) ^ 2 + (s.im - T02) ^ 2 := by
  have hCre : C.re = 1 / 2 := by simp [C]
  have hCit : C.im = T02 := by simp [C]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hr : (s - C).re = s.re - 1 / 2 := by simp [hCre]
  have hi : (s - C).im = s.im - T02 := by simp [hCit]
  rw [hr, hi]; ring

lemma sqrt_le {q : ℝ} (hq0 : 0 ≤ q) (hq : (1 / 4 + T02 ^ 2 : ℝ) ≤ q ^ 2) :
    Real.sqrt (1 / 4 + T02 ^ 2) ≤ q := (Real.sqrt_le_left hq0).mpr hq

lemma Rin_ge_57_100 : (57 : ℝ) / 100 ≤ Rin := by
  dsimp [Rin, etaBand, R, Δ]
  have h2 : (59 : ℝ) / 100 ≤ Real.sqrt (1 / 4 + T02 ^ 2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num [T02, T0])
  linarith

/-! ## Annulus outer-disk coordinate bounds (from `‖s - C‖ ≤ R`) -/

lemma im_le_T02_add_R {s : ℂ} (h : ‖s - C‖ ≤ R) : s.im ≤ T02 + R := by
  have h1 : ‖s - C‖ ^ 2 ≤ R ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (norm_nonneg _) h
  have h2 : (s.im - T02) ^ 2 ≤ R ^ 2 := by rw [norm_sub_C_sq s] at h1; nlinarith
  have hR0 : (0 : ℝ) ≤ R := by linarith [R_gt_7]
  have habs : |s.im - T02| ≤ R := abs_le_of_sq_le_sq h2 hR0
  linarith [(abs_le.mp habs).2]

lemma T02_sub_R_le_im {s : ℂ} (h : ‖s - C‖ ≤ R) : T02 - R ≤ s.im := by
  have h1 : ‖s - C‖ ^ 2 ≤ R ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (norm_nonneg _) h
  have h2 : (s.im - T02) ^ 2 ≤ R ^ 2 := by rw [norm_sub_C_sq s] at h1; nlinarith
  have hR0 : (0 : ℝ) ≤ R := by linarith [R_gt_7]
  have habs : |s.im - T02| ≤ R := abs_le_of_sq_le_sq h2 hR0
  linarith [(abs_le.mp habs).1]

lemma re_ge_half_sub_R {s : ℂ} (h : ‖s - C‖ ≤ R) : 1 / 2 - R ≤ s.re := by
  have h1 : ‖s - C‖ ^ 2 ≤ R ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (norm_nonneg _) h
  have h2 : (s.re - 1 / 2) ^ 2 ≤ R ^ 2 := by rw [norm_sub_C_sq s] at h1; nlinarith
  have hR0 : (0 : ℝ) ≤ R := by linarith [R_gt_7]
  have habs : |s.re - 1 / 2| ≤ R := abs_le_of_sq_le_sq h2 hR0
  linarith [(abs_le.mp habs).1]

/-! ## Region-2 and high-band side conditions on the annulus -/

lemma neg_67_10_le_half_sub_R : -(67 : ℝ) / 10 ≤ 1 / 2 - R := by
  have hs : Real.sqrt (1 / 4 + T02 ^ 2) ≤ (719 : ℝ) / 100 :=
    sqrt_le (by norm_num) (by norm_num [T02, T0])
  dsimp [R, Δ]; linarith

lemma T02_add_R_le_709_50 : T02 + R ≤ (709 : ℝ) / 50 := by
  have hv : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  have hs : Real.sqrt (1 / 4 + T02 ^ 2) ≤ (710 : ℝ) / 100 :=
    sqrt_le (by norm_num) (by norm_num [T02, T0])
  dsimp [R, Δ]; linarith

lemma T02_add_R_le_143_10 : T02 + R ≤ (143 : ℝ) / 10 := by
  have hv : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  have hs : Real.sqrt (1 / 4 + T02 ^ 2) ≤ (722 : ℝ) / 100 :=
    sqrt_le (by norm_num) (by norm_num [T02, T0])
  dsimp [R, Δ]; linarith

lemma neg_6_100_le_T02_sub_R : -(6 : ℝ) / 100 ≤ T02 - R := by
  have hv : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  have hs : Real.sqrt (1 / 4 + T02 ^ 2) ≤ (712 : ℝ) / 100 :=
    sqrt_le (by norm_num) (by norm_num [T02, T0])
  dsimp [R, Δ]; linarith

/-! ## Wide GAP: `(Re s - 1/2)^2 ≤ (57/100)^2` covers the sliver and right-edge slices -/

lemma abs_im_sub_T02_ge_wide {s : ℂ} (hwide : (s.re - 1 / 2) ^ 2 ≤ ((57 : ℝ) / 100) ^ 2)
    (hlo : Rin ≤ ‖s - C‖) :
    Real.sqrt (Rin ^ 2 - ((57 : ℝ) / 100) ^ 2) ≤ |s.im - T02| := by
  have h1 : Rin ^ 2 ≤ ‖s - C‖ ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (le_of_lt Rin_pos) hlo
  have h3 : Rin ^ 2 - ((57 : ℝ) / 100) ^ 2 ≤ (s.im - T02) ^ 2 := by
    rw [norm_sub_C_sq] at h1; linarith
  have h4 : (0 : ℝ) ≤ Rin ^ 2 - ((57 : ℝ) / 100) ^ 2 := by
    have := Rin_ge_57_100
    nlinarith
  calc Real.sqrt (Rin ^ 2 - ((57 : ℝ) / 100) ^ 2)
      ≤ Real.sqrt ((s.im - T02) ^ 2) := Real.sqrt_le_sqrt h3
    _ = |s.im - T02| := Real.sqrt_sq_eq_abs _

/-- Wide-gap bottom floor: `T02 - Real.sqrt (Rin^2 - (57/100)^2) ≤ 6/100`.  The exact
reduction is `502349 * 16 ≤ 7703^2`. -/
lemma T02_sub_wide_gap_le : T02 - Real.sqrt (Rin ^ 2 - ((57 : ℝ) / 100) ^ 2) ≤ (6 : ℝ) / 100 := by
  have hb : (0 : ℝ) ≤ Rin ^ 2 - ((57 : ℝ) / 100) ^ 2 := by
    have := Rin_ge_57_100; nlinarith
  have hkey : ((701 : ℝ) / 100) ^ 2 ≤ Rin ^ 2 - ((57 : ℝ) / 100) ^ 2 := by
    have hRin : Rin = Real.sqrt (1 / 4 + T02 ^ 2) - 1 / 50 := by
      dsimp [Rin, etaBand, R, Δ]; ring
    have hRin2 : Rin ^ 2 = (1 / 4 + T02 ^ 2) - (1 / 25) * Real.sqrt (1 / 4 + T02 ^ 2)
        + 1 / 2500 := by
      rw [hRin]
      have hs : Real.sqrt (1 / 4 + T02 ^ 2) ^ 2 = 1 / 4 + T02 ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith [hs]
    have hsqrt : Real.sqrt (1 / 4 + T02 ^ 2) ≤ (7703 : ℝ) / 400 := by
      have h1 : (1 / 4 + T02 ^ 2 : ℝ) = (502349 : ℝ) / 10000 := by norm_num [T02, T0]
      rw [h1]
      calc Real.sqrt ((502349 : ℝ) / 10000)
          ≤ Real.sqrt (((7703 : ℝ) / 400) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = (7703 : ℝ) / 400 := Real.sqrt_sq (by norm_num)
    have hR : (1 / 4 + T02 ^ 2 : ℝ) + 1 / 2500 - ((701 : ℝ) / 100) ^ 2
        - ((57 : ℝ) / 100) ^ 2 = (7703 : ℝ) / 10000 := by norm_num [T02, T0]
    have h3 : (1 / 25 : ℝ) * Real.sqrt (1 / 4 + T02 ^ 2) ≤ (7703 : ℝ) / 10000 := by
      have := mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0:ℝ) ≤ 1 / 25)
      linarith
    linarith
  have hgoal : Real.sqrt (Rin ^ 2 - ((57 : ℝ) / 100) ^ 2) ≥ (701 : ℝ) / 100 :=
    (Real.le_sqrt (by norm_num) hb).mpr hkey
  have hv : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  linarith

/-- Case-split for the sliver / right-edge slices: an annulus point with
`(Re s - 1/2)^2 ≤ (57/100)^2` lies either in the thin band (`Im s ≤ 6/100`) or
above height 1 (`1 ≤ Im s`), the latter feeding the high-band edge bounds. -/
lemma im_le_or_one_le {s : ℂ} (hwide : (s.re - 1 / 2) ^ 2 ≤ ((57 : ℝ) / 100) ^ 2)
    (hlo : Rin ≤ ‖s - C‖) :
    s.im ≤ (6 : ℝ) / 100 ∨ (1 : ℝ) ≤ s.im := by
  by_cases hT : s.im ≤ T02
  · left
    have hgap := abs_im_sub_T02_ge_wide hwide hlo
    have habs : |s.im - T02| = T02 - s.im := by
      rw [abs_of_nonpos (show s.im - T02 ≤ 0 by linarith)]; ring
    rw [habs] at hgap
    linarith [T02_sub_wide_gap_le]
  · right
    have hgap := abs_im_sub_T02_ge_wide hwide hlo
    have habs : |s.im - T02| = s.im - T02 := by
      rw [abs_of_nonneg (show (0 : ℝ) ≤ s.im - T02 by linarith)]
    rw [habs] at hgap
    have hg : (0 : ℝ) ≤ Real.sqrt (Rin ^ 2 - ((57 : ℝ) / 100) ^ 2) := Real.sqrt_nonneg _
    have hT2 : (1 : ℝ) ≤ T02 := by norm_num [T02, T0]
    linarith

/-! ## ffun-level lifts of the high-band edge `‖ζ‖` bounds (0568) -/
lemma norm_ffun_le_high_band_left {s : ℂ} (hσ : -(7 : ℝ) / 100 < s.re) (hσ' : s.re ≤ 0)
    (hIM : (1 : ℝ) ≤ s.im) (hIM' : s.im ≤ (709 : ℝ) / 50) :
    ‖OnlineZetaPoleRemoved.ffun s‖
      ≤ ‖s - 1‖ * (2 * 1 * 2 * ((2.7182818286:ℝ)^22 * (867/500)) * ((7/2) * (709/50))) := by
  apply norm_ffun_le_of_norm_zeta_le
  · intro h
    have hre : s.re = (1 : ℝ) := by rw [h]; simp
    linarith
  · exact norm_zeta_le_high_band_left hσ hσ' hIM hIM'

lemma norm_ffun_le_high_band_right {s : ℂ} (hs1 : s ≠ 1) (hσ : (1 : ℝ) ≤ s.re)
    (hIM : (1 : ℝ) ≤ s.im) (hIM' : s.im ≤ (709 : ℝ) / 50) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * ((7/2) * (709/50)) := by
  apply norm_ffun_le_of_norm_zeta_le hs1
  exact norm_zeta_le_high_band_right hσ hIM hIM'
lemma norm_zeta_le_high_band_left_142 {s : ℂ} (hσ : -(7 : ℝ) / 100 < s.re) (hσ' : s.re ≤ 0)
    (hIM : (1 : ℝ) ≤ s.im) (hIM' : s.im ≤ (22 : ℝ)) :
    ‖riemannZeta s‖
      ≤ 2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((7/2) * (22)) := by
  have hnn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n hn
    have hre := congr_arg (·.re) hn
    have h1 : (1 - s : ℂ).re = 1 - s.re := by simp
    have h2 : (-(n : ℂ)).re = -(n : ℝ) := by simp
    rw [h1, h2] at hre
    linarith
  have hsne1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    have him : (1 - s : ℂ).im = (1 : ℂ).im := congr_arg (·.im) h
    have h3 : (1 - s : ℂ).im = -s.im := by simp
    have h4 : (1 : ℂ).im = 0 := by simp
    rw [h3, h4] at him
    linarith
  have hFE := riemannZeta_one_sub hnn hsne1
  have hrw : (1 : ℂ) - (1 - s) = s := by ring
  rw [hrw] at hFE
  have hb1 : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  have hb2 : ‖(2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 1 := by
    have hbase : (2 * (π : ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have hre : (-(1 - s) : ℂ).re = s.re - 1 := by simp
    rw [hre]
    calc (2 * π) ^ (s.re - 1) ≤ (2 * π) ^ (0:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hb3 : ‖Complex.Gamma (1 - s)‖ ≤ 2 := by
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    have hpos : (0:ℝ) < (1 - s).re := by rw [hre]; linarith
    have h1 : ‖Complex.Gamma (1 - s)‖ ≤ Real.Gamma (1 - s).re :=
      OnlineZetaGammaBound.cGammaLeRealGammaRe hpos
    have h2 : Real.Gamma (1 - s).re ≤ 2 := by
      rw [hre]
      apply realGamma_le_two_of_one_le <;> linarith
    linarith
  have hb4 : ‖Complex.cos (π * (1 - s) / 2)‖ ≤ (2.7182818286:ℝ)^35 * (867/500) :=
    norm_cos_pi_one_sub_div_two_le_22 (by rw [abs_of_nonneg (by linarith)]; exact hIM')
  have hb5 : ‖riemannZeta (1 - s)‖ ≤ (7/2) * (22) := by
    have hlg := Ap3.RvM.riemannZeta_linear_growth (by norm_num : (0:ℝ) < 1)
      (show (1:ℝ) ≤ (1 - s).re by
        have hre : (1 - s : ℂ).re = 1 - s.re := by simp
        rw [hre]; linarith)
      (show (1:ℝ) ≤ |(1 - s).im| by
        have him : (1 - s : ℂ).im = -s.im := by simp
        rw [him, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ s.im)]
        linarith)
    have hre_im : |(1 - s).im| = s.im := by
      have him : (1 - s : ℂ).im = -s.im := by simp
      rw [him, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ s.im)]
    have hcoef : (5/2 : ℝ) + (1:ℝ)⁻¹ = 7/2 := by norm_num
    calc ‖riemannZeta (1 - s)‖ ≤ (5/2 + (1:ℝ)⁻¹) * |(1 - s).im| := hlg
      _ = (7/2) * |(1 - s).im| := by rw [hcoef]
      _ = (7/2) * s.im := by rw [hre_im]
      _ ≤ (7/2) * (22) := by gcongr
  calc ‖riemannZeta s‖
      = ‖(2:ℂ) * (2 * (π:ℂ))^(-(1 - s))
          * Complex.Gamma (1 - s) * Complex.cos (π*(1-s)/2)
          * riemannZeta (1-s)‖ := by rw [hFE]
    _ = ‖(2:ℂ)‖ * ‖(2 * (π:ℂ))^(-(1 - s))‖ * ‖Complex.Gamma (1 - s)‖
          * ‖Complex.cos (π*(1-s)/2)‖ * ‖riemannZeta (1-s)‖ := by
        simp
    _ ≤ 2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((7/2) * (22)) := by
        gcongr
    _ = 2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((7/2) * (22)) := by ring

/-- Region 4 high-band right gap `1 ≤ Re s`, `1 ≤ Im s ≤ 22` (0568). Direct
specialization of `riemannZeta_linear_growth` (δ = 1); covers the `Re s ∈ (1, 107/100)` edge
the J1-out bound (`Re s ≤ 1`) and region 1 (`Re s ≥ 107/100`) leave open. -/
lemma norm_zeta_le_high_band_right_142 {s : ℂ} (hσ : (1 : ℝ) ≤ s.re)
    (hIM : (1 : ℝ) ≤ s.im) (hIM' : s.im ≤ (22 : ℝ)) :
    ‖riemannZeta s‖ ≤ (7/2) * (22) := by
  have hlg := Ap3.RvM.riemannZeta_linear_growth (by norm_num : (0:ℝ) < 1) hσ
    (show (1:ℝ) ≤ |s.im| by rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s.im)]; linarith)
  have hcoef : (5/2:ℝ) + (1:ℝ)⁻¹ = 7/2 := by norm_num
  have him : |s.im| = s.im := abs_of_nonneg (by linarith : (0:ℝ) ≤ s.im)
  calc ‖riemannZeta s‖ ≤ (5/2 + (1:ℝ)⁻¹) * |s.im| := hlg
    _ = (7/2) * |s.im| := by rw [hcoef]
    _ = (7/2) * s.im := by rw [him]
    _ ≤ (7/2) * (22) := by gcongr

/-- Thin-band right edge `1 ≤ Re s ≤ 107/100`, `|Im s| ≤ 6/100`, `s ≠ 1` (0569).
Closes the last `‖ffun‖` upper-bound gap before the whole-annulus assembly: the
D(1,1/10) ffun disk bounds (0558/0559) require `Re s ≤ 1`, leaving this `Re s > 1`
edge near `s = 1`. Route: the Laurent-type half-plane bound
`Ap3.RvM.norm_riemannZeta_le_of_re_pos` gives
`‖ζ s‖ ≤ 1/2 + 1/‖1-s‖ + ‖s‖/Re s`;
multiplying by `‖s-1‖` cancels the pole term `‖s-1‖/‖1-s‖ = 1` exactly, and
`‖s-1‖ ≤ 93/1000`, `‖s‖/Re s ≤ ‖s‖ ≤ ‖s-1‖+1` bound the rest, giving
`‖ffun s‖ ≤ 2`.
An ABSOLUTE bound (not `‖s-1‖·M`), as befits the pole-removed `ffun` near `s = 1`. -/
lemma norm_ffun_le_high_band_left_142 {s : ℂ} (hσ : -(7 : ℝ) / 100 < s.re) (hσ' : s.re ≤ 0)
    (hIM : (1 : ℝ) ≤ s.im) (hIM' : s.im ≤ (22 : ℝ)) :
    ‖OnlineZetaPoleRemoved.ffun s‖
      ≤ ‖s - 1‖ * (2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((7/2) * (22))) := by
  apply norm_ffun_le_of_norm_zeta_le
  · intro h
    have hre : s.re = (1 : ℝ) := by rw [h]; simp
    linarith
  · exact norm_zeta_le_high_band_left_142 hσ hσ' hIM hIM'

lemma norm_ffun_le_high_band_right_142 {s : ℂ} (hs1 : s ≠ 1) (hσ : (1 : ℝ) ≤ s.re)
    (hIM : (1 : ℝ) ≤ s.im) (hIM' : s.im ≤ (22 : ℝ)) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * ((7/2) * (22)) := by
  apply norm_ffun_le_of_norm_zeta_le hs1
  exact norm_zeta_le_high_band_right_142 hσ hIM hIM'
lemma norm_zeta_le_sliver_wide {s : ℂ} (hσ : -(7 : ℝ) / 100 < s.re) (hσ' : s.re ≤ 0)
    (hIM : (6 : ℝ) / 100 ≤ |s.im|) (hIM' : |s.im| ≤ (22 : ℝ)) :
    ‖riemannZeta s‖
      ≤ 2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((5/2 + ((6:ℝ)/100)⁻¹) * 22) := by
  have hnn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n hn
    have hre := congr_arg (·.re) hn
    have h1 : (1 - s : ℂ).re = 1 - s.re := by simp
    have h2 : (-(n : ℂ)).re = -(n : ℝ) := by simp
    rw [h1, h2] at hre
    linarith
  have hsne1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    have him : (1 - s : ℂ).im = (1 : ℂ).im := congr_arg (·.im) h
    have h3 : (1 - s : ℂ).im = -s.im := by simp
    have h4 : (1 : ℂ).im = 0 := by simp
    rw [h3, h4] at him
    have h0 : s.im = 0 := by linarith
    rw [h0] at hIM
    norm_num at hIM
  have hFE := riemannZeta_one_sub hnn hsne1
  have hrw : (1 : ℂ) - (1 - s) = s := by ring
  rw [hrw] at hFE
  have hb1 : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  have hb2 : ‖(2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 1 := by
    have hbase : (2 * (π : ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have hre : (-(1 - s) : ℂ).re = s.re - 1 := by simp
    rw [hre]
    calc (2 * π) ^ (s.re - 1) ≤ (2 * π) ^ (0:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hb3 : ‖Complex.Gamma (1 - s)‖ ≤ 2 := by
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    have hpos : (0:ℝ) < (1 - s).re := by rw [hre]; linarith
    have h1 : ‖Complex.Gamma (1 - s)‖ ≤ Real.Gamma (1 - s).re :=
      OnlineZetaGammaBound.cGammaLeRealGammaRe hpos
    have h2 : Real.Gamma (1 - s).re ≤ 2 := by
      rw [hre]
      apply realGamma_le_two_of_one_le <;> linarith
    linarith
  have hb4 : ‖Complex.cos (π * (1 - s) / 2)‖ ≤ (2.7182818286:ℝ)^35 * (867/500) :=
    norm_cos_pi_one_sub_div_two_le_22 hIM'
  have hb5 : ‖riemannZeta (1 - s)‖ ≤ (5/2 + ((6:ℝ)/100)⁻¹) * 22 := by
    have hpos : (0:ℝ) < (1 - s).re := by
      have hre : (1 - s : ℂ).re = 1 - s.re := by simp
      rw [hre]; linarith
    have hne : (1 - s) ≠ 1 := hsne1
    have hg := Ap3.RvM.norm_riemannZeta_le_of_re_pos hpos hne
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    have hnorm_s : (6:ℝ)/100 ≤ ‖s‖ := le_trans hIM (Complex.abs_im_le_norm s)
    have hnorm_1s : ‖1 - s‖ ≤ 24 := by
      have h1 : ‖(1:ℂ)‖ = 1 := by norm_num
      have h2 : ‖(-s : ℂ)‖ = ‖s‖ := norm_neg s
      have h3 : (1:ℂ) - s = (1:ℂ) + (-s) := by ring
      rw [h3]
      calc ‖(1:ℂ) + (-s)‖ ≤ ‖(1:ℂ)‖ + ‖-s‖ := norm_add_le _ _
        _ = 1 + ‖s‖ := by rw [h1, h2]
        _ ≤ 24 := by
            have h4 : ‖s‖ ≤ 23 := by
              have h5 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
              have h6 : |s.re| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [hσ, hσ']
              linarith [h5, h6, hIM']
            linarith
    have hdiv : 1 / ‖1 - (1 - s)‖ ≤ ((6:ℝ)/100)⁻¹ := by
      have h1 : (1:ℂ) - (1 - s) = s := by ring
      rw [h1]
      have hle := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (6:ℝ)/100) hnorm_s
      simpa using hle
    have hterm : ‖1 - s‖ / (1 - s).re ≤ 24 := by
      rw [hre, div_le_iff₀ (by linarith : (0:ℝ) < 1 - s.re)]
      linarith [hnorm_1s, hσ']
    calc ‖riemannZeta (1 - s)‖ ≤ 1 / 2 + 1 / ‖1 - (1 - s)‖ + ‖1 - s‖ / (1 - s).re := hg
      _ ≤ 1 / 2 + ((6:ℝ)/100)⁻¹ + 24 := by linarith [hdiv, hterm]
      _ ≤ (5/2 + ((6:ℝ)/100)⁻¹) * 22 := by norm_num
  calc ‖riemannZeta s‖
      = ‖(2:ℂ) * (2 * (π:ℂ))^(-(1 - s))
          * Complex.Gamma (1 - s) * Complex.cos (π*(1-s)/2)
          * riemannZeta (1-s)‖ := by rw [hFE]
    _ = ‖(2:ℂ)‖ * ‖(2 * (π:ℂ))^(-(1 - s))‖ * ‖Complex.Gamma (1 - s)‖
          * ‖Complex.cos (π*(1-s)/2)‖ * ‖riemannZeta (1-s)‖ := by
        simp
    _ ≤ 2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((5/2 + ((6:ℝ)/100)⁻¹) * 22) := by
        gcongr
    _ = 2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((5/2 + ((6:ℝ)/100)⁻¹) * 22) := by ring

/-- Region 4 high-band right gap `1 ≤ Re s`, `1 ≤ Im s ≤ 709/50` (0568). Direct
specialization of `riemannZeta_linear_growth` (δ = 1); covers the `Re s ∈ (1, 107/100)` edge
the J1-out bound (`Re s ≤ 1`) and region 1 (`Re s ≥ 107/100`) leave open. -/

lemma norm_ffun_le_sliver_wide {s : ℂ} (_hs0 : s ≠ 0) (hσ : -(7 : ℝ) / 100 < s.re)
    (hσ' : s.re ≤ 0) (hIM : (6 : ℝ) / 100 ≤ |s.im|) (hIM' : |s.im| ≤ (22 : ℝ)) :
    ‖OnlineZetaPoleRemoved.ffun s‖
      ≤ ‖s - 1‖ * (2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((5/2 + ((6:ℝ)/100)⁻¹) * 22)) := by
  apply norm_ffun_le_of_norm_zeta_le
  · intro h
    have hre : s.re = (1 : ℝ) := by rw [h]; simp
    linarith
  · exact norm_zeta_le_sliver_wide hσ hσ' hIM hIM'

lemma norm_ffun_le_high_band_J1out_142 {s : ℂ} (hσ0 : 0 < s.re) (hσ : s.re ≤ 1)
    (htlo : OnlineZetaJ1Engine.t_lo ≤ s.im) (hthi : s.im ≤ (71 : ℝ) / 5) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * 121 := by
  have hthi' : s.im ≤ OnlineZetaJ1Engine.t_hi2 := by
    have ht : OnlineZetaJ1Engine.t_hi2 = (71 : ℝ) / 5 := rfl
    rw [ht]; linarith
  exact norm_ffun_le_high_band_J1out hσ0 hσ htlo hthi'

/-! ## D13 whole-annulus `‖ffun‖` assembly (0572)

Every η-annulus point now has an individual slice bound; this assembles them into a
single uniform numeric bound `‖ffun s‖ ≤ ffunAnnulusM`.  Region 2's constant
`2*5040*16*(e^22 * 867/500) ≈ 1.0e15` dominates every other slice constant, and
`‖s - 1‖ ≤ R + √(1/4 + T02²) ≈ 14.185`, so the product `≈ 1.4e16` bounds every case.
The `Re s` case-split is region 1 / region 2 / sliver / thin / disk-edge / right edge /
high band, with the `Im` split supplied by the wide GAP (`im_le_or_one_le`) on the
sliver and right-edge slices and by `im_le_or_t_lo_le` on `0 < Re s ≤ 1`. -/

/-- The uniform `‖ffun‖` bound on the η-annulus (D13 upper). -/
noncomputable def ffunAnnulusM : ℝ :=
  (R + Real.sqrt (1 / 4 + T02 ^ 2)) * (2 * 5040 * 16 * ((2.7182818286:ℝ)^22 * (867/500)))

private lemma R_add_sqrt_nonneg : 0 ≤ R + Real.sqrt (1 / 4 + T02 ^ 2) := by
  have h1 : 0 ≤ Real.sqrt (1 / 4 + T02 ^ 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ R := by dsimp [R, Δ]; positivity
  linarith

lemma T02_add_R_le_t_hi2 : T02 + R ≤ OnlineZetaJ1Engine.t_hi2 := by
  have hv : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  have hs : Real.sqrt (1 / 4 + T02 ^ 2) ≤ (712 : ℝ) / 100 :=
    sqrt_le (by norm_num) (by norm_num [T02, T0])
  have ht : OnlineZetaJ1Engine.t_hi2 = (71 : ℝ) / 5 := rfl
  rw [ht]; dsimp [R, Δ]; linarith

lemma two_le_ffunAnnulusM : (2 : ℝ) ≤ ffunAnnulusM := by
  have hcorner : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 4 + T02 ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num [T02, T0])
  have hRC : (1 : ℝ) ≤ R + Real.sqrt (1 / 4 + T02 ^ 2) := by
    dsimp [R, Δ]; linarith
  have hC2 : (2 : ℝ) ≤ 2 * 5040 * 16 * ((2.7182818286:ℝ)^22 * (867/500)) := by norm_num
  calc (2 : ℝ) = 1 * 2 := by norm_num
    _ ≤ (R + Real.sqrt (1 / 4 + T02 ^ 2)) *
        (2 * 5040 * 16 * ((2.7182818286:ℝ)^22 * (867/500))) :=
        mul_le_mul hRC hC2 (by norm_num) R_add_sqrt_nonneg
    _ = ffunAnnulusM := rfl

lemma le_ffunAnnulusM_of_le {s : ℂ} (C : ℝ) (hC0 : 0 ≤ C)
    (hC : C ≤ 2 * 5040 * 16 * ((2.7182818286 : ℝ) ^ 22 * (867 / 500)))
    (h1 : ‖s - 1‖ ≤ R + Real.sqrt (1 / 4 + T02 ^ 2))
    (h2 : ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * C) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ffunAnnulusM := by
  calc ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * C := h2
    _ ≤ (R + Real.sqrt (1 / 4 + T02 ^ 2)) * C :=
        mul_le_mul_of_nonneg_right h1 hC0
    _ ≤ (R + Real.sqrt (1 / 4 + T02 ^ 2)) *
        (2 * 5040 * 16 * ((2.7182818286:ℝ)^22 * (867/500))) :=
        mul_le_mul_of_nonneg_left hC R_add_sqrt_nonneg
    _ = ffunAnnulusM := rfl

/-- Disk-edge `93/100 < Re s ≤ 1`, `|Im s| ≤ 6/100`, `s ≠ 1`: the pole-term
cancellation of 0569, adapted to the left-of-1 edge.  `‖s−1‖ ≤ 93/1000` and
`Re s ≥ 93/100` give `‖s‖/Re s ≤ 1093/930`; the pole term cancels to 1, so
`‖ffun s‖ ≤ (93/1000)/2 + 1 + (93/1000)(1093/930) ≤ 2`. -/
lemma norm_ffun_le_disk_edge {s : ℂ} (hs1 : s ≠ 1)
    (hσ : (93 : ℝ) / 100 < s.re) (hσ' : s.re ≤ (1 : ℝ))
    (ht : |s.im| ≤ (6 : ℝ) / 100) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ 2 := by
  have hb1 : ‖s - 1‖ ≤ (93 : ℝ) / 1000 := by
    have h1 : ‖(s - 1 : ℂ)‖ = Real.sqrt ((s.re - 1) ^ 2 + s.im ^ 2) := by
      rw [Complex.norm_def]
      congr 1
      rw [Complex.normSq_apply]
      have hr : (s - 1 : ℂ).re = s.re - 1 := by simp
      have hi : (s - 1 : ℂ).im = s.im := by simp
      rw [hr, hi]
      ring
    have ha : (s.re - 1) ^ 2 ≤ ((7 : ℝ) / 100) ^ 2 := by
      have hlo : -(7 : ℝ) / 100 ≤ s.re - 1 := by linarith
      have hhi : s.re - 1 ≤ 0 := by linarith
      nlinarith
    have hb : s.im ^ 2 ≤ ((6 : ℝ) / 100) ^ 2 := by
      have := abs_le.mp ht
      nlinarith
    have hsum : (s.re - 1) ^ 2 + s.im ^ 2 ≤
        ((7 : ℝ) / 100) ^ 2 + ((6 : ℝ) / 100) ^ 2 := add_le_add ha hb
    have hnum : ((7 : ℝ) / 100) ^ 2 + ((6 : ℝ) / 100) ^ 2 ≤ ((93 : ℝ) / 1000) ^ 2 := by
      norm_num
    have h2 : (s.re - 1) ^ 2 + s.im ^ 2 ≤ ((93 : ℝ) / 1000) ^ 2 := le_trans hsum hnum
    calc ‖(s - 1 : ℂ)‖ = Real.sqrt ((s.re - 1) ^ 2 + s.im ^ 2) := h1
      _ ≤ Real.sqrt (((93 : ℝ) / 1000) ^ 2) := Real.sqrt_le_sqrt h2
      _ = (93 : ℝ) / 1000 := Real.sqrt_sq (by norm_num)
  have hnorm : ‖s‖ ≤ (1093 : ℝ) / 1000 := by
    have hadd := norm_add_le (s - 1 : ℂ) (1 : ℂ)
    have hsum : (s - 1 : ℂ) + 1 = s := by ring
    have hone : ‖(1 : ℂ)‖ = 1 := by norm_num
    rw [hsum, hone] at hadd
    linarith [hb1]
  have hratio : ‖s‖ / s.re ≤ (1093 : ℝ) / 930 := by
    have hre : (0 : ℝ) < s.re := by linarith
    rw [div_le_iff₀ hre]
    have h2 : (1093 : ℝ) / 930 * ((93 : ℝ) / 100) = (1093 : ℝ) / 1000 := by norm_num
    have h1 : (1093 : ℝ) / 930 * ((93 : ℝ) / 100) ≤ (1093 : ℝ) / 930 * s.re :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hx : ‖s - 1‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact sub_ne_zero.mpr hs1
  have h1s : ‖(1 : ℂ) - s‖ = ‖s - 1‖ := norm_sub_rev _ _
  have hz := Ap3.RvM.norm_riemannZeta_le_of_re_pos (by linarith) hs1
  rw [h1s] at hz
  calc ‖OnlineZetaPoleRemoved.ffun s‖
      = ‖s - 1‖ * ‖riemannZeta s‖ := by
        rw [OnlineZetaPoleRemoved.ffun_eq_off_one hs1, norm_mul]
    _ ≤ ‖s - 1‖ * (1 / 2 + 1 / ‖s - 1‖ + ‖s‖ / s.re) :=
        mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = ‖s - 1‖ / 2 + 1 + ‖s - 1‖ * (‖s‖ / s.re) := by
        field_simp [hx]
    _ ≤ (93 / 1000) / 2 + 1 + (93 / 1000) * ((1093 : ℝ) / 930) := by
        have t1 : ‖s - 1‖ / 2 ≤ (93 / 1000) / 2 := by linarith [hb1]
        have t2 : ‖s - 1‖ * (‖s‖ / s.re) ≤ (93 / 1000) * ((1093 : ℝ) / 930) :=
          mul_le_mul hb1 hratio (by positivity) (by norm_num)
        linarith
    _ ≤ 2 := by norm_num

/-- **D13 upper bound, whole annulus.**  For every `s` on the η-annulus
(`Rin ≤ ‖s - C‖ ≤ R`), `‖ffun s‖ ≤ ffunAnnulusM ≈ 1.4e16`.  This is the uniform
numeric bound that feeds the D15 quadrature/aliasing instantiation. -/
theorem norm_zeta_le_of_re_le_142 {s : ℂ} (hσ : s.re ≤ -(7 : ℝ) / 100)
    (hσ' : -(14 : ℝ) ≤ s.re) (hIM : |s.im| ≤ (22 : ℝ)) :
    ‖riemannZeta s‖ ≤ 2 * 87178291200 * 16 * ((2.7182818286:ℝ)^35 * (867/500)) := by
  have hnn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n hn
    have hre := congr_arg (·.re) hn
    have h1 : (1 - s : ℂ).re = 1 - s.re := by simp
    have h2 : (-(n : ℂ)).re = -(n : ℝ) := by simp
    rw [h1, h2] at hre
    linarith
  have hsne1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    have hre : (1 - s : ℂ).re = (1 : ℂ).re := congr_arg (·.re) h
    have h1 : (1 - s : ℂ).re = 1 - s.re := by simp
    have h2 : (1 : ℂ).re = 1 := by simp
    rw [h1, h2] at hre
    linarith
  have hFE := riemannZeta_one_sub hnn hsne1
  have hrw : (1 : ℂ) - (1 - s) = s := by ring
  rw [hrw] at hFE
  have hb1 : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  have hb2 : ‖(2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 1 := by
    have hbase : (2 * (π : ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have hre : (-(1 - s) : ℂ).re = s.re - 1 := by simp
    rw [hre]
    calc (2 * π) ^ (s.re - 1) ≤ (2 * π) ^ (0:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hb3 : ‖Complex.Gamma (1 - s)‖ ≤ 87178291200 := by
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    have hpos : (0:ℝ) < (1 - s).re := by rw [hre]; linarith
    have h1 : ‖Complex.Gamma (1 - s)‖ ≤ Real.Gamma (1 - s).re :=
      OnlineZetaGammaBound.cGammaLeRealGammaRe hpos
    have h2 : Real.Gamma (1 - s).re ≤ 87178291200 := by
      rw [hre]
      apply realGamma_le_on_142
      · linarith
      · linarith
    linarith
  have hb4 : ‖Complex.cos (π * (1 - s) / 2)‖ ≤ (2.7182818286:ℝ)^35 * (867/500) :=
    norm_cos_pi_one_sub_div_two_le_22 hIM
  have hb5 : ‖riemannZeta (1 - s)‖ ≤ 16 := by
    apply norm_zeta_le_of_one_le_re'
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    rw [hre]
    linarith
  calc ‖riemannZeta s‖
      = ‖(2:ℂ) * (2*π:ℂ)^(-(1-s)) * Complex.Gamma (1-s) * Complex.cos (π*(1-s)/2)
          * riemannZeta (1-s)‖ := by rw [hFE]
    _ = ‖(2:ℂ)‖ * ‖(2*π:ℂ)^(-(1-s))‖ * ‖Complex.Gamma (1-s)‖
          * ‖Complex.cos (π*(1-s)/2)‖ * ‖riemannZeta (1-s)‖ := by
        simp [norm_mul]
    _ ≤ 2 * 1 * 87178291200 * ((2.7182818286:ℝ)^35 * (867/500)) * 16 := by
        gcongr
    _ = 2 * 87178291200 * 16 * ((2.7182818286:ℝ)^35 * (867/500)) := by ring


/-- Enlarged-radius geometry helpers at `71/5` (= 14.2, the strip-sphere image range). -/
lemma norm_sub_one_le_of_norm_sub_C_le_142 {s : ℂ} (h : ‖s - C‖ ≤ (71 : ℝ) / 5) :
    ‖s - 1‖ ≤ (71 : ℝ) / 5 + Real.sqrt (1 / 4 + T02 ^ 2) := by
  have hadd : s - 1 = (s - C) + (C - 1) := by ring
  calc ‖s - 1‖ = ‖(s - C) + (C - 1)‖ := by rw [hadd]
    _ ≤ ‖s - C‖ + ‖C - 1‖ := norm_add_le _ _
    _ ≤ (71 : ℝ) / 5 + ‖C - 1‖ := by linarith
    _ = (71 : ℝ) / 5 + ‖(1 : ℂ) - C‖ := by rw [norm_sub_rev]
    _ = (71 : ℝ) / 5 + Real.sqrt (1 / 4 + T02 ^ 2) := by rw [cornerDist_one]

lemma im_le_T02_add_142 {s : ℂ} (h : ‖s - C‖ ≤ (71 : ℝ) / 5) : s.im ≤ T02 + (71 : ℝ) / 5 := by
  have h1 : ‖s - C‖ ^ 2 ≤ ((71 : ℝ) / 5) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (norm_nonneg _) h
  have h2 : (s.im - T02) ^ 2 ≤ ((71 : ℝ) / 5) ^ 2 := by rw [norm_sub_C_sq s] at h1; nlinarith
  have habs : |s.im - T02| ≤ (71 : ℝ) / 5 := abs_le_of_sq_le_sq h2 (by norm_num)
  linarith [(abs_le.mp habs).2]

lemma T02_sub_142_le_im {s : ℂ} (h : ‖s - C‖ ≤ (71 : ℝ) / 5) : T02 - (71 : ℝ) / 5 ≤ s.im := by
  have h1 : ‖s - C‖ ^ 2 ≤ ((71 : ℝ) / 5) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (norm_nonneg _) h
  have h2 : (s.im - T02) ^ 2 ≤ ((71 : ℝ) / 5) ^ 2 := by rw [norm_sub_C_sq s] at h1; nlinarith
  have habs : |s.im - T02| ≤ (71 : ℝ) / 5 := abs_le_of_sq_le_sq h2 (by norm_num)
  linarith [(abs_le.mp habs).1]

lemma re_ge_half_sub_142 {s : ℂ} (h : ‖s - C‖ ≤ (71 : ℝ) / 5) : 1 / 2 - (71 : ℝ) / 5 ≤ s.re := by
  have h1 : ‖s - C‖ ^ 2 ≤ ((71 : ℝ) / 5) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (norm_nonneg _) h
  have h2 : (s.re - 1 / 2) ^ 2 ≤ ((71 : ℝ) / 5) ^ 2 := by rw [norm_sub_C_sq s] at h1; nlinarith
  have habs : |s.re - 1 / 2| ≤ (71 : ℝ) / 5 := abs_le_of_sq_le_sq h2 (by norm_num)
  linarith [(abs_le.mp habs).1]

lemma neg_67_10_le_half_sub_142 : -(14 : ℝ) ≤ 1 / 2 - (71 : ℝ) / 5 := by norm_num

lemma T02_add_142_le_143_10 : T02 + (71 : ℝ) / 5 ≤ (22 : ℝ) := by
  have hv : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  rw [hv]; norm_num

lemma neg_6_100_le_T02_sub_142 : -(22 : ℝ) ≤ T02 - (71 : ℝ) / 5 := by
  have hv : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
  rw [hv]; norm_num

/-- Enlarged `ffunAnnulusM` at radius `71/5`. -/
noncomputable def ffunAnnulusM_142 : ℝ :=
  ((71 : ℝ) / 5 + (712 : ℝ) / 100) * (2 * 87178291200 * 16 * ((2.7182818286:ℝ)^35 * (867/500)))

lemma le_ffunAnnulusM_142_of_le {s : ℂ} (C : ℝ) (hC0 : 0 ≤ C)
    (hC : C ≤ 2 * 87178291200 * 16 * ((2.7182818286 : ℝ) ^ 35 * (867 / 500)))
    (h1 : ‖s - 1‖ ≤ (71 : ℝ) / 5 + Real.sqrt (1 / 4 + T02 ^ 2))
    (h2 : ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * C) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ffunAnnulusM_142 := by
  have hs : Real.sqrt (1 / 4 + T02 ^ 2) ≤ (712 : ℝ) / 100 :=
    sqrt_le (by norm_num) (by norm_num [T02, T0])
  have h1' : ‖s - 1‖ ≤ (71 : ℝ) / 5 + (712 : ℝ) / 100 := by linarith
  calc ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * C := h2
    _ ≤ ((71 : ℝ) / 5 + (712 : ℝ) / 100) * (2 * 87178291200 * 16 * ((2.7182818286 : ℝ) ^ 35 * (867 / 500))) := by
        exact mul_le_mul h1' hC hC0 (by norm_num : (0:ℝ) ≤ (71 : ℝ) / 5 + (712 : ℝ) / 100)
    _ = ffunAnnulusM_142 := rfl

lemma two_le_ffunAnnulusM_142 : (2 : ℝ) ≤ ffunAnnulusM_142 := by
  have h1 : (2 : ℝ) ≤ (71 : ℝ) / 5 + (712 : ℝ) / 100 := by norm_num
  have h2 : (1 : ℝ) ≤ 2 * 87178291200 * 16 * ((2.7182818286 : ℝ) ^ 35 * (867 / 500)) := by
    have e : (1 : ℝ) ≤ (2.7182818286 : ℝ) ^ 35 := one_le_pow₀ (by norm_num)
    have e2 : (1 : ℝ) ≤ (867 : ℝ) / 500 := by norm_num
    have e3 : (1 : ℝ) ≤ (2.7182818286 : ℝ) ^ 35 * (867 / 500) := by
      simpa using mul_le_mul e e2 (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ (2.7182818286 : ℝ) ^ 35)
    nlinarith [e3]
  calc (2 : ℝ) = 2 * 1 := by norm_num
    _ ≤ ((71 : ℝ) / 5 + (712 : ℝ) / 100) * (2 * 87178291200 * 16 * ((2.7182818286 : ℝ) ^ 35 * (867 / 500))) :=
        mul_le_mul h1 h2 (by norm_num) (by norm_num)
    _ = ffunAnnulusM_142 := rfl

lemma norm_ffun_le_of_re_le_142 {s : ℂ} (hσ : s.re ≤ -(7 : ℝ) / 100)
    (hσ' : -(14 : ℝ) ≤ s.re) (hIM : |s.im| ≤ (22 : ℝ)) :
    ‖OnlineZetaPoleRemoved.ffun s‖
      ≤ ‖s - 1‖ * (2 * 87178291200 * 16 * ((2.7182818286:ℝ)^35 * (867/500))) := by
  apply norm_ffun_le_of_norm_zeta_le
  · intro h
    have hre : s.re = (1 : ℝ) := by rw [h]; simp
    linarith
  · exact norm_zeta_le_of_re_le_142 hσ hσ' hIM


lemma norm_zeta_le_thin_wide {s : ℂ} (hσ0 : 0 < s.re) (hσ : s.re ≤ (93 : ℝ) / 100)
    (hIM : (6 : ℝ) / 100 ≤ |s.im|) (hIM' : |s.im| ≤ (22 : ℝ)) :
    ‖riemannZeta s‖ ≤ 2 * 1 * 72000 * ((2.7182818286:ℝ)^35 * (867/500)) * 378 := by
  have hnn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n hn
    have hre := congr_arg (·.re) hn
    have h1 : (1 - s : ℂ).re = 1 - s.re := by simp
    have h2 : (-(n : ℂ)).re = -(n : ℝ) := by simp
    rw [h1, h2] at hre
    linarith
  have hsne1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    have him : (1 - s : ℂ).im = (1 : ℂ).im := congr_arg (·.im) h
    have h3 : (1 - s : ℂ).im = -s.im := by simp
    have h4 : (1 : ℂ).im = 0 := by simp
    rw [h3, h4] at him
    have h0 : s.im = 0 := by linarith
    rw [h0] at hIM
    norm_num at hIM
  have hFE := riemannZeta_one_sub hnn hsne1
  have hrw : (1 : ℂ) - (1 - s) = s := by ring
  rw [hrw] at hFE
  have hb1 : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  have hb2 : ‖(2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 1 := by
    have hbase : (2 * (π : ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have hre : (-(1 - s) : ℂ).re = s.re - 1 := by simp
    rw [hre]
    calc (2 * π) ^ (s.re - 1) ≤ (2 * π) ^ (0:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hb3 : ‖Complex.Gamma (1 - s)‖ ≤ 72000 := by
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    have hpos : (0:ℝ) < (1 - s).re := by rw [hre]; linarith
    have h1 : ‖Complex.Gamma (1 - s)‖ ≤ Real.Gamma (1 - s).re :=
      OnlineZetaGammaBound.cGammaLeRealGammaRe hpos
    have h2 : Real.Gamma (1 - s).re ≤ 72000 := by
      rw [hre]
      have hrec : Real.Gamma ((1 - s.re) + 1) = (1 - s.re) * Real.Gamma (1 - s.re) :=
        Real.Gamma_add_one (by linarith)
      have hup : Real.Gamma ((1 - s.re) + 1) ≤ 5040 := by
        apply realGamma_le_on
        · linarith
        · linarith
      have hdiv : Real.Gamma (1 - s.re) = Real.Gamma ((1 - s.re) + 1) / (1 - s.re) := by
        rw [eq_div_iff (by linarith : (1 - s.re) ≠ 0), mul_comm]; exact hrec.symm
      rw [hdiv, div_le_iff₀ (by linarith : (0:ℝ) < 1 - s.re)]
      calc Real.Gamma ((1 - s.re) + 1) ≤ 5040 := hup
        _ ≤ 72000 * (1 - s.re) := by
            have h1 : (7:ℝ)/100 ≤ 1 - s.re := by linarith [hσ]
            calc (5040:ℝ) = 72000 * (7/100) := by norm_num
              _ ≤ 72000 * (1 - s.re) := by linarith [h1]
    linarith
  have hb4 : ‖Complex.cos (π * (1 - s) / 2)‖ ≤ (2.7182818286:ℝ)^35 * (867/500) :=
    norm_cos_pi_one_sub_div_two_le_22 hIM'
  have hb5 : ‖riemannZeta (1 - s)‖ ≤ 378 := by
    have hpos : (0:ℝ) < (1 - s).re := by
      have hre : (1 - s : ℂ).re = 1 - s.re := by simp
      rw [hre]; linarith
    have hg := Ap3.RvM.norm_riemannZeta_le_of_re_pos hpos hsne1
    have hre : (1 - s : ℂ).re = 1 - s.re := by simp
    have hnorm_s : (6:ℝ)/100 ≤ ‖s‖ := le_trans hIM (Complex.abs_im_le_norm s)
    have hnorm_1s : ‖1 - s‖ ≤ 25 := by
      have h1 : ‖(1:ℂ)‖ = 1 := by norm_num
      have h2 : ‖(-s : ℂ)‖ = ‖s‖ := norm_neg s
      have h3 : (1:ℂ) - s = (1:ℂ) + (-s) := by ring
      rw [h3]
      calc ‖(1:ℂ) + (-s)‖ ≤ ‖(1:ℂ)‖ + ‖-s‖ := norm_add_le _ _
        _ = 1 + ‖s‖ := by rw [h1, h2]
        _ ≤ 25 := by
            have h4 : ‖s‖ ≤ 24 := by
              have h5 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
              have h6 : |s.re| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [hσ0, hσ]
              linarith [h5, h6, hIM']
            linarith
    have hdiv : 1 / ‖1 - (1 - s)‖ ≤ ((6:ℝ)/100)⁻¹ := by
      have h1 : (1:ℂ) - (1 - s) = s := by ring
      rw [h1]
      have hle := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (6:ℝ)/100) hnorm_s
      simpa using hle
    have hterm : ‖1 - s‖ / (1 - s).re ≤ 360 := by
      rw [hre, div_le_iff₀ (by linarith : (0:ℝ) < 1 - s.re)]
      calc ‖1 - s‖ ≤ 25 := hnorm_1s
        _ ≤ 360 * (1 - s.re) := by nlinarith [hσ]
    calc ‖riemannZeta (1 - s)‖ ≤ 1 / 2 + 1 / ‖1 - (1 - s)‖ + ‖1 - s‖ / (1 - s).re := hg
      _ ≤ 1 / 2 + ((6:ℝ)/100)⁻¹ + 360 := by linarith [hdiv, hterm]
      _ ≤ 378 := by norm_num
  calc ‖riemannZeta s‖
      = ‖(2:ℂ) * (2 * (π:ℂ))^(-(1 - s))
          * Complex.Gamma (1 - s) * Complex.cos (π*(1-s)/2)
          * riemannZeta (1-s)‖ := by rw [hFE]
    _ = ‖(2:ℂ)‖ * ‖(2 * (π:ℂ))^(-(1 - s))‖ * ‖Complex.Gamma (1 - s)‖
          * ‖Complex.cos (π*(1-s)/2)‖ * ‖riemannZeta (1-s)‖ := by
        simp
    _ ≤ 2 * 1 * 72000 * ((2.7182818286:ℝ)^35 * (867/500)) * 378 := by
        gcongr
    _ = 2 * 1 * 72000 * ((2.7182818286:ℝ)^35 * (867/500)) * 378 := by ring

lemma norm_ffun_le_thin_wide {s : ℂ} (hs1 : s ≠ 1) (hσ0 : 0 < s.re) (hσ : s.re ≤ (93 : ℝ) / 100)
    (hIM : (6 : ℝ) / 100 ≤ |s.im|) (hIM' : |s.im| ≤ (22 : ℝ)) :
    ‖OnlineZetaPoleRemoved.ffun s‖
      ≤ ‖s - 1‖ * (2 * 1 * 72000 * ((2.7182818286:ℝ)^35 * (867/500)) * 378) := by
  apply norm_ffun_le_of_norm_zeta_le hs1
  exact norm_zeta_le_thin_wide hσ0 hσ hIM hIM'

lemma norm_ffun_le_mid_wide {s : ℂ} (hs1 : s ≠ 1) (hσ0 : (93 : ℝ) / 100 < s.re)
    (hσ : s.re ≤ (107 : ℝ) / 100) (hIM : (6 : ℝ) / 100 ≤ |s.im|) (hIM' : |s.im| ≤ (22 : ℝ)) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * 44 := by
  apply norm_ffun_le_of_norm_zeta_le hs1
  have hpos : (0:ℝ) < s.re := by linarith
  have hg := Ap3.RvM.norm_riemannZeta_le_of_re_pos hpos hs1
  have hnorm_s : (6:ℝ)/100 ≤ ‖1 - s‖ := by
    have him : |(1 - s : ℂ).im| = |s.im| := by
      have h1 : (1 - s : ℂ).im = -s.im := by simp
      rw [h1, abs_neg]
    calc (6:ℝ)/100 ≤ |s.im| := hIM
      _ = |(1 - s : ℂ).im| := him.symm
      _ ≤ ‖1 - s‖ := Complex.abs_im_le_norm _
  have hnorm : ‖s‖ ≤ 24 := by
    have h5 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h6 : |s.re| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hσ0, hσ]
    linarith [h5, h6, hIM']
  calc ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := hg
    _ ≤ 1 / 2 + ((6:ℝ)/100)⁻¹ + 26 := by
        have h1 : 1 / ‖1 - s‖ ≤ ((6:ℝ)/100)⁻¹ := by
          have hle := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (6:ℝ)/100) hnorm_s
          simpa using hle
        have h2 : ‖s‖ / s.re ≤ 26 := by
          rw [div_le_iff₀ hpos]
          nlinarith [hnorm, hσ0]
        linarith [h1, h2]
    _ ≤ 44 := by norm_num

lemma norm_ffun_le_right_wide {s : ℂ} (hs1 : s ≠ 1) (hσ : (1 : ℝ) ≤ s.re)
    (hσ' : s.re ≤ (107 : ℝ) / 100) (hIM : (6 : ℝ) / 100 ≤ |s.im|) (hIM' : |s.im| ≤ (22 : ℝ)) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ‖s - 1‖ * 42 := by
  apply norm_ffun_le_of_norm_zeta_le hs1
  have hpos : (0:ℝ) < s.re := by linarith
  have hg := Ap3.RvM.norm_riemannZeta_le_of_re_pos hpos hs1
  have hnorm_s : (6:ℝ)/100 ≤ ‖1 - s‖ := by
    have him : |(1 - s : ℂ).im| = |s.im| := by
      have h1 : (1 - s : ℂ).im = -s.im := by simp
      rw [h1, abs_neg]
    calc (6:ℝ)/100 ≤ |s.im| := hIM
      _ = |(1 - s : ℂ).im| := him.symm
      _ ≤ ‖1 - s‖ := Complex.abs_im_le_norm _
  have hnorm : ‖s‖ ≤ 24 := by
    have h5 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h6 : |s.re| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hσ, hσ']
    linarith [h5, h6, hIM']
  calc ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := hg
    _ ≤ 1 / 2 + ((6:ℝ)/100)⁻¹ + 24 := by
        have h1 : 1 / ‖1 - s‖ ≤ ((6:ℝ)/100)⁻¹ := by
          have hle := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (6:ℝ)/100) hnorm_s
          simpa using hle
        have h2 : ‖s‖ / s.re ≤ 24 := by
          rw [div_le_iff₀ hpos]
          linarith [hnorm, hσ]
        linarith [h1, h2]
    _ ≤ 42 := by norm_num

lemma im_le_or_14_le_low {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hlo : R - 6 / 100 ≤ ‖s - C‖) :
    s.im ≤ (6 : ℝ) / 100 ∨ (14 : ℝ) ≤ s.im := by
  by_cases hT : s.im ≤ T02
  · left
    have hgap := abs_im_sub_T02_ge_low hσ0 hσ1 hlo
    have habs : |s.im - T02| = T02 - s.im := by
      rw [abs_of_nonpos (show s.im - T02 ≤ 0 by linarith)]; ring
    rw [habs] at hgap
    linarith [T02_sub_sqrt_gap_le_low]
  · right
    have hgap := abs_im_sub_T02_ge_low hσ0 hσ1 hlo
    have habs : |s.im - T02| = s.im - T02 := by
      rw [abs_of_nonneg (show (0 : ℝ) ≤ s.im - T02 by linarith)]
    rw [habs] at hgap
    have hT2 : T02 = (707 : ℝ) / 100 := by norm_num [T02, T0]
    linarith [sqrt_gap_ge_693_sub_T02_low]

/-! ## D13 whole-annulus assembly: annulus geometry, the wide GAP for the
sliver / right-edge slices, and ffun lifts of the high-band edge bounds.
These close the `Re s` cases the `0 < Re s ≤ 1` GAP engine (`im_le_or_t_lo_le`)
does not reach.  NO RH CLAIM: pure geometry and norm estimates. -/

/-! ## Shared geometry helpers -/

theorem norm_ffun_le_on_annulus_low {s : ℂ} (hlo : R - 6 / 100 ≤ ‖s - C‖)
    (hhi : ‖s - C‖ ≤ (71 : ℝ) / 5) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ffunAnnulusM_142 := by
  have hnorm1 : ‖s - 1‖ ≤ (71 : ℝ) / 5 + Real.sqrt (1 / 4 + T02 ^ 2) :=
    norm_sub_one_le_of_norm_sub_C_le_142 hhi
  have him_le : s.im ≤ T02 + (71 : ℝ) / 5 := im_le_T02_add_142 hhi
  have him_ge : T02 - (71 : ℝ) / 5 ≤ s.im := T02_sub_142_le_im hhi
  have hre_ge : 1 / 2 - (71 : ℝ) / 5 ≤ s.re := re_ge_half_sub_142 hhi
  by_cases hA : (107 : ℝ) / 100 ≤ s.re
  · -- Region 1: Re s ≥ 107/100
    exact le_ffunAnnulusM_142_of_le 16 (by norm_num) (by norm_num) hnorm1
      (norm_ffun_le_of_one_le_re hA)
  · -- Re s < 107/100
    have hA' : s.re < (107 : ℝ) / 100 := not_le.mp hA
    by_cases hB : s.re ≤ -(7 : ℝ) / 100
    · -- Region 2: Re s ≤ -7/100
      have hσ' : -(14 : ℝ) ≤ s.re := by linarith [hre_ge, neg_67_10_le_half_sub_142]
      have hIM : |s.im| ≤ (22 : ℝ) :=
        abs_le.mpr ⟨by linarith [him_ge, neg_6_100_le_T02_sub_142],
          by linarith [him_le, T02_add_142_le_143_10]⟩
      exact le_ffunAnnulusM_142_of_le (2 * 87178291200 * 16 * ((2.7182818286:ℝ)^35 * (867/500)))
        (by positivity) (le_refl _) hnorm1
        (norm_ffun_le_of_re_le_142 hB hσ' hIM)
    · -- -7/100 < Re s < 107/100
      have hB' : -(7 : ℝ) / 100 < s.re := not_le.mp hB
      by_cases hC : s.re ≤ 0
      · -- Sliver: -7/100 < Re s ≤ 0
        by_cases hs0 : s = 0
        · -- s = 0: ffun 0 = 1/2
          have h : ‖OnlineZetaPoleRemoved.ffun s‖ = 1 / 2 := by
            rw [hs0, OnlineZetaPoleRemoved.ffun_zero]
            norm_num
          rw [h]
          have h2 : (1 / 2 : ℝ) ≤ 2 := by norm_num
          linarith [two_le_ffunAnnulusM_142]
        · -- Sliver, s ≠ 0: wide GAP
          have hwide : (s.re - 1 / 2) ^ 2 ≤ ((57 : ℝ) / 100) ^ 2 := by
            have h1 : -(57 : ℝ) / 100 ≤ s.re - 1 / 2 := by linarith
            have h2 : s.re - 1 / 2 ≤ (57 : ℝ) / 100 := by linarith
            nlinarith
          rcases im_le_or_one_le_low hwide hlo with him | him
          · -- Im ≤ 6/100: sliver bound (split on |s.im| ≥ 6/100)
            by_cases hge : (6 : ℝ) / 100 ≤ |s.im|
            · have hIM' : |s.im| ≤ (22 : ℝ) := by
                have h2 : -s.im ≤ 22 := by linarith [him_ge, neg_6_100_le_T02_sub_142]
                rw [abs_le]; constructor <;> linarith [h2, him]
              have h2 := norm_ffun_le_sliver_wide hs0 hB' hC hge hIM'
              exact le_ffunAnnulusM_142_of_le
                (2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((5/2 + ((6:ℝ)/100)⁻¹) * 22))
                (by positivity) (by
                  have e : (1:ℝ) ≤ (2.7182818286:ℝ)^35 := one_le_pow₀ (by norm_num)
                  have e2 : (1:ℝ) ≤ 867/500 := by norm_num
                  nlinarith [e, e2, mul_le_mul e e2 (by norm_num) (by norm_num)])
                hnorm1 h2
            · have hIM : |s.im| ≤ (6 : ℝ) / 100 := le_of_not_ge hge
              exact le_ffunAnnulusM_142_of_le 24 (by norm_num) (by norm_num) hnorm1
                (norm_ffun_le_on_sliver hs0 hB' hC hIM)
          · -- 1 ≤ Im: high-band left
            have him' : s.im ≤ (22 : ℝ) := by linarith [him_le, T02_add_142_le_143_10]
            exact le_ffunAnnulusM_142_of_le
              (2 * 1 * 2 * ((2.7182818286:ℝ)^35 * (867/500)) * ((7/2) * 22))
              (by positivity) (by norm_num) hnorm1
              (norm_ffun_le_high_band_left_142 hB' hC him him')
      · -- 0 < Re s < 107/100
        have hC' : (0 : ℝ) < s.re := not_le.mp hC
        by_cases hD : s.re ≤ 1
        · -- 0 < Re s ≤ 1
          by_cases hs1 : s = 1
          · -- s = 1: ffun 1 = 1
            have h : ‖OnlineZetaPoleRemoved.ffun s‖ = 1 := by
              rw [hs1, OnlineZetaPoleRemoved.ffun_one]
              norm_num
            rw [h]
            have h2 : (1 : ℝ) ≤ 2 := by norm_num
            linarith [two_le_ffunAnnulusM_142]
          · -- im_le_or_t_lo_le
            rcases im_le_or_14_le_low hC' hD hlo with him | him
            · -- Im ≤ 6/100: thin band or disk-edge (split on |s.im| ≥ 6/100)
              by_cases hge : (6 : ℝ) / 100 ≤ |s.im|
              · have hIM' : |s.im| ≤ (22 : ℝ) := by
                  have h2 : -s.im ≤ 22 := by linarith [him_ge, neg_6_100_le_T02_sub_142]
                  rw [abs_le]; constructor <;> linarith [h2, him]
                by_cases hE2 : s.re ≤ (93 : ℝ) / 100
                · have h2 := norm_ffun_le_thin_wide hs1 hC' hE2 hge hIM'
                  exact le_ffunAnnulusM_142_of_le
                    (2 * 1 * 72000 * ((2.7182818286:ℝ)^35 * (867/500)) * 378)
                    (by positivity) (by
                      have e : (1:ℝ) ≤ (2.7182818286:ℝ)^35 := one_le_pow₀ (by norm_num)
                      have e2 : (1:ℝ) ≤ 867/500 := by norm_num
                      nlinarith [e, e2, mul_le_mul e e2 (by norm_num) (by norm_num)])
                    hnorm1 h2
                · have hE2' : (93 : ℝ) / 100 < s.re := not_le.mp hE2
                  exact le_ffunAnnulusM_142_of_le 44 (by norm_num) (by norm_num) hnorm1
                    (norm_ffun_le_mid_wide hs1 hE2' (by linarith) hge hIM')
              have hIM : |s.im| ≤ (6 : ℝ) / 100 := le_of_not_ge hge
              by_cases hE : s.re ≤ (93 : ℝ) / 100
              · -- thin band
                exact le_ffunAnnulusM_142_of_le 41 (by norm_num) (by norm_num) hnorm1
                  (norm_ffun_le_thin_band hC' hE hIM)
              · -- 93/100 < Re s ≤ 1: disk-edge
                have hE' : (93 : ℝ) / 100 < s.re := not_le.mp hE
                have h2 := norm_ffun_le_disk_edge hs1 hE' hD hIM
                linarith [two_le_ffunAnnulusM_142]
            · -- 14 ≤ Im: thin/mid wide
              have him' : |s.im| ≤ (22 : ℝ) := by
                have h2 : -s.im ≤ 22 := by linarith [him_ge, neg_6_100_le_T02_sub_142]
                rw [abs_le]; constructor <;> linarith [h2, him_le, T02_add_142_le_143_10]
              have hge : (6 : ℝ) / 100 ≤ |s.im| := by
                rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s.im)]; linarith
              by_cases hE2 : s.re ≤ (93 : ℝ) / 100
              · exact le_ffunAnnulusM_142_of_le
                  (2 * 1 * 72000 * ((2.7182818286:ℝ)^35 * (867/500)) * 378)
                  (by positivity) (by
                    have e : (1:ℝ) ≤ (2.7182818286:ℝ)^35 := one_le_pow₀ (by norm_num)
                    have e2 : (1:ℝ) ≤ 867/500 := by norm_num
                    nlinarith [e, e2, mul_le_mul e e2 (by norm_num) (by norm_num)])
                  hnorm1 (norm_ffun_le_thin_wide hs1 hC' hE2 hge him')
              · have hE2' : (93 : ℝ) / 100 < s.re := not_le.mp hE2
                exact le_ffunAnnulusM_142_of_le 44 (by norm_num) (by norm_num) hnorm1
                  (norm_ffun_le_mid_wide hs1 hE2' (by linarith) hge him')
        · -- 1 < Re s < 107/100: right edge / high-band right
          have hD' : (1 : ℝ) < s.re := not_le.mp hD
          have hs1 : s ≠ 1 := by
            intro h
            rw [h] at hD'
            norm_num at hD'
          have hwide : (s.re - 1 / 2) ^ 2 ≤ ((57 : ℝ) / 100) ^ 2 := by
            have h1 : -(57 : ℝ) / 100 ≤ s.re - 1 / 2 := by linarith
            have h2 : s.re - 1 / 2 ≤ (57 : ℝ) / 100 := by linarith
            nlinarith
          rcases im_le_or_one_le_low hwide hlo with him | him
          · -- Im ≤ 6/100: right edge (split on |s.im| ≥ 6/100)
            by_cases hge : (6 : ℝ) / 100 ≤ |s.im|
            · have hIM' : |s.im| ≤ (22 : ℝ) := by
                have h2 : -s.im ≤ 22 := by linarith [him_ge, neg_6_100_le_T02_sub_142]
                rw [abs_le]; constructor <;> linarith [h2, him]
              exact le_ffunAnnulusM_142_of_le 42 (by norm_num) (by norm_num) hnorm1
                (norm_ffun_le_right_wide hs1 (by linarith) (by linarith) hge hIM')
            have hIM : |s.im| ≤ (6 : ℝ) / 100 := le_of_not_ge hge
            have h2 := norm_ffun_le_thin_band_right_edge hs1 (by linarith) (by linarith) hIM
            linarith [two_le_ffunAnnulusM_142]
          · -- 1 ≤ Im: high-band right
            have him' : s.im ≤ (22 : ℝ) := by linarith [him_le, T02_add_142_le_143_10]
            exact le_ffunAnnulusM_142_of_le ((7/2) * 22)
              (by positivity) (by norm_num) hnorm1
              (norm_ffun_le_high_band_right_142 hs1 (by linarith) him him')

/-- **D13 upper bound, whole annulus.**  For every `s` on the η-annulus
(`Rin ≤ ‖s - C‖ ≤ R`), `‖ffun s‖ ≤ ffunAnnulusM ≈ 1.4e16`.  This is the uniform
numeric bound that feeds the D15 quadrature/aliasing instantiation. -/
theorem norm_ffun_le_on_annulus {s : ℂ} (hlo : Rin ≤ ‖s - C‖) (hhi : ‖s - C‖ ≤ R) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≤ ffunAnnulusM := by
  have hnorm1 : ‖s - 1‖ ≤ R + Real.sqrt (1 / 4 + T02 ^ 2) :=
    norm_sub_one_le_of_norm_sub_C_le hhi
  have him_le : s.im ≤ T02 + R := im_le_T02_add_R hhi
  have him_ge : T02 - R ≤ s.im := T02_sub_R_le_im hhi
  have hre_ge : 1 / 2 - R ≤ s.re := re_ge_half_sub_R hhi
  by_cases hA : (107 : ℝ) / 100 ≤ s.re
  · -- Region 1: Re s ≥ 107/100
    exact le_ffunAnnulusM_of_le 16 (by norm_num) (by norm_num) hnorm1
      (norm_ffun_le_of_one_le_re hA)
  · -- Re s < 107/100
    have hA' : s.re < (107 : ℝ) / 100 := not_le.mp hA
    by_cases hB : s.re ≤ -(7 : ℝ) / 100
    · -- Region 2: Re s ≤ -7/100
      have hσ' : -(67 : ℝ) / 10 ≤ s.re := by linarith [hre_ge, neg_67_10_le_half_sub_R]
      have hIM : |s.im| ≤ 143 / 10 :=
        abs_le.mpr ⟨by linarith [him_ge, neg_6_100_le_T02_sub_R],
          by linarith [him_le, T02_add_R_le_143_10]⟩
      exact le_ffunAnnulusM_of_le (2 * 5040 * 16 * ((2.7182818286:ℝ)^22 * (867/500)))
        (by positivity) (le_refl _) hnorm1
        (norm_ffun_le_of_re_le hB hσ' hIM)
    · -- -7/100 < Re s < 107/100
      have hB' : -(7 : ℝ) / 100 < s.re := not_le.mp hB
      by_cases hC : s.re ≤ 0
      · -- Sliver: -7/100 < Re s ≤ 0
        by_cases hs0 : s = 0
        · -- s = 0: ffun 0 = 1/2
          have h : ‖OnlineZetaPoleRemoved.ffun s‖ = 1 / 2 := by
            rw [hs0, OnlineZetaPoleRemoved.ffun_zero]
            norm_num
          rw [h]
          have h2 : (1 / 2 : ℝ) ≤ 2 := by norm_num
          linarith [two_le_ffunAnnulusM]
        · -- Sliver, s ≠ 0: wide GAP
          have hwide : (s.re - 1 / 2) ^ 2 ≤ ((57 : ℝ) / 100) ^ 2 := by
            have h1 : -(57 : ℝ) / 100 ≤ s.re - 1 / 2 := by linarith
            have h2 : s.re - 1 / 2 ≤ (57 : ℝ) / 100 := by linarith
            nlinarith
          rcases im_le_or_one_le hwide hlo with him | him
          · -- Im ≤ 6/100: sliver bound
            have hIM : |s.im| ≤ (6 : ℝ) / 100 :=
              abs_le.mpr ⟨by linarith [him_ge, neg_6_100_le_T02_sub_R], by linarith [him]⟩
            exact le_ffunAnnulusM_of_le 24 (by norm_num) (by norm_num) hnorm1
              (norm_ffun_le_on_sliver hs0 hB' hC hIM)
          · -- 1 ≤ Im: high-band left
            have him' : s.im ≤ (709 : ℝ) / 50 := by linarith [him_le, T02_add_R_le_709_50]
            exact le_ffunAnnulusM_of_le
              (2 * 1 * 2 * ((2.7182818286:ℝ)^22 * (867/500)) * ((7/2) * (709/50)))
              (by positivity) (by norm_num) hnorm1
              (norm_ffun_le_high_band_left hB' hC him him')
      · -- 0 < Re s < 107/100
        have hC' : (0 : ℝ) < s.re := not_le.mp hC
        by_cases hD : s.re ≤ 1
        · -- 0 < Re s ≤ 1
          by_cases hs1 : s = 1
          · -- s = 1: ffun 1 = 1
            have h : ‖OnlineZetaPoleRemoved.ffun s‖ = 1 := by
              rw [hs1, OnlineZetaPoleRemoved.ffun_one]
              norm_num
            rw [h]
            have h2 : (1 : ℝ) ≤ 2 := by norm_num
            linarith [two_le_ffunAnnulusM]
          · -- im_le_or_t_lo_le
            rcases im_le_or_t_lo_le hC' hD hlo with him | him
            · -- Im ≤ 6/100: thin band or disk-edge
              have hIM : |s.im| ≤ (6 : ℝ) / 100 :=
                abs_le.mpr ⟨by linarith [him_ge, neg_6_100_le_T02_sub_R], by linarith [him]⟩
              by_cases hE : s.re ≤ (93 : ℝ) / 100
              · -- thin band
                exact le_ffunAnnulusM_of_le 41 (by norm_num) (by norm_num) hnorm1
                  (norm_ffun_le_thin_band hC' hE hIM)
              · -- 93/100 < Re s ≤ 1: disk-edge
                have hE' : (93 : ℝ) / 100 < s.re := not_le.mp hE
                have h2 := norm_ffun_le_disk_edge hs1 hE' hD hIM
                linarith [two_le_ffunAnnulusM]
            · -- t_lo ≤ Im: J1out
              have him' : s.im ≤ OnlineZetaJ1Engine.t_hi2 := by
                linarith [him_le, T02_add_R_le_t_hi2]
              exact le_ffunAnnulusM_of_le 121 (by norm_num) (by norm_num) hnorm1
                (norm_ffun_le_high_band_J1out hC' hD him him')
        · -- 1 < Re s < 107/100: right edge / high-band right
          have hD' : (1 : ℝ) < s.re := not_le.mp hD
          have hs1 : s ≠ 1 := by
            intro h
            rw [h] at hD'
            norm_num at hD'
          have hwide : (s.re - 1 / 2) ^ 2 ≤ ((57 : ℝ) / 100) ^ 2 := by
            have h1 : -(57 : ℝ) / 100 ≤ s.re - 1 / 2 := by linarith
            have h2 : s.re - 1 / 2 ≤ (57 : ℝ) / 100 := by linarith
            nlinarith
          rcases im_le_or_one_le hwide hlo with him | him
          · -- Im ≤ 6/100: right edge
            have hIM : |s.im| ≤ (6 : ℝ) / 100 :=
              abs_le.mpr ⟨by linarith [him_ge, neg_6_100_le_T02_sub_R], by linarith [him]⟩
            have h2 := norm_ffun_le_thin_band_right_edge hs1 (by linarith) (by linarith) hIM
            linarith [two_le_ffunAnnulusM]
          · -- 1 ≤ Im: high-band right
            have him' : s.im ≤ (709 : ℝ) / 50 := by linarith [him_le, T02_add_R_le_709_50]
            exact le_ffunAnnulusM_of_le ((7/2) * (709/50))
              (by positivity) (by norm_num) hnorm1
              (norm_ffun_le_high_band_right hs1 (by linarith) him him')

/-- **D13 lower bound (compactness).**  `ffun` is entire and nonzero on the closed
annulus `R - 3/100 ≤ ‖s-C‖ ≤ R + 3/100` (D12 `ffun_nonzero_annulus`), so the
continuous function `‖ffun ·‖` attains a positive minimum there.  Lower companion
to the upper bound `norm_ffun_le_on_annulus`, completing the D13 two-sided annulus
estimate.  NO RH CLAIM: a compactness argument. -/
theorem norm_ffun_bounded_below_on_annulus :
    ∃ m > 0, ∀ s : ℂ, R - 3 / 100 ≤ ‖s - C‖ → ‖s - C‖ ≤ R + 3 / 100 →
      m ≤ ‖OnlineZetaPoleRemoved.ffun s‖ := by
  set A : Set ℂ := {z | R - 3 / 100 ≤ ‖z - C‖ ∧ ‖z - C‖ ≤ R + 3 / 100} with hAdef
  have hAeq : A = (fun z : ℂ => ‖z - C‖) ⁻¹' Set.Icc (R - 3 / 100) (R + 3 / 100) := by
    ext z
    simp [hAdef]
  have hA_closed : IsClosed A := by
    rw [hAeq]
    exact isClosed_Icc.preimage ((continuous_id.sub continuous_const).norm)
  have hA_subset : A ⊆ Metric.closedBall C (R + 3 / 100) := by
    intro z hz
    simp only [hAdef, Set.mem_ofPred_eq] at hz
    rw [Metric.mem_closedBall, Complex.dist_eq]
    exact hz.2
  have hA_compact : IsCompact A :=
    (isCompact_closedBall C (R + 3 / 100)).of_isClosed_subset hA_closed hA_subset
  have hA_nonempty : A.Nonempty := by
    refine ⟨C + (R : ℂ), ?_⟩
    simp only [hAdef, Set.mem_ofPred_eq]
    have hsub : (C + (R : ℂ)) - C = (R : ℂ) := by ring
    have hnorm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [R_gt_7] : (0:ℝ) < R)]
    constructor
    · rw [hsub, hnorm]; linarith [R_gt_7]
    · rw [hsub, hnorm]; linarith [R_gt_7]
  have hcont : ContinuousOn (fun z => ‖OnlineZetaPoleRemoved.ffun z‖) A :=
    (Differentiable.continuous OnlineZetaPoleRemoved.ffun_diffAt).norm.continuousOn
  obtain ⟨x, hx, hxmin⟩ := hA_compact.exists_isMinOn hA_nonempty hcont
  refine ⟨‖OnlineZetaPoleRemoved.ffun x‖, ?_, ?_⟩
  · exact norm_pos_iff.mpr (OnlineZetaJ1Annulus.ffun_nonzero_annulus hx.1 hx.2)
  · intro s h1 h2
    have hmin : ∀ y ∈ A,
        ‖OnlineZetaPoleRemoved.ffun x‖ ≤ ‖OnlineZetaPoleRemoved.ffun y‖ :=
      Filter.eventually_principal.mp hxmin
    exact hmin s ⟨h1, h2⟩

end OnlineZetaAnnulusBound
