import Mathlib

/-!
# Trapezoid aliasing — stage 1: roots-of-unity geometric sum

Ported from scripts/rh/validated/trapz_aliasing.lean into the formal/ build
2026-12-27. NO RH CLAIM: this is pure Fourier/series machinery.

At the `N` equally spaced sample points `2πj/N`, the exponential `exp(k·(2πj/N)·I)`
sums to `N` when `N ∣ k` and `0` otherwise (a roots-of-unity geometric sum). This is
the algebraic core of the trapezoid-rule aliasing identity.
-/

noncomputable section

open Filter Finset Topology Complex Real MeasureTheory intervalIntegral

namespace TrapzAliasing

variable {k : ℤ} {N : ℕ}

theorem two_pi_pos : (0 : ℝ) < 2 * π := by positivity

/-- `(2π : ℂ) * I ≠ 0`. -/
theorem two_pi_I_ne_zero' : (2 * π : ℂ) * I ≠ 0 := by
  have e : (2 * π : ℂ) * I = 2 * (π : ℂ) * I := by ring
  rw [e]
  exact Complex.two_pi_I_ne_zero

theorem Nat.cast_Ne_zero_of_pos (hN : 0 < N) : (N : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)

/-- The sample exponential `exp(k·(2πj/N)·I)` equals `r ^ j` for the root of unity
`r = exp(k·2π·I / N)`. -/
theorem cexp_sample_eq_pow (j : ℕ) :
    cexp ((k : ℂ) * (2 * π : ℂ) * (j : ℂ) * I / (N : ℂ)) =
      cexp ((k : ℂ) * (2 * π : ℂ) * I / (N : ℂ)) ^ j := by
  have harg : (k : ℂ) * (2 * π : ℂ) * (j : ℂ) * I / (N : ℂ)
      = (j : ℂ) * ((k : ℂ) * (2 * π : ℂ) * I / (N : ℂ)) := by ring
  rw [harg, ← Complex.exp_nat_mul]

/-- `exp(k·2π·I/N) = 1` iff `N ∣ k`. -/
theorem cexp_sample_eq_one_iff (hN : 0 < N) :
    cexp ((k : ℂ) * (2 * π : ℂ) * I / (N : ℂ)) = 1 ↔ (N : ℤ) ∣ k := by
  constructor
  · rw [Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_Ne_zero_of_pos hN
    -- hn : (k:ℂ)*(2*π:ℂ)*I/(N:ℂ) = ↑n*(2*↑π*I); clear the /N
    have hA : (k : ℂ) * (2 * π : ℂ) * I = ↑n * (2 * ↑π * I) * (N : ℂ) := by
      calc (k : ℂ) * (2 * π : ℂ) * I
          = ((k : ℂ) * (2 * π : ℂ) * I / (N : ℂ)) * (N : ℂ) := by field_simp
        _ = (↑n * (2 * ↑π * I)) * (N : ℂ) := by rw [hn]
    -- cancel the nonzero factor (2π)*I
    have hB : (k : ℂ) = (n : ℂ) * (N : ℂ) := by
      apply mul_right_cancel₀ two_pi_I_ne_zero'
      have e1 : (k : ℂ) * ((2 * π : ℂ) * I) = (k : ℂ) * (2 * π : ℂ) * I := by ring
      have e2 : ((n : ℂ) * (N : ℂ)) * ((2 * π : ℂ) * I) = ↑n * (2 * ↑π * I) * (N : ℂ) := by
        ring
      rw [e1, e2]
      exact hA
    -- descend to ℤ
    have hC : k = n * (N : ℤ) := by
      have hcast : ((n * (N : ℤ) : ℤ) : ℂ) = (n : ℂ) * (N : ℂ) := by
        push_cast
        ring
      exact Int.cast_inj.mp (hB.trans hcast.symm)
    rw [hC]
    ring
  · rintro ⟨c, hc⟩
    rw [Complex.exp_eq_one_iff]
    refine ⟨c, ?_⟩
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_Ne_zero_of_pos hN
    have hkc : (k : ℂ) = (N : ℂ) * (c : ℂ) := by exact_mod_cast hc
    calc (k : ℂ) * (2 * π : ℂ) * I / (N : ℂ)
        = ((N : ℂ) * (c : ℂ)) * (2 * π : ℂ) * I / (N : ℂ) := by rw [hkc]
      _ = (c : ℂ) * (2 * π : ℂ) * I := by field_simp
      _ = ↑c * (2 * ↑π * I) := by ring

/-- Roots-of-unity geometric sum at the `N` sample points. -/
theorem sum_range_cexp_sample (hN : 0 < N) :
    ∑ j ∈ Finset.range N, cexp ((k : ℂ) * (2 * π : ℂ) * (j : ℂ) * I / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_Ne_zero_of_pos hN
  rw [Finset.sum_congr rfl (fun j _ => cexp_sample_eq_pow j)]
  set r := cexp ((k : ℂ) * (2 * π : ℂ) * I / (N : ℂ)) with hr
  have hrN : r ^ N = 1 := by
    rw [hr, ← Complex.exp_nat_mul]
    have hcancel : (N : ℂ) * ((k : ℂ) * (2 * π : ℂ) * I / (N : ℂ)) =
        (k : ℂ) * (2 * π : ℂ) * I := by
      calc (N : ℂ) * ((k : ℂ) * (2 * π : ℂ) * I / (N : ℂ))
          = (k : ℂ) * (2 * π : ℂ) * I * ((N : ℂ) / (N : ℂ)) := by
            rw [div_eq_mul_inv]; ring
        _ = (k : ℂ) * (2 * π : ℂ) * I * 1 := by rw [div_self hNc]
        _ = (k : ℂ) * (2 * π : ℂ) * I := by ring
    rw [hcancel]
    have harg : (k : ℂ) * (2 * π : ℂ) * I = ((k : ℤ) : ℂ) * ((2 * π : ℂ) * I) := by
      ring
    rw [harg, Complex.exp_int_mul]
    have h1 : cexp ((2 * π : ℂ) * I) = 1 := by
      have e : (2 * π : ℂ) * I = 2 * (π : ℂ) * I := by ring
      rw [e]; exact Complex.exp_two_pi_mul_I
    rw [h1, one_zpow]
  by_cases hr1 : r = 1
  · have hcexp1 : cexp ((k : ℂ) * (2 * π : ℂ) * I / (N : ℂ)) = 1 := hr.symm.trans hr1
    have hdvd : (N : ℤ) ∣ k := (cexp_sample_eq_one_iff hN).mp hcexp1
    rw [if_pos hdvd]
    have hsum1 : ∑ j ∈ Finset.range N, r ^ j = ∑ j ∈ Finset.range N, (1 : ℂ) :=
      Finset.sum_congr rfl (fun j _ => by rw [hr1, one_pow])
    rw [hsum1]
    simp
  · have hndvd : ¬ (N : ℤ) ∣ k := fun h => hr1 ((cexp_sample_eq_one_iff hN).mpr h)
    rw [if_neg hndvd]
    rw [geom_sum_eq hr1 N, hrN]
    simp

section Alias

/-- The map `m ↦ m * N` is an equivalence `ℤ ≃ {k // (N:ℤ) ∣ k}`. -/
noncomputable def aliasEquiv (N : ℕ) (hN : 0 < N) : ℤ ≃ {k : ℤ // (N : ℤ) ∣ k} where
  toFun m := ⟨m * N, dvd_mul_left (N : ℤ) m⟩
  invFun k := k.1 / N
  left_inv := by
    intro m
    exact Int.mul_ediv_cancel m (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN))
  right_inv := by
    intro k
    apply Subtype.ext
    exact Int.ediv_mul_cancel k.2

/-- A function on `ℤ` summed over the multiples of `N`, reindexed by `m ↦ m * N`. -/
theorem tsum_ite_dvd_eq_tsum_mul (f : ℤ → ℂ) (N : ℕ) (hN : 0 < N) :
    ∑' k : ℤ, (if (N : ℤ) ∣ k then f k else 0) = ∑' m : ℤ, f (m * N) := by
  have hsupp : Function.support (fun k : ℤ => if (N : ℤ) ∣ k then f k else 0)
      ⊆ {k : ℤ | (N : ℤ) ∣ k} := by
    intro k hk
    simp only [Function.support, Set.mem_ofPred, ne_eq] at hk
    by_cases h : (N : ℤ) ∣ k
    · exact h
    · exfalso; exact hk (by simp [h])
  have h1 : ∑' k : ℤ, (if (N : ℤ) ∣ k then f k else 0)
      = ∑' x : {k : ℤ // (N : ℤ) ∣ k}, f (x : ℤ) := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun x => ?_
    exact if_pos x.2
  have h2 : ∑' x : {k : ℤ // (N : ℤ) ∣ k}, f (x : ℤ) = ∑' m : ℤ, f (m * N) := by
    have hE := (Equiv.tsum_eq (aliasEquiv N hN)
      (fun x : {k : ℤ // (N : ℤ) ∣ k} => f (x : ℤ))).symm
    rw [hE]
    refine tsum_congr fun m => ?_
    simp [aliasEquiv]
  rw [h1, h2]

/-- **Trapezoid aliasing identity**: the `N`-point trapezoidal sum of a `2π`-periodic
`g` (given by its pointwise Fourier series) equals `∑' m, ĝ(m·N)`, where `ĝ` are the
Fourier coefficients on `[0, 2π]`. NO RH CLAIM: pure Fourier machinery. -/
theorem trapz_eq_tsum_fourierCoeffOn (g : ℝ → ℂ) (N : ℕ) (hN : 0 < N)
    (hser : ∀ x : ℝ, HasSum
      (fun k : ℤ => fourierCoeffOn two_pi_pos g k * cexp ((k : ℂ) * (x : ℂ) * I)) (g x)) :
    (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, g (2 * π * (j : ℝ) / N)
      = ∑' m : ℤ, fourierCoeffOn two_pi_pos g (m * N) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  -- each sample series, scaled by N⁻¹
  have hfs : ∀ j ∈ Finset.range N, HasSum
      (fun k : ℤ => (N : ℂ)⁻¹ *
        (fourierCoeffOn two_pi_pos g k * cexp ((k : ℂ) * ((2 * π * (j : ℝ) / N : ℝ) : ℂ) * I)))
      ((N : ℂ)⁻¹ * g (2 * π * (j : ℝ) / N)) := by
    intro j _
    exact HasSum.mul_left _ (hser (2 * π * (j : ℝ) / N))
  -- swap the finite sample sum with the (infinite) Fourier series
  have hswap : HasSum
      (fun k : ℤ => ∑ j ∈ Finset.range N, (N : ℂ)⁻¹ *
        (fourierCoeffOn two_pi_pos g k * cexp ((k : ℂ) * ((2 * π * (j : ℝ) / N : ℝ) : ℂ) * I)))
      (∑ j ∈ Finset.range N, (N : ℂ)⁻¹ * g (2 * π * (j : ℝ) / N)) :=
    hasSum_sum fun j hj => hfs j hj
  -- pointwise simplify the swapped summand to the divisibility indicator
  have hsimp : (fun k : ℤ => ∑ j ∈ Finset.range N, (N : ℂ)⁻¹ *
        (fourierCoeffOn two_pi_pos g k * cexp ((k : ℂ) * ((2 * π * (j : ℝ) / N : ℝ) : ℂ) * I)))
      = (fun k : ℤ => if (N : ℤ) ∣ k then fourierCoeffOn two_pi_pos g k else 0) := by
    funext k
    have hpull : ∑ j ∈ Finset.range N, (N : ℂ)⁻¹ *
        (fourierCoeffOn two_pi_pos g k * cexp ((k : ℂ) * ((2 * π * (j : ℝ) / N : ℝ) : ℂ) * I))
        = (N : ℂ)⁻¹ * fourierCoeffOn two_pi_pos g k *
          ∑ j ∈ Finset.range N, cexp ((k : ℂ) * ((2 * π * (j : ℝ) / N : ℝ) : ℂ) * I) := by
      have hterm : ∀ j : ℕ, (N : ℂ)⁻¹ *
          (fourierCoeffOn two_pi_pos g k * cexp ((k : ℂ) * ((2 * π * (j : ℝ) / N : ℝ) : ℂ) * I))
          = ((N : ℂ)⁻¹ * fourierCoeffOn two_pi_pos g k) *
            cexp ((k : ℂ) * ((2 * π * (j : ℝ) / N : ℝ) : ℂ) * I) := by
        intro j; ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.range N, cexp ((k : ℂ) * ((2 * π * (j : ℝ) / N : ℝ) : ℂ) * I)
        = ∑ j ∈ Finset.range N, cexp ((k : ℂ) * (2 * π : ℂ) * (j : ℂ) * I / (N : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring_nf
    rw [hpull, hgeom, sum_range_cexp_sample hN]
    by_cases hk : (N : ℤ) ∣ k
    · simp [hk]
      field_simp
    · simp [hk]
  rw [hsimp] at hswap
  have hR : ∑ j ∈ Finset.range N, (N : ℂ)⁻¹ * g (2 * π * (j : ℝ) / N)
      = (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, g (2 * π * (j : ℝ) / N) := by
    rw [← Finset.mul_sum]
  rw [hR] at hswap
  have htsum : ∑' k : ℤ, (if (N : ℤ) ∣ k then fourierCoeffOn two_pi_pos g k else 0)
      = (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, g (2 * π * (j : ℝ) / N) :=
    hswap.tsum_eq
  rw [tsum_ite_dvd_eq_tsum_mul _ N hN] at htsum
  exact htsum.symm

end Alias

section ErrorBound

set_option maxHeartbeats 1600000 in
-- reason: the ℤ-splitting tsum rewrites (`tsum_of_nat_of_neg_add_one` with the
-- ite/natAbs summand) and the final `field_simp`/`ring` finish exceed the
-- 200000-heartbeat default (measured: deterministic whnf timeout at default).
/-- **Aliasing error bound**: for a `2π`-periodic `g` whose Fourier series converges
pointwise to `g` and whose Fourier coefficients decay as `‖ĝ k‖ ≤ M·exp(-|k|·α)`, the
`N`-point trapezoidal sum approximates the mean `ĝ 0` with error at most
`2·M·exp(-N·α)/(1 - exp(-N·α))`. NO RH CLAIM: pure Fourier machinery. -/
theorem norm_trapz_sub_fourierCoeffOn_zero_le (g : ℝ → ℂ) (N : ℕ) (hN : 1 ≤ N)
    (M α : ℝ) (hM : 0 ≤ M) (hα : 0 < α)
    (hdec : ∀ k : ℤ, ‖fourierCoeffOn two_pi_pos g k‖
        ≤ M * Real.exp (-((k.natAbs : ℝ)) * α))
    (hser : ∀ x : ℝ, HasSum
      (fun k : ℤ => fourierCoeffOn two_pi_pos g k * cexp ((k : ℂ) * (x : ℂ) * I)) (g x)) :
    ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, g (2 * π * (j : ℝ) / N)
        - fourierCoeffOn two_pi_pos g 0‖
      ≤ 2 * M * Real.exp (-((N : ℝ) * α)) / (1 - Real.exp (-((N : ℝ) * α))) := by
  have hN0 : 0 < N := by omega
  set β : ℝ := (N : ℝ) * α with hβdef
  set Q : ℝ := Real.exp (-β) with hQdef
  have hβ : 0 < β := by rw [hβdef]; exact mul_pos (Nat.cast_pos.mpr hN0) hα
  have hQ0 : 0 < Q := by rw [hQdef]; exact Real.exp_pos _
  have hQ1 : Q < 1 := by rw [hQdef]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1Q : (1 : ℝ) - Q ≠ 0 := by linarith
  -- geometric summability
  have hsumQ : Summable fun n : ℕ => Q ^ n := summable_geometric_of_lt_one hQ0.le hQ1
  have hmaj_nat : Summable fun n : ℕ => M * Q ^ n := hsumQ.mul_left M
  have hmaj_neg : Summable fun n : ℕ => M * Q * Q ^ n := hsumQ.mul_left (M * Q)
  -- integer majorant summability
  have hmaj : Summable fun m : ℤ => M * Real.exp (-((m.natAbs : ℝ)) * β) := by
    refine Summable.of_nat_of_neg_add_one ?pos ?neg
    · have hfeq : (fun n : ℕ => M * Real.exp (-(((n : ℤ).natAbs : ℝ)) * β))
        = fun n => M * Q ^ n := by
        funext n
        have hna : ((n : ℤ).natAbs : ℝ) = (n : ℝ) := by rw [Int.natAbs_natCast]
        rw [hna]
        have hexp : Real.exp (-((n : ℝ)) * β) = Q ^ n := by
          rw [hQdef, ← Real.exp_nat_mul]; congr 1; ring_nf
        rw [hexp]
      rw [hfeq]; exact hmaj_nat
    · have hfeq : (fun n : ℕ => M * Real.exp (-(((-(↑n + 1) : ℤ).natAbs : ℝ)) * β))
        = fun n => M * Q * Q ^ n := by
        funext n
        have hna : ((-(↑n + 1) : ℤ).natAbs : ℝ) = (n : ℝ) + 1 := by
          have h2 : (-(↑n + 1) : ℤ).natAbs = n + 1 := by
            rw [Int.natAbs_neg]
            have h3 : (↑n + 1 : ℤ) = ↑(n + 1) := by simp
            rw [h3, Int.natAbs_natCast]
          rw [h2]
          simp
        rw [hna]
        have hexp : Real.exp (-(((n : ℝ) + 1)) * β) = Q ^ (n + 1) := by
          rw [hQdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring_nf
        rw [hexp, pow_succ]; ring_nf
      rw [hfeq]; exact hmaj_neg
  -- bridge: decay majorant at m·N rewrites to the β-form
  have hbridge : ∀ m : ℤ, M * Real.exp (-(((m * N).natAbs : ℝ)) * α)
      = M * Real.exp (-((m.natAbs : ℝ)) * β) := by
    intro m
    have h1 : ((m * N).natAbs : ℝ) = (m.natAbs : ℝ) * (N : ℝ) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
    rw [h1, hβdef]; congr 1; ring_nf
  -- summability of the aliased coefficients
  have hsum_gN : Summable fun m : ℤ => fourierCoeffOn two_pi_pos g (m * N) :=
    Summable.of_norm_bounded hmaj fun m => by
      rw [← hbridge m]; exact hdec (m * N)
  -- pointwise norm bound for the m=0-stripped family
  have hpoint' : ∀ m : ℤ,
      ‖(if m = 0 then (0 : ℂ) else fourierCoeffOn two_pi_pos g (m * N))‖
        ≤ M * Real.exp (-((m.natAbs : ℝ)) * β) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp; linarith
    · rw [if_neg hm, ← hbridge m]; exact hdec (m * N)
  have hsum_norm : Summable
      fun m : ℤ => ‖(if m = 0 then (0 : ℂ) else fourierCoeffOn two_pi_pos g (m * N))‖ :=
    Summable.of_norm_bounded hmaj fun m => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpoint' m
  -- the ite majorant is summable
  have hsum_Maj : Summable
      fun m : ℤ => (if m = 0 then (0 : ℝ) else M * Real.exp (-((m.natAbs : ℝ)) * β)) :=
    Summable.of_norm_bounded hmaj fun m => by
      by_cases hm : m = 0
      · subst hm; simp; linarith
      · rw [if_neg hm]
        exact le_of_eq (Real.norm_of_nonneg (mul_nonneg hM (Real.exp_pos _).le))
  -- pointwise bound against the ite majorant
  have hpoint_ite : ∀ m : ℤ,
      ‖(if m = 0 then (0 : ℂ) else fourierCoeffOn two_pi_pos g (m * N))‖
        ≤ (if m = 0 then (0 : ℝ) else M * Real.exp (-((m.natAbs : ℝ)) * β)) := by
    intro m
    by_cases hm : m = 0
    · rw [if_pos hm, if_pos hm]; simp
    · rw [if_neg hm, if_neg hm, ← hbridge m]; exact hdec (m * N)
  -- aliasing + m=0 extraction
  have halias : (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, g (2 * π * (j : ℝ) / N)
      = ∑' m : ℤ, fourierCoeffOn two_pi_pos g (m * N) :=
    trapz_eq_tsum_fourierCoeffOn g N hN0 hser
  have hextract : ∑' m : ℤ, fourierCoeffOn two_pi_pos g (m * N)
      = fourierCoeffOn two_pi_pos g 0
        + ∑' m : ℤ, (if m = 0 then (0 : ℂ) else fourierCoeffOn two_pi_pos g (m * N)) := by
    have h := Summable.tsum_eq_add_tsum_ite hsum_gN (0 : ℤ)
    simpa using h
  have hkey : (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, g (2 * π * (j : ℝ) / N)
        - fourierCoeffOn two_pi_pos g 0
      = ∑' m : ℤ, (if m = 0 then (0 : ℂ) else fourierCoeffOn two_pi_pos g (m * N)) := by
    rw [halias, hextract]; abel
  -- the geometric tail sum over ℤ
  have geo_sum : ∑' m : ℤ,
      (if m = 0 then (0 : ℝ) else M * Real.exp (-((m.natAbs : ℝ)) * β))
      = 2 * M * Q / (1 - Q) := by
    -- step 1: pointwise rewrite of the summand to the Q-power form
    have hstep1 : ∑' m : ℤ, (if m = 0 then (0 : ℝ)
          else M * Real.exp (-((m.natAbs : ℝ)) * β))
        = ∑' m : ℤ, (if m = 0 then (0 : ℝ) else M * Q ^ m.natAbs) :=
      tsum_congr fun m => by
        by_cases hm : m = 0
        · simp [hm]
        · rw [if_neg hm, if_neg hm]; congr 1
          rw [hQdef, ← Real.exp_nat_mul]; congr 1; ring_nf
    rw [hstep1]
    -- step 2: the two halves as explicit series
    have hhalf1 : ∑' n : ℕ, (if (n : ℤ) = 0 then (0 : ℝ) else M * Q ^ ((n : ℤ).natAbs))
        = ∑' n : ℕ, M * Q ^ n - M := by
      have hext := Summable.tsum_eq_add_tsum_ite hmaj_nat (0 : ℕ)
      have hfeq : (fun n : ℕ => (if n = 0 then (0 : ℝ) else M * Q ^ n))
          = (fun n : ℕ => (if (n : ℤ) = 0 then (0 : ℝ) else M * Q ^ ((n : ℤ).natAbs))) := by
        funext n
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn, Int.natAbs_natCast]
      rw [hfeq] at hext
      have hpow0 : M * Q ^ (0 : ℕ) = M := by simp
      rw [hpow0] at hext
      linarith
    have hhalf2 : ∑' n : ℕ, (if (-(↑n + 1) : ℤ) = 0 then (0 : ℝ)
          else M * Q ^ ((-(↑n + 1) : ℤ).natAbs))
        = M * Q * (1 - Q)⁻¹ := by
      have hfeq : (fun n : ℕ => (if (-(↑n + 1) : ℤ) = 0 then (0 : ℝ)
            else M * Q ^ ((-(↑n + 1) : ℤ).natAbs)))
          = fun n : ℕ => M * Q * Q ^ n := by
        funext n
        have h1 : ((-(↑n + 1) : ℤ).natAbs) = n + 1 := by
          rw [Int.natAbs_neg]
          have h3 : (↑n + 1 : ℤ) = ↑(n + 1) := by simp
          rw [h3, Int.natAbs_natCast]
        have h2 : (-(↑n + 1) : ℤ) ≠ 0 := by
          have hpos : (0 : ℤ) < ↑n + 1 := by positivity
          linarith
        rw [if_neg h2, h1, pow_succ']; ring_nf
      rw [hfeq, tsum_mul_left, tsum_geometric_of_lt_one hQ0.le hQ1]
    -- step 3: assemble via the ℤ-splitting
    have hA : Summable fun n : ℕ =>
        (if (n : ℤ) = 0 then (0 : ℝ) else M * Q ^ ((n : ℤ).natAbs)) := by
      have hfeq : (fun n : ℕ => (if (n : ℤ) = 0 then (0 : ℝ) else M * Q ^ ((n : ℤ).natAbs)))
          = fun n : ℕ => (if n = 0 then (0 : ℝ) else M * Q ^ n) := by
        funext n
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn, Int.natAbs_natCast]
      rw [hfeq]
      refine Summable.of_norm_bounded hmaj_nat fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp; linarith
      · rw [if_neg hn]
        exact le_of_eq (Real.norm_of_nonneg (mul_nonneg hM (pow_nonneg hQ0.le _)))
    have hB : Summable fun n : ℕ =>
        (if (-(↑n + 1) : ℤ) = 0 then (0 : ℝ) else M * Q ^ ((-(↑n + 1) : ℤ).natAbs)) := by
      have hfeq : (fun n : ℕ => (if (-(↑n + 1) : ℤ) = 0 then (0 : ℝ)
            else M * Q ^ ((-(↑n + 1) : ℤ).natAbs)))
          = fun n : ℕ => M * Q * Q ^ n := by
        funext n
        have h1 : ((-(↑n + 1) : ℤ).natAbs) = n + 1 := by
          rw [Int.natAbs_neg]
          have h3 : (↑n + 1 : ℤ) = ↑(n + 1) := by simp
          rw [h3, Int.natAbs_natCast]
        have h2 : (-(↑n + 1) : ℤ) ≠ 0 := by
          have hpos : (0 : ℤ) < ↑n + 1 := by positivity
          linarith
        rw [if_neg h2, h1, pow_succ']; ring_nf
      rw [hfeq]; exact hmaj_neg
    have hsplit := tsum_of_nat_of_neg_add_one
      (f := fun m : ℤ => (if m = 0 then (0 : ℝ) else M * Q ^ m.natAbs)) hA hB
    rw [hhalf1, hhalf2] at hsplit
    -- hsplit : ∑' m, f m = (∑' n, M*Q^n - M) + M*Q*(1-Q)⁻¹
    have hgeomTsum : ∑' n : ℕ, M * Q ^ n = M * (1 - Q)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hQ0.le hQ1]
    rw [hgeomTsum] at hsplit
    -- hsplit : ∑' m, f m = (M*(1-Q)⁻¹ - M) + M*Q*(1-Q)⁻¹
    have hfinal : M * (1 - Q)⁻¹ - M + M * Q * (1 - Q)⁻¹ = 2 * M * Q / (1 - Q) := by
      field_simp
      ring
    rw [hsplit, hfinal]
  calc ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, g (2 * π * (j : ℝ) / N)
        - fourierCoeffOn two_pi_pos g 0‖
      = ‖∑' m : ℤ, (if m = 0 then (0 : ℂ) else fourierCoeffOn two_pi_pos g (m * N))‖ := by
        rw [hkey]
    _ ≤ ∑' m : ℤ, ‖(if m = 0 then (0 : ℂ) else fourierCoeffOn two_pi_pos g (m * N))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℤ, (if m = 0 then (0 : ℝ) else M * Real.exp (-((m.natAbs : ℝ)) * β)) :=
        Summable.tsum_le_tsum hpoint_ite hsum_norm hsum_Maj
    _ = 2 * M * Q / (1 - Q) := geo_sum

end ErrorBound

end TrapzAliasing

#print axioms TrapzAliasing.trapz_eq_tsum_fourierCoeffOn
#print axioms TrapzAliasing.norm_trapz_sub_fourierCoeffOn_zero_le
