import RhAttack.OnlineZeta
import RhAttack.OnlineZetaDiskGeom

open Set Complex Real Filter MeasureTheory
open scoped Topology intervalIntegral

set_option linter.unnecessarySimpa false

namespace OnlineZetaPole

variable {s : ℂ}

/-!
honline Phase 1 increment 3a — the pole representation of `ζ` on `Re s > 1`.

This module proves the classical fractional-part identity, fully explicit and
machine-checked in pinned Mathlib v4.33.1:

    For `1 < Re s`:
        ζ(s) = 1/(s-1) + 1 - s ∫₁^∞ {x} x^{-s-1} dx.

The proof is by blocks: on each block `[n, n+1)` the fractional part is the
linear function `{x} = x - n`, and the elementary identity
`x^{-s} - s (x-n) x^{-s-1} = d/dx [(x-n) x^{-s}]` (valid for every `s ≠ 0`)
sums, over the blocks `n = 1, ..., M-1`, to

    ∑_{1 ≤ n ≤ M} n^{-s} = 1/(s-1) + 1 - M^{1-s}/(s-1) - s ∫_1^M {x} x^{-s-1} dx

(the finite Euler identity, `eulerFiniteIdentity`).  The fractional-part kernel
is absolutely integrable on `(1, ∞)` for `1 < Re s` (`fractKernel_integrableIoi`,
dominated by `x ↦ x^{-(Re s + 1)}`), the partial integrals converge to the
Lebesgue integral over `(1, ∞)` (`fractInt_tendstoIoi`), and the partial sums
converge to `ζ(s)` (absolute convergence of the Dirichlet series, as in
`OnlineZeta`).

Consequences (all explicit):

* `zetaPoleRem_bound`: `‖ζ(s) - 1/(s-1)‖ ≤ 1 + ‖s‖ / Re s` — the "regular
  part" of `ζ` at the pole is explicitly controlled by `‖s‖/Re s`;
* `zeta_nonzero_poleArc`: on the slice `1 < Re s` and `‖s - 1‖ ≤ 1/3` of the
  disk circle (`OnlineZetaDiskGeom`), the pole term dominates:
  `‖ζ(s)‖ ≥ 1/‖s-1‖ - 1 - ‖s‖/Re s ≥ 3 - 7/3 > 0` — the first concrete
  `N2` boundary nonvanishing slice.

NO RH CLAIM: an intermediate explicit representation on the `Re s > 1` arc of
the disk circle. -/

/-! ## 1.  Complex powers of a positive real base -/

/-- `(x : ℂ) ^ r` (fixed `r`) is continuous in `x > 0`. -/
lemma cpowRealBase_contOnIoi (r : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ r) (Ioi (0 : ℝ)) := by
  refine ContinuousOn.cpow ?_ continuousOn_const ?_
  · exact Complex.continuous_ofReal.continuousOn
  · rintro x hx
    simp only [Complex.slitPlane]
    exact Or.inl hx

/-- Derivative of `x ↦ (x : ℂ) ^ r` at `x > 0` (real base, fixed exponent):
    `r x^{r-1}`. -/
lemma hasDerivAt_cpowRealBase {x : ℝ} (hx : 0 < x) (r : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  by_cases hr : r = 0
  · subst r
    have h1 : (fun y : ℝ => (y : ℂ) ^ (0 : ℂ)) = (fun _ : ℝ => (1 : ℂ)) := by
      funext y
      simp [Complex.cpow_zero]
    rw [h1]
    simpa using hasDerivAt_const x (1 : ℂ)
  exact hasDerivAt_ofReal_cpow_const hx.ne' hr

/-! ## 2.  The block identity and the finite Euler identity -/

set_option maxHeartbeats 400000 in -- heavy tsum/pole whnf
/-- **Block integration by parts.** For `0 < n` and `s ≠ 0`:
    `∫_n^{n+1} x^{-s} dx - s ∫_n^{n+1} (x-n) x^{-s-1} dx = (n+1)^{-s}`
    (the derivative of `x ↦ (x - n) x^{-s}` is `x^{-s} - s (x-n) x^{-s-1}`). -/
theorem blockIBP (n : ℕ) (hn : 0 < n) (hs0 : s ≠ 0) :
    (∫ x in (n : ℝ)..(n + 1 : ℝ), (x : ℂ) ^ (-s : ℂ)) -
        s * (∫ x in (n : ℝ)..(n + 1 : ℝ), (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) =
      ((n + 1 : ℕ) : ℂ) ^ (-s : ℂ) := by
  set G := fun x : ℝ => (x - (n : ℝ)) * (x : ℂ) ^ (-s : ℂ) with hGdef
  have hlo : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhab : (n : ℝ) ≤ (n + 1 : ℝ) := by linarith
  have hderiv : ∀ x ∈ uIcc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt G ((x : ℂ) ^ (-s : ℂ) - s * (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    have hxIcc : x ∈ Icc (n : ℝ) (n + 1 : ℝ) := by
      simpa [uIcc_of_le hhab] using hx
    have h1 : (n : ℝ) ≤ x := hxIcc.1
    have h2 : x ≤ (n + 1 : ℝ) := hxIcc.2
    have hx0 : 0 < x := by linarith [h1, hlo]
    have h1s : -s ≠ 0 := by
      by_contra h
      have h2 : s = 0 := by simpa using h
      exact hs0 h2
    have hlin : HasDerivAt (fun y : ℝ => ((y - (n : ℝ)) : ℂ)) (1 : ℂ) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - (n : ℝ)) (1 : ℝ) x :=
        HasDerivAt.sub_const (n : ℝ) (hasDerivAt_id x)
      simpa [Complex.ofReal_sub] using HasDerivAt.ofReal_comp hsub
    have hcpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s : ℂ)) (-s * (x : ℂ) ^ (-s - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx0.ne' h1s
    convert hlin.mul hcpow using 1
    · rfl
    · funext x
      rfl
    · norm_cast
      ring
  have hemb : ContinuousOn (fun x : ℝ => (x : ℂ)) (Icc (n : ℝ) (n + 1 : ℝ)) := by
    have hc : Continuous (fun x : ℝ => (x : ℂ)) := by
      continuity
    exact Continuous.continuousOn hc
  have hemb2 : ContinuousOn (fun x : ℝ => ((x - (n : ℝ)) : ℂ)) (Icc (n : ℝ) (n + 1 : ℝ)) :=
    hemb.sub continuousOn_const
  have hderivCont : ContinuousOn (fun x : ℝ =>
      (x : ℂ) ^ (-s : ℂ) - s * (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1))
      (Icc (n : ℝ) (n + 1 : ℝ)) := by
    apply ContinuousOn.sub
    · exact ContinuousOn.mono (cpowRealBase_contOnIoi (-s : ℂ))
        ((Icc_subset_Ioi_iff (by linarith)).mpr (by nlinarith [hlo]))
    · apply ContinuousOn.mul
      · exact ContinuousOn.const_mul hemb2 (s : ℂ)
      · exact ContinuousOn.mono (cpowRealBase_contOnIoi (-s - 1))
          ((Icc_subset_Ioi_iff (by linarith)).mpr (by nlinarith [hlo]))
  have hint : IntervalIntegrable (fun x : ℝ =>
      (x : ℂ) ^ (-s : ℂ) - s * (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) volume
      (n : ℝ) (n + 1 : ℝ) :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith) hderivCont
  have hGdef : (∫ x in (n : ℝ)..(n + 1 : ℝ), (x : ℂ) ^ (-s : ℂ) -
      s * (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) =
      G (n + 1 : ℝ) - G (n : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
      by
        have hxIcc : x ∈ Icc (n : ℝ) (n + 1 : ℝ) := by
          simpa [uIcc_of_le hhab] using hx
        have h1 : (n : ℝ) ≤ x := hxIcc.1
        have h2 : x ≤ (n + 1 : ℝ) := hxIcc.2
        have hx0 : 0 < x := by linarith [h1, hlo]
        have h1s : -s ≠ 0 := by
          by_contra h
          have h2 : s = 0 := by simpa using h
          exact hs0 h2
        have hlin : HasDerivAt (fun y : ℝ => ((y - (n : ℝ)) : ℂ)) (1 : ℂ) x := by
          have hsub : HasDerivAt (fun y : ℝ => y - (n : ℝ)) (1 : ℝ) x :=
            HasDerivAt.sub_const (n : ℝ) (hasDerivAt_id x)
          simpa [Complex.ofReal_sub] using HasDerivAt.ofReal_comp hsub
        have hcpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s : ℂ))
            (-s * (x : ℂ) ^ (-s - 1)) x :=
          hasDerivAt_ofReal_cpow_const hx0.ne' h1s
        convert hlin.mul hcpow using 1
        · rfl
        · funext x
          rfl
        · norm_cast
          ring) hint
  have hsplit : (∫ x in (n : ℝ)..(n + 1 : ℝ), (x : ℂ) ^ (-s : ℂ) -
      s * (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) =
      (∫ x in (n : ℝ)..(n + 1 : ℝ), (x : ℂ) ^ (-s : ℂ)) -
        (∫ x in (n : ℝ)..(n + 1 : ℝ), s * (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) := by
    have hf : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s : ℂ)) volume
        (n : ℝ) (n + 1 : ℝ) :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith)
        (ContinuousOn.mono (cpowRealBase_contOnIoi (-s : ℂ))
          ((Icc_subset_Ioi_iff (by linarith)).mpr (by nlinarith [hlo])))
    have hcontg : ContinuousOn (fun x : ℝ => (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1))
        (Icc (n : ℝ) (n + 1 : ℝ)) := by
      apply ContinuousOn.mul
      · exact hemb2
      · exact ContinuousOn.mono (cpowRealBase_contOnIoi (-s - 1))
          ((Icc_subset_Ioi_iff (by linarith)).mpr (by nlinarith [hlo]))
    have hg : IntervalIntegrable (fun x : ℝ =>
        s * (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) volume (n : ℝ) (n + 1 : ℝ) := by
      have h1 : IntervalIntegrable (fun x : ℝ =>
          (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) volume (n : ℝ) (n + 1 : ℝ) :=
        ContinuousOn.intervalIntegrable_of_Icc (by linarith) hcontg
      simpa [mul_assoc] using IntervalIntegrable.const_mul h1 s
    exact intervalIntegral.integral_sub hf hg
  have hconst : (∫ x in (n : ℝ)..(n + 1 : ℝ),
      s * (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) =
      s * (∫ x in (n : ℝ)..(n + 1 : ℝ), (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) := by
    have hg : IntervalIntegrable (fun x : ℝ =>
        (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) volume (n : ℝ) (n + 1 : ℝ) := by
      apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      apply ContinuousOn.mul
      · exact hemb2
      · exact ContinuousOn.mono (cpowRealBase_contOnIoi (-s - 1))
          ((Icc_subset_Ioi_iff (by linarith)).mpr (by nlinarith [hlo]))
    convert intervalIntegral.integral_const_mul s (fun x : ℝ =>
        (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) using 1
    congr
    funext x
    norm_cast
    ring
  have hnG : G (n : ℝ) = 0 := by
    dsimp only [G]
    simp
  have hnp1 : G (n + 1 : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-s : ℂ) := by
    dsimp only [G]
    have h1 : ((n + 1 : ℝ) - (n : ℝ)) = (1 : ℝ) := by ring_nf
    have h2 : (((n + 1 : ℝ) - (n : ℝ)) : ℂ) = (1 : ℂ) := by simpa [h1] using one_coe
    rw [h2, one_mul]
    simp [Nat.cast_add, Nat.cast_one]
  rw [← hconst, ← hsplit, hGdef, hnG, hnp1]
  simp

/-- On the block `[n, n+1)` (= `Ico n (n+1)` at the pinned Mathlib), the
    fractional part is the linear function `{x} = x - n` (pointwise). -/
lemma fractOnBlock (n : ℕ) {x : ℝ} (hx : x ∈ Ico (n : ℝ) (n + 1 : ℝ)) :
    Int.fract x = x - (n : ℝ) := by
  have h1 : (n : ℝ) ≤ x := hx.1
  have h2 : x < (n : ℝ) + 1 := hx.2
  have hf : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨h1, by
    simpa [Nat.cast_add, Nat.cast_one] using h2⟩
  have hfr : Int.fract x = x - ⌊x⌋ := rfl
  rw [hfr, hf]
  simpa [Int.cast_natCast]

/-- **Block bridge.** For `0 < n`:
    `∫_n^{n+1} {x} x^{-s-1} dx = ∫_n^{n+1} (x-n) x^{-s-1} dx`. -/
theorem fractBlockInteq (n : ℕ) :
    (∫ x in (n : ℝ)..(n + 1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) =
      (∫ x in (n : ℝ)..(n + 1 : ℝ), (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) := by
  -- Ioc (n,n+1] and Ico (n,n+1) differ by singletons (null for volume).
  have hd1 : Ioc (n : ℝ) (n + 1 : ℝ) \ Ico (n : ℝ) (n + 1 : ℝ) = {(n + 1 : ℝ)} := by
    ext x
    constructor
    · rintro ⟨hxIoc, hxnotIco⟩
      have h1 : (n : ℝ) < x := hxIoc.1
      have h2 : x ≤ (n + 1 : ℝ) := hxIoc.2
      by_contra h
      have h3 : x < (n + 1 : ℝ) := lt_of_le_of_ne h2 (by simpa using h)
      exact hxnotIco ⟨le_of_lt h1, h3⟩
    · rintro rfl
      exact ⟨by norm_num, by norm_num⟩
  have hd2 : Ico (n : ℝ) (n + 1 : ℝ) \ Ioc (n : ℝ) (n + 1 : ℝ) = {(n : ℝ)} := by
    ext x
    constructor
    · rintro ⟨hxIco, hxnotIoc⟩
      have h1 : (n : ℝ) ≤ x := hxIco.1
      have h2 : x < (n + 1 : ℝ) := hxIco.2
      by_contra h
      have h3 : (n : ℝ) < x := lt_of_le_of_ne h1 (Ne.symm h)
      exact hxnotIoc ⟨h3, by linarith [h2]⟩
    · rintro rfl
      exact ⟨by norm_num, by norm_num⟩
  have hae1 : volume (Ioc (n : ℝ) (n + 1 : ℝ) \ Ico (n : ℝ) (n + 1 : ℝ)) = 0 := by
    rw [hd1, measure_singleton]
  have hae2 : volume (Ico (n : ℝ) (n + 1 : ℝ) \ Ioc (n : ℝ) (n + 1 : ℝ)) = 0 := by
    rw [hd2, measure_singleton]
  have hIco : Ioc (n : ℝ) (n + 1 : ℝ) =ᵐ[volume] (Ico (n : ℝ) (n + 1 : ℝ)) :=
    ae_eq_set.mpr ⟨hae1, hae2⟩
  have h1 : (∫ x in (n : ℝ)..(n + 1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) =
      (∫ x in Ioc (n : ℝ) (n + 1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
  have h2 : (∫ x in Ioc (n : ℝ) (n + 1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) =
      (∫ x in Ico (n : ℝ) (n + 1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) :=
    setIntegral_congr_set hIco
  have h3 : (∫ x in Ico (n : ℝ) (n + 1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) =
      (∫ x in Ico (n : ℝ) (n + 1 : ℝ), (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1) ∂volume) :=
    setIntegral_congr_fun measurableSet_Ico (fun x hx => by
      rw [fractOnBlock n hx]; norm_cast)
  have h4 : (∫ x in Ico (n : ℝ) (n + 1 : ℝ), (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1) ∂volume) =
      (∫ x in (n : ℝ)..(n + 1 : ℝ), (x - (n : ℝ)) * (x : ℂ) ^ (-s - 1)) := by
    rw [setIntegral_congr_set hIco.symm, intervalIntegral.integral_of_le (by linarith)]
  rw [h1, h2, h3, h4]

set_option maxHeartbeats 400000 in -- heavy tsum/pole whnf
/-- **The finite Euler identity.** For `2 ≤ M` and `s ≠ 0, s ≠ 1`:
    `∑_{1 ≤ n ≤ M} n^{-s} = 1/(s-1) + 1 - M^{1-s}/(s-1) - s ∫_1^M {x} x^{-s-1} dx`. -/
theorem eulerFiniteIdentity (M : ℕ) (hM : 2 ≤ M) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s : ℂ)) =
        1 / (s - 1) + 1 - ((M : ℂ) ^ (1 - s : ℂ)) / (s - 1) -
        s * (∫ x in (1 : ℝ)..(M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) := by
  -- Step 1: split off the n = 1 term and reindex the tail by n ↦ n + 1.
  have hsplit : (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s : ℂ)) =
      1 + (∑ n ∈ Finset.Icc 1 (M - 1), ((n + 1 : ℕ) : ℂ) ^ (-s : ℂ)) := by
    have h1 : (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s : ℂ)) =
        (∑ n ∈ Finset.Icc 2 M, (n : ℂ) ^ (-s : ℂ)) + 1 := by
      have hunion : Finset.Icc 1 M = ({1} : Finset ℕ) ∪ Finset.Icc 2 M := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro h
          by_cases h1k : k = 1
          · subst k
            exact Or.inl rfl
          have h2 : 2 ≤ k := by
            by_contra hh
            have hk : k < 2 := by simpa using hh
            have h1' : 1 ≤ k := h.1
            have hk1 : k ≤ 1 := by omega
            have h3 : k = 1 := le_antisymm hk1 h1'
            contradiction
          exact Or.inr ⟨h2, h.2⟩
        · intro h
          rcases h with (h | h)
          · subst h
            exact ⟨by norm_num, by omega⟩
          · exact ⟨by omega, h.2⟩
      have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 M) := by
        rw [Finset.disjoint_left]
        intro x hx
        simp at hx
        simp_all [Finset.mem_Icc]
      rw [hunion, Finset.sum_union hdisj]
      have h1 : (∑ n ∈ ({1} : Finset ℕ), (n : ℂ) ^ (-s : ℂ)) = 1 := by
        rw [Finset.sum_singleton, Nat.cast_one, one_cpow]
      rw [h1]
      ring
    have h2 : (∑ n ∈ Finset.Icc 2 M, (n : ℂ) ^ (-s : ℂ)) =
        (∑ n ∈ Finset.Icc 1 (M - 1), ((n + 1 : ℕ) : ℂ) ^ (-s : ℂ)) := by
      have hinj : Set.InjOn (fun n : ℕ => n + 1) (Finset.Icc 1 (M - 1)) := by
        intro x hx y hy hxy
        simpa using hxy
      have himg : (Finset.Icc 1 (M - 1)).image (fun n : ℕ => n + 1) =
          Finset.Icc 2 M := by
        ext k
        simp only [Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨n, hn, rfl⟩
          have h1 : 1 ≤ n := hn.1
          have h2n : n ≤ M - 1 := hn.2
          exact ⟨by omega, by omega⟩
        · intro hk
          have h1 : 2 ≤ k := hk.1
          have h2k : k ≤ M := hk.2
          refine ⟨k - 1, ⟨by omega, by omega⟩, ?_⟩
          exact Nat.sub_add_cancel (by omega : 1 ≤ k)
      calc (∑ n ∈ Finset.Icc 2 M, (n : ℂ) ^ (-s : ℂ))
          = ∑ n ∈ (Finset.Icc 1 (M - 1)).image (fun n : ℕ => n + 1),
              (n : ℂ) ^ (-s : ℂ) := by rw [himg]
        _ = ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ)) : ℂ) ^ (-s : ℂ) := by
          rw [Finset.sum_image hinj]
    rw [h1, h2]
    ring
  -- Step 2: sum the block identities over n = 1, ..., M-1.
  -- (The block integrals are named `let`s: at this Mathlib pin a `have`
  --  type containing `∑ n ∈ s, (∫ ...)` notation loses the `n` binder,
  --  so the sums are kept at statement level instead.)
  let blkI (n : ℕ) : ℂ := (∫ x in (n : ℝ)..(n + 1 : ℝ), (x : ℂ) ^ (-s : ℂ))
  let blkF (n : ℕ) : ℂ := (∫ x in (n : ℝ)..(n + 1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1))
  let blkH (n : ℕ) : ℂ := blkI n - s * blkF n
  have hblocks : (∑ n ∈ Finset.Icc 1 (M - 1), ((n + 1 : ℕ) : ℂ) ^ (-s : ℂ)) =
      (∫ x in (1 : ℝ)..(M : ℝ), (x : ℂ) ^ (-s : ℂ)) -
      s * (∫ x in (1 : ℝ)..(M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) := by
    have h1 : (∑ n ∈ Finset.Icc 1 (M - 1), ((n + 1 : ℕ) : ℂ) ^ (-s : ℂ)) =
        (∑ n ∈ Finset.Ico 1 M, ((n + 1 : ℕ) : ℂ) ^ (-s : ℂ)) := by
      have heq : Finset.Icc 1 (M - 1) = Finset.Ico 1 M := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        constructor
        · intro h
          have h1 : 1 ≤ k := h.1
          have h2 : k ≤ M - 1 := h.2
          exact ⟨h1, by omega⟩
        · intro h
          have h1 : 1 ≤ k := h.1
          have h2 : k < M := h.2
          exact ⟨h1, by omega⟩
      rw [heq]
    rw [h1]
    have h2 : (∑ n ∈ Finset.Ico 1 M, ((n + 1 : ℕ) : ℂ) ^ (-s : ℂ)) =
        (∑ n ∈ Finset.Ico 1 M, blkH n) := by
      apply Finset.sum_congr rfl
      intro n hn
      dsimp only [blkH, blkI, blkF]
      simp only [Finset.mem_Ico] at hn
      have hbr := fractBlockInteq (s := s) n
      have hb := blockIBP (s := s) n (by omega) hs0
      rw [hbr, hb]
    rw [h2]
    have h3 : (∑ n ∈ Finset.Ico 1 M, blkH n) =
        (∑ n ∈ Finset.Ico 1 M, blkI n) - s * (∑ n ∈ Finset.Ico 1 M, blkF n) := by
      dsimp only [blkH]
      rw [Finset.sum_sub_distrib, Finset.mul_sum (Finset.Ico 1 M) blkF s]
    rw [h3]
    have h4 : (∑ n ∈ Finset.Ico 1 M, blkI n) = (∫ x in (1 : ℝ)..(M : ℝ), (x : ℂ) ^ (-s : ℂ)) := by
      dsimp only [blkI]
      have hint : ∀ k ∈ (Set.Ico 1 M : Set ℕ),
          IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s : ℂ)) volume
              (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        intro k hk
        have h1 : 1 ≤ k := Set.mem_Ico.mp hk |>.1
        exact ContinuousOn.intervalIntegrable_of_Icc (by norm_cast; omega)
          (ContinuousOn.mono (cpowRealBase_contOnIoi (-s : ℂ))
            ((Icc_subset_Ioi_iff (by norm_cast; omega)).mpr
              (by exact Nat.cast_pos.mpr (by omega : 0 < k))))
      convert (intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun k : ℕ => (k : ℝ)) (m := 1) (n := M) (by omega) hint) using 1
      · apply Finset.sum_congr rfl
        intro n hn
        rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) from by norm_cast]
      · rw [Nat.cast_one]
    have h5 : (∑ n ∈ Finset.Ico 1 M, blkF n) =
        (∫ x in (1 : ℝ)..(M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) := by
      dsimp only [blkF]
      have hint : ∀ k ∈ (Set.Ico 1 M : Set ℕ), IntervalIntegrable
          (fun x : ℝ => (Int.fract x) * (x : ℂ) ^ (-s - 1)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        intro k hk
        have h1 : 1 ≤ k := Set.mem_Ico.mp hk |>.1
        rw [intervalIntegrable_iff,
            show (uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) : Set ℝ) = Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) by
              rw [uIoc, min_eq_left (by norm_cast; omega), max_eq_right (by norm_cast; omega)]]
        have hemb : ContinuousOn (fun x : ℝ => (x : ℂ)) (Icc (k : ℝ) (k + 1 : ℝ)) :=
          Complex.continuous_ofReal.continuousOn
        have hemb2 : ContinuousOn (fun x : ℝ => ((x - (k : ℝ)) : ℂ))
            (Icc (k : ℝ) (k + 1 : ℝ)) :=
          hemb.sub continuousOn_const
        have hlin : ContinuousOn (fun x : ℝ => (x - (k : ℝ)) * (x : ℂ) ^ (-s - 1))
            (Icc (k : ℝ) (k + 1 : ℝ)) := by
          apply ContinuousOn.mul
          · exact hemb2
          · exact ContinuousOn.mono (cpowRealBase_contOnIoi (-s - 1))
              ((Icc_subset_Ioi_iff (by linarith)).mpr (by
                by_contra hh
                have h2 : (k : ℝ) ≤ 0 := not_lt.mp hh
                have h1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
                linarith [h1', h2]))
        have hIntIcc : IntegrableOn (fun x : ℝ => (x - (k : ℝ)) * (x : ℂ) ^ (-s - 1))
            (Icc (k : ℝ) (k + 1 : ℝ)) :=
          ContinuousOn.integrableOn_Icc hlin
        have hIntIoc : IntegrableOn (fun x : ℝ => (x - (k : ℝ)) * (x : ℂ) ^ (-s - 1))
            (Ioc (k : ℝ) (k + 1 : ℝ)) :=
          hIntIcc.mono_set Ioc_subset_Icc_self
        -- The two integrands differ only at the right endpoint x = k + 1.
        have hae : (fun x : ℝ => (x - (k : ℝ)) * (x : ℂ) ^ (-s - 1)) =ᵐ[
            volume.restrict (Ioc (k : ℝ) (k + 1 : ℝ))]
            (fun x : ℝ => (Int.fract x) * (x : ℂ) ^ (-s - 1)) := by
          rw [aeEq_iff, Measure.restrict_apply (by measurability)]
          have hsub : {x : ℝ | (x - (k : ℝ)) * (x : ℂ) ^ (-s - 1) ≠
              (Int.fract x) * (x : ℂ) ^ (-s - 1)} ∩ Ioc (k : ℝ) (k + 1 : ℝ) ⊆
              {(k + 1 : ℝ)} := by
            rintro x ⟨hneq, hIoc⟩
            by_contra h
            have h1' : (k : ℝ) < x := hIoc.1
            have h2' : x < (k + 1 : ℝ) := by
              by_contra hh
              have h3 : (k + 1 : ℝ) ≤ x := not_lt.mp hh
              exact h (le_antisymm hIoc.2 h3)
            have h4 : (k : ℝ) ≤ x := le_of_lt h1'
            have hf : ⌊x⌋ = (k : ℤ) := by
              simpa [Int.cast_add, Int.cast_one] using
                Int.floor_eq_iff.mpr ⟨h4, h2'⟩
            have hfr : Int.fract x = x - (k : ℤ) := by
              have h0 : Int.fract x = x - ⌊x⌋ := rfl
              rw [h0, hf]
            have heq : (x - (k : ℝ)) * (x : ℂ) ^ (-s - 1) =
                (Int.fract x) * (x : ℂ) ^ (-s - 1) := by
              rw [hfr]
              norm_cast
            exact hneq heq
          exact measure_mono_null hsub (by rw [measure_singleton])
        simpa [Nat.cast_add, Nat.cast_one] using IntegrableOn.congr_fun_ae hIntIoc hae
      convert (intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun k : ℕ => (k : ℝ)) (m := 1) (n := M) (by omega) hint) using 1
      · apply Finset.sum_congr rfl
        intro n hn
        rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) from by norm_cast]
      · rw [Nat.cast_one]
    rw [h4, h5]
  -- Step 3: the antiderivative of x^{-s} on [1, M].
  have hanti : (∫ x in (1 : ℝ)..(M : ℝ), (x : ℂ) ^ (-s : ℂ)) =
      (((M : ℂ) ^ (1 - s : ℂ)) - 1) / (1 - s : ℂ) := by
    have hF : ∀ x ∈ uIcc (1 : ℝ) (M : ℝ), HasDerivAt (fun x : ℝ =>
        (x : ℂ) ^ (1 - s : ℂ) / (1 - s : ℂ)) ((x : ℂ) ^ (-s : ℂ)) x := by
      intro x hx
      have hxIcc : x ∈ Icc (1 : ℝ) (M : ℝ) := by
        simpa [uIcc_of_le (show (1 : ℝ) ≤ (M : ℝ)
            from by exact_mod_cast (by omega : 1 ≤ M))] using hx
      have h1 : (1 : ℝ) ≤ x := hxIcc.1
      have hx0 : 0 < x := by linarith
      have h1s : 1 - s ≠ 0 := by
        intro h
        have h2 : s = 1 := (sub_eq_zero (a := (1 : ℂ)) (b := s)).mp h |>.symm
        exact hs1 h2
      have hd : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s : ℂ))
          ((1 - s : ℂ) * (x : ℂ) ^ (-s : ℂ)) x := by
        convert hasDerivAt_cpowRealBase hx0 (1 - s : ℂ) using 1
        rw [show (1 - s : ℂ) - 1 = (-s : ℂ) from by ring]
      have hd' : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s : ℂ) / (1 - s : ℂ))
          (((1 - s : ℂ) * (x : ℂ) ^ (-s : ℂ)) / (1 - s : ℂ)) x :=
        hd.div_const (1 - s : ℂ)
      convert hd' using 1
      field_simp [h1s]
    have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s : ℂ)) (Icc (1 : ℝ) (M : ℝ)) :=
      ContinuousOn.mono (cpowRealBase_contOnIoi (-s : ℂ))
        ((Icc_subset_Ioi_iff (by exact_mod_cast (by omega : 1 ≤ M))).mpr (by norm_num))
    have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s : ℂ)) volume (1 : ℝ)
        (M : ℝ) :=
      ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast (by omega : 1 ≤ M)) hcont
    have h1 : (∫ x in (1 : ℝ)..(M : ℝ), (x : ℂ) ^ (-s : ℂ)) =
        (fun x : ℝ => (x : ℂ) ^ (1 - s : ℂ) / (1 - s : ℂ)) (M : ℝ) -
        (fun x : ℝ => (x : ℂ) ^ (1 - s : ℂ) / (1 - s : ℂ)) (1 : ℝ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    rw [h1]
    simp only
    rw [show ((M : ℝ) : ℂ) = (M : ℂ) from by norm_cast,
        show ((1 : ℝ) : ℂ) = (1 : ℂ) from by norm_num]
    have h1one : (1 : ℂ) ^ (1 - s : ℂ) / (1 - s : ℂ) = 1 / (1 - s : ℂ) := by
      rw [one_cpow]
    rw [h1one]
    have hsub : ((M : ℂ) ^ (1 - s : ℂ)) / (1 - s : ℂ) - 1 / (1 - s : ℂ) =
        (((M : ℂ) ^ (1 - s : ℂ)) - 1) / (1 - s : ℂ) := by
      field_simp [show (1 - s : ℂ) ≠ 0 from by
        intro h
        have h2 : s = 1 := (sub_eq_zero (a := (1 : ℂ)) (b := s)).mp h |>.symm
        exact hs1 h2]
    rw [hsub]
  -- Step 4: algebra.
  rw [hsplit, hblocks, hanti]
  have hne : (s - 1 : ℂ) ≠ 0 := by
    intro h
    have h2 : s = 1 := (sub_eq_zero (a := s) (b := 1)).mp h
    exact hs1 h2
  have h1s : (1 - s : ℂ) = -(s - 1 : ℂ) := by ring
  have hdiv : (((M : ℂ) ^ (1 - s : ℂ)) - 1) / (1 - s : ℂ) =
      (1 - (M : ℂ) ^ (1 - s : ℂ)) / (s - 1 : ℂ) := by
    have h2 : (((M : ℂ) ^ (1 - s : ℂ)) - 1) / (1 - s : ℂ) =
        (((M : ℂ) ^ (1 - s : ℂ)) - 1) * (1 - s : ℂ)⁻¹ := by
      rw [div_eq_mul_inv]
    have h3 : (1 - (M : ℂ) ^ (1 - s : ℂ)) / (s - 1 : ℂ) =
        (1 - (M : ℂ) ^ (1 - s : ℂ)) * ((s - 1 : ℂ)⁻¹) := by
      rw [div_eq_mul_inv]
    rw [h2, h3]
    have h4 : (1 - s : ℂ)⁻¹ = -((s - 1 : ℂ)⁻¹) := by
      rw [h1s, <- neg_inv]
    rw [h4]
    have h5 : (1 - (M : ℂ) ^ (1 - s : ℂ)) = -(((M : ℂ) ^ (1 - s : ℂ)) - 1) := by ring
    rw [h5]
    ring_nf
  rw [hdiv]
  field_simp [hne]
  ring

/-! ## 3.  The fractional-part kernel on `(1, ∞)` -/

set_option maxHeartbeats 400000 in -- heavy tsum/pole whnf
/-- `{x} x^{-s-1}` is absolutely integrable on `(1, ∞)` for `1 < Re s`. -/
theorem fractKernel_integrableIoi (hs : 1 < s.re) :
    Integrable (fun x : ℝ => (Int.fract x) * (x : ℂ) ^ (-s - 1))
        (volume.restrict (Ioi (1 : ℝ))) := by
  classical
  set f := fun x : ℝ => (Int.fract x) * (x : ℂ) ^ (-s - 1) with hfdef
  have hs1 : 1 < s.re + 1 := by linarith
  have h1 : Integrable (fun x : ℝ => (x : ℝ) ^ (-(s.re + 1) : ℝ))
      (volume.restrict (Ioi (1 : ℝ))) := by
    have h1' : IntegrableOn (fun x : ℝ => (x : ℝ) ^ (-(s.re + 1) : ℝ))
        (Ioi ((1 : ℕ) : ℝ)) volume :=
      OnlineZeta.integrableIoiRpowNeg hs1 (N := 1) (by norm_num)
    simpa [Nat.cast_one] using h1'.integrable
  have h2 : AEStronglyMeasurable (fun x : ℝ => ‖f x‖) (volume.restrict (Ioi (1 : ℝ))) := by
    have hmeas : Measurable (fun x : ℝ => ‖f x‖) := by
      measurability
    exact hmeas.aestronglyMeasurable
  have hU : Ioi (1 : ℝ) ∈ ae (volume.restrict (Ioi (1 : ℝ))) :=
    self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))
  have h3 : ∀ᵐ x ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖(fun x : ℝ => ‖f x‖) x‖ ≤ (x : ℝ) ^ (-(s.re + 1) : ℝ) :=
    Filter.eventually_of_mem hU (fun x hx => by
      have hpos : 0 < x := by linarith [show (1 : ℝ) < x from by simpa using hx]
      have hnorm : ‖f x‖ = (Int.fract x) * (x : ℝ) ^ (-(s.re + 1) : ℝ) := by
        dsimp only [f]
        have h1 : 0 ≤ Int.fract x := Int.fract_nonneg x
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1,
            norm_cpow_eq_rpow_re_of_pos hpos (-s - 1)]
        ring_nf
        simp
      simp only
      have hfr : Int.fract x < 1 := Int.fract_lt_one x
      have hnn : 0 ≤ (x : ℝ) ^ (-(s.re + 1) : ℝ) := rpow_nonneg (le_of_lt hpos) (-(s.re + 1))
      have h1 : (Int.fract x : ℝ) * (x : ℝ) ^ (-(s.re + 1) : ℝ) ≤
          (x : ℝ) ^ (-(s.re + 1) : ℝ) := by
        calc
          (Int.fract x : ℝ) * (x : ℝ) ^ (-(s.re + 1) : ℝ) ≤
              1 * (x : ℝ) ^ (-(s.re + 1) : ℝ) := by
            apply mul_le_mul_of_nonneg_right (le_of_lt hfr)
            exact hnn
          _ = (x : ℝ) ^ (-(s.re + 1) : ℝ) := by ring
      rw [hnorm, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Int.fract_nonneg x) hnn)]
      exact h1)
  have h4 : Integrable (fun x : ℝ => ‖f x‖) (volume.restrict (Ioi (1 : ℝ))) :=
    Integrable.mono' h1 h2 h3
  have haesm : AEStronglyMeasurable f (volume.restrict (Ioi (1 : ℝ))) := by
    have hmeas : Measurable f := by
      measurability
    exact hmeas.aestronglyMeasurable
  exact (integrable_norm_iff haesm).mp h4

/-! ## 4.  The limit `M → ∞` -/

set_option maxHeartbeats 400000 in -- heavy tsum/pole whnf
/-- The partial integrals `∫_1^M {x} x^{-s-1} dx` converge to the Lebesgue
    integral over `(1, ∞)` for `1 < Re s`. -/
theorem fractInt_tendstoIoi (hs : 1 < s.re) :
    Tendsto (fun M : ℕ => (∫ x in (1 : ℝ)..(M : ℝ),
        (Int.fract x) * (x : ℂ) ^ (-s - 1)))
        atTop (𝓝 (∫ x in Ioi (1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume)) := by
  set Q := (∫ x in Ioi (1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) with hQ
  set f := fun x : ℝ => (Int.fract x) * (x : ℂ) ^ (-s - 1) with hfdef
  have hfInt : Integrable f (volume.restrict (Ioi (1 : ℝ))) :=
    fractKernel_integrableIoi hs
  have hfNorm : Integrable (fun x : ℝ => ‖f x‖) (volume.restrict (Ioi (1 : ℝ))) :=
    hfInt.norm
  have htail : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(s.re) : ℝ) / s.re) atTop (𝓝 (0 : ℝ)) := by
    have hσ : 0 < s.re := by linarith
    have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(s.re) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      Tendsto.comp (tendsto_rpow_neg_atTop hσ) (tendsto_natCast_atTop_atTop (R := ℝ))
    have hdiv : Continuous (fun x : ℝ => x / s.re) := by continuity
    have hdivt : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(s.re) : ℝ) / s.re)
        atTop (𝓝 (0 / s.re)) :=
      hdiv.tendsto (x := (0 : ℝ)).comp ht
    have hz : (0 : ℝ) / s.re = 0 := by
      rw [div_eq_mul_inv, zero_mul]
    simpa [hz] using hdivt
  have hbound : ∀ M : ℕ, 1 ≤ M →
      ‖(∫ x in (1 : ℝ)..(M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) - Q‖ ≤
        (M : ℝ) ^ (-(s.re) : ℝ) / s.re := by
    intro M hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : (∫ x in (1 : ℝ)..(M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) =
        (∫ x in Ioc (1 : ℝ) (M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) := by
      rw [intervalIntegral.integral_of_le (by exact_mod_cast hM)]
    rw [h1]
    have hS : Ioi (1 : ℝ) = Ioc (1 : ℝ) (M : ℝ) ∪ Ioi (M : ℝ) := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · intro hx
        by_cases hle : x ≤ (M : ℝ)
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr (not_le.mp hle)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact lt_of_le_of_lt (by exact_mod_cast hM) hx
    have hdisj : Disjoint (Ioc (1 : ℝ) (M : ℝ)) (Ioi (M : ℝ)) := by
      rw [Set.disjoint_iff]
      intro x hx
      simp only [Set.mem_empty_iff_false]
      have h1 : x ≤ (M : ℝ) := Set.mem_Ioc.mp hx.1 |>.2
      have h2 : (M : ℝ) < x := hx.2
      linarith [h1, h2]
    have hIn : IntegrableOn f (Ioi (1 : ℝ)) := hfInt
    have hI1 : IntegrableOn f (Ioc (1 : ℝ) (M : ℝ)) :=
      hIn.mono_set (by
        intro x hx
        exact (Set.mem_Ioc.mp hx).1)
    have hI2 : IntegrableOn f (Ioi (M : ℝ)) :=
      hIn.mono_set (Set.Ioi_subset_Ioi_iff.mpr (by
        exact_mod_cast hM))
    have hdecomp : Q = (∫ x in Ioc (1 : ℝ) (M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) +
        (∫ x in Ioi (M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) := by
      calc
        Q = ∫ x in Ioi (1 : ℝ), f x ∂volume := rfl
        _ = ∫ x in Ioc (1 : ℝ) (M : ℝ) ∪ Ioi (M : ℝ), f x ∂volume := by
          rw [← hS]
        _ = (∫ x in Ioc (1 : ℝ) (M : ℝ), f x ∂volume) +
            (∫ x in Ioi (M : ℝ), f x ∂volume) := by
          exact setIntegral_union hdisj measurableSet_Ioi hI1 hI2
        _ = (∫ x in Ioc (1 : ℝ) (M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) +
            (∫ x in Ioi (M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) := by
          simp [hfdef]
    rw [hdecomp]
    let A := (∫ x in Ioc (1 : ℝ) (M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume)
    let B := (∫ x in Ioi (M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume)
    have h1 : ‖A - (A + B)‖ = ‖B‖ := by
      rw [show A - (A + B) = -B from by ring, norm_neg]
    rw [h1]
    have h2 : ‖(∫ x in Ioi (M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume)‖ ≤
        ∫ x in Ioi (M : ℝ), ‖(Int.fract x) * (x : ℂ) ^ (-s - 1)‖ ∂volume := by
      exact norm_integral_le_integral_norm (fun x : ℝ => (Int.fract x) * (x : ℂ) ^ (-s - 1))
    have h3 : ∫ x in Ioi (M : ℝ), ‖(Int.fract x) * (x : ℂ) ^ (-s - 1)‖ ∂volume ≤
        ∫ x in Ioi (M : ℝ), (x : ℝ) ^ (-(s.re + 1) : ℝ) ∂volume := by
      have hIn2 : IntegrableOn (fun x : ℝ => ‖f x‖) (Ioi (1 : ℝ)) := hfNorm
      have h1 : IntegrableOn (fun x : ℝ => ‖f x‖) (Ioi (M : ℝ)) :=
        hIn2.mono_set (Set.Ioi_subset_Ioi_iff.mpr (by exact_mod_cast hM))
      have h2 : IntegrableOn (fun x : ℝ => (x : ℝ) ^ (-(s.re + 1) : ℝ)) (Ioi (M : ℝ)) :=
        OnlineZeta.integrableIoiRpowNeg (by linarith) (N := M) (by omega)
      have h3 : IntegrableOn (fun x : ℝ => ‖(Int.fract x) * (x : ℂ) ^ (-s - 1)‖)
          (Ioi (M : ℝ)) := by
        dsimp only [f] at h1 ⊢
        exact h1
      exact setIntegral_mono_on h3 h2 measurableSet_Ioi (fun x hx => by
        have hpos : 0 < x := by
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          linarith [hM1, show (M : ℝ) < x from by simpa using hx]
        have hnorm : ‖(Int.fract x) * (x : ℂ) ^ (-s - 1)‖ =
            (Int.fract x) * (x : ℝ) ^ (-(s.re + 1) : ℝ) := by
          have h1 : 0 ≤ Int.fract x := Int.fract_nonneg x
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1,
              norm_cpow_eq_rpow_re_of_pos hpos (-s - 1)]
          ring_nf
          simp
        have hfr : Int.fract x < 1 := Int.fract_lt_one x
        have hnn : 0 ≤ (x : ℝ) ^ (-(s.re + 1) : ℝ) := rpow_nonneg (le_of_lt hpos) (-(s.re + 1))
        rw [hnorm]
        calc
          (Int.fract x : ℝ) * (x : ℝ) ^ (-(s.re + 1) : ℝ) ≤
              1 * (x : ℝ) ^ (-(s.re + 1) : ℝ) := by
            apply mul_le_mul_of_nonneg_right (le_of_lt hfr)
            exact hnn
          _ = (x : ℝ) ^ (-(s.re + 1) : ℝ) := by ring)
    have h4 : ∫ x in Ioi (M : ℝ), (x : ℝ) ^ (-(s.re + 1) : ℝ) ∂volume =
        (M : ℝ) ^ (-(s.re) : ℝ) / s.re := by
      have h1 : (∫ x in Ioi (M : ℝ), (x : ℝ) ^ (-(s.re + 1) : ℝ) ∂volume) =
          (M : ℝ) ^ (1 - (s.re + 1)) / ((s.re + 1) - 1) :=
        OnlineZeta.integralIoiRpowNeg (by linarith) (N := M) (by omega)
      have h2 : (M : ℝ) ^ (1 - (s.re + 1)) / ((s.re + 1) - 1) = (M : ℝ) ^ (-(s.re) : ℝ) / s.re := by
        have h3 : 1 - (s.re + 1) = -(s.re) := by ring
        have h4 : (s.re + 1) - 1 = s.re := by ring
        rw [h3, h4]
      rw [h1, h2]
    let B := (∫ x in Ioi (M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume)
    let K (x : ℝ) := ‖(Int.fract x) * (x : ℂ) ^ (-s - 1)‖
    calc
      ‖B‖ ≤ ∫ x in Ioi (M : ℝ), K x ∂volume := h2
      _ ≤ ∫ x in Ioi (M : ℝ), (x : ℝ) ^ (-(s.re + 1) : ℝ) ∂volume := h3
      _ = (M : ℝ) ^ (-(s.re) : ℝ) / s.re := h4
  refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
  have h1 : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dist ((n : ℝ) ^ (-(s.re) : ℝ) / s.re) 0 < ε :=
    Metric.tendsto_atTop.mp htail
  obtain ⟨M0, hM0⟩ := h1 ε hε
  refine ⟨max 1 M0, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ max 1 M0 := le_max_left _ _
    omega
  have hM2 : ‖(∫ x in (1 : ℝ)..(M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) - Q‖ ≤
      (M : ℝ) ^ (-(s.re) : ℝ) / s.re := hbound M hM1
  have hM3 : (M : ℝ) ^ (-(s.re) : ℝ) / s.re < ε := by
    have hd := hM0 M (by
      have h1 : M0 ≤ max 1 M0 := le_max_right _ _
      omega)
    have hMpos : 0 < (M : ℝ) := by
      have h1 : 1 ≤ M := by
        have h0 : 1 ≤ max 1 M0 := le_max_left _ _
        omega
      exact_mod_cast (by omega)
    have hnonneg : 0 ≤ (M : ℝ) ^ (-(s.re) : ℝ) / s.re := by
      apply div_nonneg (rpow_nonneg (le_of_lt hMpos) (-(s.re) : ℝ)) (by linarith)
    simpa [Real.dist_eq, sub_zero,
        abs_of_nonneg (rpow_nonneg (le_of_lt hMpos) (-(s.re) : ℝ)),
        abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hs))] using hd
  have hM5 : dist ((∫ x in (1 : ℝ)..(M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)))
      (∫ x in Ioi (1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) =
      ‖(∫ x in (1 : ℝ)..(M : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) -
        (∫ x in Ioi (1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume)‖ := by
    rw [Complex.dist_eq]
  rw [hM5]
  have hQd : Q = (∫ x in Ioi (1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) := hQ
  rw [hQd] at hM2
  linarith [hM2, hM3]

/-! ## 5.  The pole representation and its consequences -/

set_option maxHeartbeats 400000 in -- heavy tsum/pole whnf
/-- **The pole representation.** For `1 < Re s`:
    `ζ(s) = 1/(s-1) + 1 - s ∫₁^∞ {x} x^{-s-1} dx`. -/
theorem zetaPoleRep (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + 1 - s * (∫ x in Ioi (1 : ℝ),
        (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) := by
  have hs0 : s ≠ 0 := by
    by_contra h
    subst s
    norm_num at hs
  have hs1 : s ≠ 1 := by
    by_contra h
    subst s
    norm_num at hs
  set Q := (∫ x in Ioi (1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) with hQ
  set f := fun (n : ℕ) => (n : ℂ) ^ (-s : ℂ) with hfdef
  -- summability: ‖f n‖ = n^{-Re s} and ∑ n^{-Re s} < ∞ (Re s > 1)
  have hnorm : (fun n : ℕ => ‖f n‖) = (fun n : ℕ => (n : ℝ) ^ (-(s.re) : ℝ)) := by
    funext n
    by_cases hn : n = 0
    · subst n
      have h1 : (f 0 : ℂ) = 0 := by
        dsimp only [f]
        rw [Nat.cast_zero, show (0 : ℂ) ^ (-s : ℂ) = 0 from by
          simp [Complex.cpow_neg, Complex.zero_cpow, hs0]]
      rw [h1, norm_zero]
      have h2 : (0 : ℝ) ^ (-(s.re) : ℝ) = 0 :=
        zero_rpow (show (-(s.re) : ℝ) ≠ 0 by
          by_contra h
          have h1 : s.re = 0 := by simpa using h
          have h2 : (1 : ℝ) < 0 := by simpa [h1] using hs
          linarith)
      rw [Nat.cast_zero, h2]
    · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      calc ‖f n‖
          = ‖(n : ℂ) ^ (-s : ℂ)‖ := by rw [hfdef]
        _ = (n : ℝ) ^ (-(s.re) : ℝ) := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) from by norm_cast]
          rw [norm_cpow_eq_rpow_re_of_pos hpos (-s : ℂ)]
          simp only [Complex.neg_re]
  have hsummNorm : Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re) : ℝ)) := by
    set σ := s.re with hσdef
    have hσ1 : 1 < σ := hs
    have hσ0 : 0 < σ := by linarith
    have hanti : AntitoneOn (fun x => x ^ (-σ : ℝ)) (Ici ((1 : ℕ) : ℝ)) := by
      simpa [Nat.cast_one] using OnlineZeta.rpowNegAntitone hσ0
    have hint := OnlineZeta.integrableIoiRpowNeg hσ1 (N := 1) (by norm_num)
    have hnn : ∀ t ∈ Ioi ((1 : ℕ) : ℝ), 0 ≤ t ^ (-σ : ℝ) :=
      fun t ht => rpow_nonneg (by
        have ht1 : (1 : ℝ) < t := by simpa using ht
        linarith) (-σ)
    exact AntitoneOn.summable_of_integrableOn_Ioi (N := 1) hanti hint hnn
  have hsumm : Summable f := by
    have h1 : Summable (fun n : ℕ => ‖f n‖) := by
      rw [hnorm]
      exact hsummNorm
    exact summable_norm_iff.mp h1
  have htsum : riemannZeta s = tsum (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) :=
    zeta_eq_tsum_one_div_nat_cpow hs
  have heq : f = (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) := by
    funext n
    by_cases hn : n = 0
    · subst n
      have h1 : (f 0 : ℂ) = 0 := by
        dsimp only [f]
        rw [Nat.cast_zero, show (0 : ℂ) ^ (-s : ℂ) = 0 from by
          simp [Complex.cpow_neg, Complex.zero_cpow, hs0]]
      have h2 : ((1 : ℂ) / (0 : ℂ) ^ s : ℂ) = 0 := by
        rw [show (0 : ℂ) ^ s = 0 from by simp [Complex.zero_cpow hs0], div_zero]
      rw [h1, Nat.cast_zero, h2]
    · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      calc (f n : ℂ)
          = (n : ℂ) ^ (-s : ℂ) := by rw [hfdef]
        _ = ((n : ℂ) ^ s)⁻¹ := by rw [Complex.cpow_neg (n : ℂ) s]
        _ = (1 : ℂ) / (n : ℂ) ^ s := by
          have hne : (n : ℂ) ^ s ≠ 0 := by
            by_contra h
            have hnorm0 : ‖(n : ℂ) ^ s‖ = 0 := by rw [h, norm_zero]
            rw [show (n : ℂ) = ((n : ℝ) : ℂ) from by norm_cast] at hnorm0
            rw [norm_cpow_eq_rpow_re_of_pos hpos s] at hnorm0
            have h2 : (0 : ℝ) < (n : ℝ) ^ s.re := rpow_pos_of_pos hpos s.re
            linarith [h2, hnorm0]
          field_simp [hne]
  have htendP0 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, f n) atTop (𝓝 (tsum f)) := by
    have h1 : Summable (fun n : ℕ => ‖f n‖) := by
      rw [hnorm]
      exact hsummNorm
    exact (hasSum_iff_tendsto_nat_of_summable_norm h1).mp hsumm.hasSum
  have htendP : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), f n) atTop
      (𝓝 (tsum f)) := by
    have h1 : (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), f n) =
        (fun K : ℕ => ∑ n ∈ Finset.range K, f n) ∘ (fun M : ℕ => M + 1) := by
      funext M
      rfl
    rw [h1]
    exact htendP0.comp (tendsto_add_atTop_nat 1)
  have htendQ : Tendsto (fun M : ℕ => (∫ x in (1 : ℝ)..(M : ℝ),
      (Int.fract x) * (x : ℂ) ^ (-s - 1))) atTop (𝓝 Q) := by
    simpa [hQ] using fractInt_tendstoIoi hs
  -- The sequence `M ↦ 1/(s-1) + 1 - (M+1)^{1-s}/(s-1) - s ∫_1^{M+1} {x} x^{-s-1} dx`
  -- converges to `1/(s-1) + 1 - s Q`.
  have htendR : Tendsto (fun M : ℕ => 1 / (s - 1) + 1 - ((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ) /
      (s - 1) - s * (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ),
      (Int.fract x) * (x : ℂ) ^ (-s - 1)))
      atTop (𝓝 (1 / (s - 1) + 1 - s * Q)) := by
    have h1 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
      have htR : Tendsto (fun M : ℕ => ((M : ℕ) + 1 : ℝ) ^ (1 - s.re)) atTop (𝓝 (0 : ℝ)) := by
        have h1 : (fun M : ℕ => ((M : ℕ) + 1 : ℝ) ^ (1 - s.re)) =
            (fun M : ℕ => ((M : ℕ) + 1 : ℝ) ^ (-(s.re - 1) : ℝ)) := by
          funext M
          rw [show (1 - s.re : ℝ) = (-(s.re - 1) : ℝ) from by ring]
        rw [h1]
        have h2 : Tendsto (fun x : ℝ => (x : ℝ) ^ (-(s.re - 1) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_rpow_neg_atTop (show 0 < (s.re - 1 : ℝ) by linarith)
        have h3 : (fun M : ℕ => (((M : ℕ) + 1 : ℝ)) ^ (-(s.re - 1) : ℝ)) =
            (fun x : ℝ => (x : ℝ) ^ (-(s.re - 1) : ℝ)) ∘ (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) := by
          funext M
          simp [Function.comp_apply]
        rw [h3]
        exact h2.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      have h1' : ∀ ε' > 0, ∃ M, ∀ m ≥ M, dist (((m : ℕ) + 1 : ℝ) ^ (1 - s.re)) 0 < ε' :=
        Metric.tendsto_atTop.mp htR
      obtain ⟨M0, hM0⟩ := h1' ε hε
      refine ⟨M0, fun M hM => ?_⟩
      have hnorm : ‖((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ)‖ = ((M + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
        have hcast : ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
        rw [hcast]
        exact norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr M.succ_pos) (1 - s : ℂ)
      have hcastR : ((M + 1 : ℕ) : ℝ) = (↑M + 1 : ℝ) := by norm_cast
      have hlt : ‖((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ)‖ < ε := by
        rw [hnorm, hcastR]
        have hnonneg : 0 ≤ (↑M + 1 : ℝ) ^ (1 - s.re) :=
          rpow_nonneg (by positivity) (1 - s.re)
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hM0 M hM
      simpa [sub_zero] using hlt
    have h2 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ) / (s - 1))
        atTop (𝓝 (0 / (s - 1) : ℂ)) := h1.div_const (s - 1)
    have h3 : Tendsto (fun M : ℕ => (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ),
        (Int.fract x) * (x : ℂ) ^ (-s - 1))) atTop (𝓝 Q) :=
      htendQ.comp (tendsto_add_atTop_nat 1)
    have h5 : Continuous (fun p : ℂ × ℂ => 1 / (s - 1) + 1 - p.1 - s * p.2) := by
      have hA : Continuous (fun p : ℂ × ℂ => (1 / (s - 1) + 1 : ℂ) - p.1) :=
        (continuous_const.add continuous_const).sub continuous_fst
      have hB : Continuous (fun p : ℂ × ℂ => (s : ℂ) * p.2) :=
        continuous_const.mul continuous_snd
      exact hA.sub hB
    let h6p : ℂ × ℂ := (0, Q)
    have h6 : Tendsto (fun M : ℕ => (((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ) / (s - 1),
        (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1))))
        atTop (𝓝 h6p) := by
      have hp : (0 / (s - 1) : ℂ) = 0 := by
        rw [div_eq_mul_inv, zero_mul]
      simpa [hp] using h2.prodMk_nhds h3
    have h7 : Tendsto (fun M : ℕ => 1 / (s - 1) + 1 - ((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ) /
        (s - 1) - s * (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ),
        (Int.fract x) * (x : ℂ) ^ (-s - 1)))
        atTop (𝓝 (1 / (s - 1) + 1 - s * Q)) := by
      have ht' := h5.tendsto (x := h6p)
      have ht : Tendsto (fun p : ℂ × ℂ => 1 / (s - 1) + 1 - p.1 - s * p.2) (𝓝 h6p)
          (𝓝 (1 / (s - 1) + 1 - s * Q)) := by
        simpa [h6p, show (1 / (s - 1) + 1 : ℂ) - (0 : ℂ) - s * Q =
              1 / (s - 1) + 1 - s * Q from by ring] using ht'
      have hcomp : Tendsto ((fun p : ℂ × ℂ => 1 / (s - 1) + 1 - p.1 - s * p.2) ∘
          (fun M : ℕ => (((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ) / (s - 1),
          (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)))))
          atTop (𝓝 (1 / (s - 1) + 1 - s * Q)) := ht.comp h6
      exact hcomp
    have h8 : (1 / (s - 1) + 1 - (0 / (s - 1) : ℂ) - s * Q : ℂ) =
        1 / (s - 1) + 1 - s * Q := by
      have hsp1 : s - 1 ≠ 0 := by
        intro h
        have h2 : s = 1 := (sub_eq_zero (a := s) (b := 1)).mp h
        exact hs1 h2
      field_simp [hsp1]
      ring_nf
    simpa [h8] using h7
  -- The same sequence converges to ζ(s) (finite identity + limits of partial sums).
  have hfin : ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Finset.range (M + 2), f n) =
        1 / (s - 1) + 1 - ((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ) / (s - 1) -
        s * (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1)) := by
    intro M hM
    have h1 : (∑ n ∈ Finset.range (M + 2), f n) =
        (∑ n ∈ Finset.Icc 1 (M + 1), (n : ℂ) ^ (-s : ℂ)) := by
      have hsub : Finset.Icc 1 (M + 1) ⊆ Finset.range (M + 2) := by
        intro n hn
        simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢
        omega
      have hdiff : (Finset.range (M + 2)) \ Finset.Icc 1 (M + 1) = {0} := by
        ext n
        simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro h
          by_contra hz
          have h0 : n ≤ 0 := by
            by_contra hh
            have h1 : 0 < n := by omega
            have h2 : 1 ≤ n := by omega
            have h3 : n ≤ M + 1 := by omega
            exact h.2 ⟨h2, h3⟩
          have hn0 : n = 0 := le_antisymm h0 (Nat.zero_le n)
          simp only [hn0] at h
          omega
        · intro h
          rw [h]
          simp
      have heq : ∑ n ∈ (Finset.range (M + 2)) \ Finset.Icc 1 (M + 1), f n +
          ∑ n ∈ Finset.Icc 1 (M + 1), f n = ∑ n ∈ Finset.range (M + 2), f n :=
        Finset.sum_sdiff hsub
      rw [hdiff, Finset.sum_singleton, show f 0 = 0 from by
        dsimp only [f]
        rw [Nat.cast_zero, show (0 : ℂ) ^ (-s : ℂ) = 0 from by
          simp [Complex.cpow_neg, Complex.zero_cpow, hs0]]] at heq
      simpa [Nat.cast_zero, zero_add] using heq.symm
    have h2 := eulerFiniteIdentity (M + 1) (by omega) hs0 hs1
    rw [h1]
    exact h2
  have htendP2 : Tendsto (fun M : ℕ => 1 / (s - 1) + 1 - ((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ) /
      (s - 1) - s * (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ),
      (Int.fract x) * (x : ℂ) ^ (-s - 1))) atTop (𝓝 (riemannZeta s)) := by
    have h1 : (fun K : ℕ => ∑ n ∈ Finset.range (K + 1), f n) ∘ (fun M : ℕ => M + 1) =ᶠ[atTop]
        (fun M : ℕ => 1 / (s - 1) + 1 - ((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ) /
          (s - 1) - s * (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ),
          (Int.fract x) * (x : ℂ) ^ (-s - 1))) := by
      apply eventually_atTop.mpr
      use 1
      intro M hM
      simpa [show (M + 1 : ℕ) + 1 = M + 2 from by omega] using hfin M hM
    have h2 : tsum f = riemannZeta s := by
      have h3 : tsum f = tsum (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) := by
        rw [heq]
      rw [h3]
      exact htsum.symm
    simpa [h2] using (htendP.comp (tendsto_add_atTop_nat 1)).congr' h1
  -- Uniqueness of the limit.
  have huniq : 1 / (s - 1) + 1 - s * Q = riemannZeta s := by
    by_contra hne
    set A := (1 / (s - 1) + 1 - s * Q : ℂ) with hAdef
    set F := fun M : ℕ => 1 / (s - 1) + 1 - ((M + 1 : ℕ) : ℂ) ^ (1 - s : ℂ) / (s - 1) -
        s * (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1))
      with hFdef
    have hFA : Tendsto F atTop (𝓝 A) := by
      simpa [hAdef] using htendR
    have hFB : Tendsto F atTop (𝓝 (riemannZeta s)) := by
      simpa [hFdef] using htendP2
    have hd : 0 < dist A (riemannZeta s) := by
      apply dist_pos.2
      intro heq
      have h1 : A = riemannZeta s := heq
      exact hne (by simpa [hAdef] using h1)
    have hN : ∃ N, dist (F N) A < dist A (riemannZeta s) / 2 ∧
        dist (F N) (riemannZeta s) < dist A (riemannZeta s) / 2 := by
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hFA (dist A (riemannZeta s) / 2) (by
        apply half_pos
        exact hd)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hFB (dist A (riemannZeta s) / 2) (by
        apply half_pos
        exact hd)
      refine ⟨max N1 N2, ?_, ?_⟩
      · exact hN1 (max N1 N2) (le_max_left _ _)
      · exact hN2 (max N1 N2) (le_max_right _ _)
    obtain ⟨N, hNA, hNB⟩ := hN
    have htri : dist A (riemannZeta s) ≤ dist A (F N) + dist (F N) (riemannZeta s) :=
      dist_triangle A (F N) (riemannZeta s)
    have hcomm : dist A (F N) = dist (F N) A := dist_comm A (F N)
    have hlt : dist A (riemannZeta s) < dist A (riemannZeta s) / 2 +
        dist A (riemannZeta s) / 2 := by
      calc
        dist A (riemannZeta s) ≤ dist A (F N) + dist (F N) (riemannZeta s) := htri
        _ = dist (F N) A + dist (F N) (riemannZeta s) := by rw [hcomm]
        _ < dist A (riemannZeta s) / 2 + dist A (riemannZeta s) / 2 :=
          add_lt_add hNA hNB
    have heq : dist A (riemannZeta s) / 2 + dist A (riemannZeta s) / 2 =
        dist A (riemannZeta s) := by ring
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  simpa [hQ] using huniq.symm

/-! ## 6.  Explicit remainder bound and the first circle-arc nonvanishing -/

set_option maxHeartbeats 400000 in -- heavy tsum/pole whnf
/-- **Explicit remainder bound.** For `1 < Re s`:
    `‖ζ(s) - 1/(s-1)‖ ≤ 1 + ‖s‖ / Re s`. -/
theorem zetaPoleRem_bound (hs : 1 < s.re) :
    ‖riemannZeta s - 1 / (s - 1)‖ ≤ 1 + ‖s‖ / s.re := by
  have hs0 : s ≠ 0 := by
    by_contra h
    subst s
    norm_num at hs
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs
  have hs0re : 0 < s.re := by linarith
  have hsp1 : s - 1 ≠ 0 := by
    intro h
    have h2 : s = 1 := (sub_eq_zero (a := s) (b := 1)).mp h
    exact hs1 h2
  have hrep : riemannZeta s - 1 / (s - 1) =
      1 - s * (∫ x in Ioi (1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) := by
    rw [zetaPoleRep hs]
    ring_nf
  rw [hrep]
  set Q := (∫ x in Ioi (1 : ℝ), (Int.fract x) * (x : ℂ) ^ (-s - 1) ∂volume) with hQ
  set f := fun x : ℝ => (Int.fract x) * (x : ℂ) ^ (-s - 1) with hfdef
  have hfInt : Integrable f (volume.restrict (Ioi (1 : ℝ))) :=
    fractKernel_integrableIoi hs
  have h1 : ‖(1 : ℂ) - s * Q‖ ≤ 1 + ‖s * Q‖ := by
    calc
      ‖(1 : ℂ) - s * Q‖ = ‖(1 : ℂ) + (-(s * Q))‖ := by
        rw [show (1 : ℂ) - s * Q = (1 : ℂ) + (-(s * Q)) from by ring]
      _ ≤ ‖(1 : ℂ)‖ + ‖-(s * Q)‖ := norm_add_le (1 : ℂ) (-(s * Q))
      _ = 1 + ‖s * Q‖ := by
        rw [norm_one, norm_neg]
  have h2 : ‖s * Q‖ = ‖s‖ * ‖Q‖ := by rw [norm_mul]
  have h3 : ‖Q‖ ≤ ∫ x in Ioi (1 : ℝ), ‖f x‖ ∂volume := by
    have h4 : Q = ∫ x in Ioi (1 : ℝ), f x ∂volume := by
      dsimp only [f, Q]
    rw [h4]
    exact norm_integral_le_integral_norm f
  have h5 : ∫ x in Ioi (1 : ℝ), ‖f x‖ ∂volume ≤
      ∫ x in Ioi (1 : ℝ), (x : ℝ) ^ (-(s.re + 1) : ℝ) ∂volume := by
    have h1 : IntegrableOn (fun x : ℝ => ‖f x‖) (Ioi (1 : ℝ)) := hfInt.norm
    have h2 : IntegrableOn (fun x : ℝ => (x : ℝ) ^ (-(s.re + 1) : ℝ)) (Ioi (1 : ℝ)) := by
      simpa [Nat.cast_one] using
        OnlineZeta.integrableIoiRpowNeg (by linarith : 1 < (s.re + 1 : ℝ)) (N := 1) (by norm_num)
    exact setIntegral_mono_on h1 h2 measurableSet_Ioi (fun x hx => by
      have hpos : 0 < x := by linarith [show (1 : ℝ) < x from by simpa using hx]
      have h1 : 0 ≤ Int.fract x := Int.fract_nonneg x
      have h2 : Int.fract x < 1 := Int.fract_lt_one x
      have hnorm : ‖f x‖ = (Int.fract x) * (x : ℝ) ^ (-(s.re + 1) : ℝ) := by
        dsimp only [f]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1,
            norm_cpow_eq_rpow_re_of_pos hpos (-s - 1)]
        ring_nf
        simp
      have hnn : 0 ≤ (x : ℝ) ^ (-(s.re + 1) : ℝ) := rpow_nonneg (le_of_lt hpos) (-(s.re + 1))
      rw [hnorm]
      calc
        (Int.fract x : ℝ) * (x : ℝ) ^ (-(s.re + 1) : ℝ) ≤
            1 * (x : ℝ) ^ (-(s.re + 1) : ℝ) := by
          apply mul_le_mul_of_nonneg_right (le_of_lt h2)
          exact hnn
        _ = (x : ℝ) ^ (-(s.re + 1) : ℝ) := by ring)
  have h6 : ∫ x in Ioi (1 : ℝ), (x : ℝ) ^ (-(s.re + 1) : ℝ) ∂volume = 1 / s.re := by
    have h1 : (∫ x in Ioi (1 : ℝ), (x : ℝ) ^ (-(s.re + 1) : ℝ) ∂volume) =
        (1 : ℝ) ^ (1 - (s.re + 1)) / ((s.re + 1) - 1) := by
      simpa [Nat.cast_one] using
        OnlineZeta.integralIoiRpowNeg (by linarith : 1 < (s.re + 1 : ℝ)) (N := 1) (by norm_num)
    have h2 : (1 : ℝ) ^ (1 - (s.re + 1)) / ((s.re + 1) - 1) = 1 / s.re := by
      have h3 : (1 : ℝ) ^ (1 - (s.re + 1)) = 1 := by
        rw [one_rpow (1 - (s.re + 1))]
      have h4 : (s.re + 1 : ℝ) - 1 = s.re := by ring
      rw [h3, h4]
    rw [h1, h2]
  calc
    ‖(1 : ℂ) - s * Q‖ ≤ 1 + ‖s * Q‖ := h1
    _ = 1 + ‖s‖ * ‖Q‖ := by rw [h2]
    _ ≤ 1 + ‖s‖ * ∫ x in Ioi (1 : ℝ), ‖f x‖ ∂volume := by
      apply add_le_add
      · norm_num
      · apply mul_le_mul_of_nonneg_left
        · exact h3
        · exact norm_nonneg _
    _ ≤ 1 + ‖s‖ * ∫ x in Ioi (1 : ℝ), (x : ℝ) ^ (-(s.re + 1) : ℝ) ∂volume := by
      apply add_le_add
      · norm_num
      · apply mul_le_mul_of_nonneg_left
        · exact h5
        · exact norm_nonneg _
    _ = 1 + ‖s‖ * (1 / s.re) := by rw [h6]
    _ = 1 + ‖s‖ / s.re := by ring

set_option maxHeartbeats 400000 in -- heavy tsum/pole whnf
/-- **First circle-arc nonvanishing.** If `1 < Re s` and `‖s - 1‖ ≤ 1/3`,
    then `ζ(s) ≠ 0` (the pole term dominates the regular part:
    `‖ζ(s)‖ ≥ 1/‖s-1‖ - 1 - ‖s‖/Re s ≥ 3 - 7/3 > 0`). -/
theorem zeta_nonzero_poleArc (hsRe : 1 < s.re) (hsPole : ‖s - 1‖ ≤ 1 / 3) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hsRe
  have hs0re : 0 < s.re := by linarith
  have hsp1 : s - 1 ≠ 0 := by
    intro h
    have h2 : s = 1 := (sub_eq_zero (a := s) (b := 1)).mp h
    exact hs1 h2
  have hrem : ‖riemannZeta s - 1 / (s - 1)‖ ≤ 1 + ‖s‖ / s.re :=
    zetaPoleRem_bound hsRe
  have hspos : 0 < ‖s - 1‖ := by
    by_contra h
    have h1 : ‖s - 1‖ = 0 := by
      have h2 : ‖s - 1‖ ≤ 0 := by
        by_contra hh
        exact h (by linarith [hh])
      have h3 : 0 ≤ ‖s - 1‖ := norm_nonneg _
      linarith
    have h2 : s - 1 = 0 := by
      by_contra h3
      have h4 : 0 < ‖s - 1‖ := norm_pos_iff.mpr h3
      linarith [h1, h4]
    exact hsp1 h2
  have h1inv : 1 / ‖s - 1‖ ≥ 3 := by
    have h1 : (3 : ℝ) * ‖s - 1‖ ≤ 1 := by
      calc (3 : ℝ) * ‖s - 1‖ ≤ 3 * (1 / 3 : ℝ) := by
            apply mul_le_mul_of_nonneg_left hsPole
            norm_num
        _ = 1 := by norm_num
    have h2 : (3 : ℝ) * ‖s - 1‖ * (1 / ‖s - 1‖) = 3 := by
      field_simp [hspos.ne']
    have h3 : (3 : ℝ) * ‖s - 1‖ * (1 / ‖s - 1‖) ≤ 1 * (1 / ‖s - 1‖) := by
      apply mul_le_mul_of_nonneg_right h1
      exact div_nonneg (by norm_num) (le_of_lt hspos)
    have h4 : 1 * (1 / ‖s - 1‖) = 1 / ‖s - 1‖ := by ring
    rw [h4] at h3
    rw [h2] at h3
    linarith
  have h2s : ‖s‖ ≤ 1 + ‖s - 1‖ := by
    calc
      ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le (s - 1) (1 : ℂ)
      _ = 1 + ‖s - 1‖ := by rw [norm_one, add_comm]
  have h3rem : 1 + ‖s‖ / s.re ≤ 7 / 3 := by
    have h4 : ‖s‖ / s.re ≤ (1 + ‖s - 1‖) / s.re := by
      exact div_le_div_of_nonneg_right h2s (le_of_lt hs0re)
    have h5 : (1 + ‖s - 1‖) / s.re ≤ (1 + (1 / 3 : ℝ)) / s.re := by
      exact div_le_div_of_nonneg_right (add_le_add_right hsPole 1) (le_of_lt hs0re)
    have h6 : (1 + (1 / 3 : ℝ)) / s.re ≤ 1 + (1 / 3 : ℝ) := by
      have h1 : 1 ≤ s.re := le_of_lt hsRe
      have h2 : 0 < s.re := hs0re
      rw [div_le_iff₀ h2]
      nlinarith [h1]
    calc
      1 + ‖s‖ / s.re ≤ 1 + (1 + ‖s - 1‖) / s.re := by
        apply add_le_add
        · norm_num
        · exact h4
      _ ≤ 1 + (1 + (1 / 3 : ℝ)) / s.re := by
        apply add_le_add
        · norm_num
        · exact h5
      _ ≤ 1 + (1 + (1 / 3 : ℝ)) := by
        apply add_le_add
        · norm_num
        · exact h6
      _ = 7 / 3 := by norm_num
  have h4 : ‖riemannZeta s‖ ≥ 1 / ‖s - 1‖ - (1 + ‖s‖ / s.re) := by
    have h5 : ‖riemannZeta s‖ = ‖(1 / (s - 1) : ℂ) + (riemannZeta s - 1 / (s - 1))‖ := by
      ring_nf
    rw [h5]
    have h6 : ‖(1 / (s - 1) : ℂ)‖ ≤ ‖(1 / (s - 1) : ℂ) + (riemannZeta s - 1 / (s - 1))‖ +
        ‖riemannZeta s - 1 / (s - 1)‖ := by
      calc
        ‖(1 / (s - 1) : ℂ)‖ =
            ‖((1 / (s - 1) : ℂ) + (riemannZeta s - 1 / (s - 1))) -
                (riemannZeta s - 1 / (s - 1))‖ := by ring_nf
        _ ≤ ‖(1 / (s - 1) + (riemannZeta s - 1 / (s - 1)))‖ +
            ‖riemannZeta s - 1 / (s - 1)‖ := norm_sub_le _ _
    have h7 : ‖(1 / (s - 1) : ℂ)‖ = 1 / ‖s - 1‖ := by
      have h8 : (1 / (s - 1) : ℂ) = (s - 1 : ℂ)⁻¹ := by
        field_simp [hsp1]
      rw [h8, norm_inv (s - 1 : ℂ)]
      ring_nf
    have h8 : ‖riemannZeta s - 1 / (s - 1)‖ ≤ 1 + ‖s‖ / s.re := hrem
    linarith [h6, h7, h8]
  have h5 : 1 / ‖s - 1‖ - (1 + ‖s‖ / s.re) > 0 := by
    calc
      1 / ‖s - 1‖ - (1 + ‖s‖ / s.re) ≥ 3 - (7 / 3 : ℝ) := by
        nlinarith [h1inv, h3rem]
      _ > 0 := by norm_num
  have h6 : 0 < ‖riemannZeta s‖ := by
    linarith [h4, h5]
  intro hz
  have h7 : ‖riemannZeta s‖ = 0 := by
    rw [hz, norm_zero]
  linarith [h6, h7]

end OnlineZetaPole
