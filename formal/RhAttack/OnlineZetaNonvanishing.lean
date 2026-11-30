/-
OnlineZetaNonvanishing: honline project, Phase 1 increment 3b —
the `Re s ≥ 9 / 5` slice of the full-circle `|ζ(s)| ≥ m > 0` program.

STATUS: an EXPLICIT nonvanishing (and quantitative lower bound) theorem for
Mathlib's `riemannZeta` on the half-plane `9 / 5 ≤ Re s`, everything
machine-checked in pinned Mathlib v4.33.1 (read-only infrastructure).

The bound (this module): for `(9 / 5 : ℝ) ≤ s.re`,
    ‖ζ(s)‖ ≥ 18101/170000   (> 0,  ≈ 0.1065).

Argument (all constants explicit, no numerical approximation):
1. Euler tsum representation: `ζ(s) = ∑' n, 1/(n:ℂ)^s`
   (Mathlib `zeta_eq_tsum_one_div_nat_cpow`, `1 < Re s`; the `n = 0`
   term is `1 / (0:ℂ)^s = 0`),
2. split the tsum (Mathlib `Summable.sum_add_tsum_nat_add 12`):
   `ζ(s) = (∑_{i < 12} i^{-s}) + (∑'_{i ≥ 0} (i+12)^{-s})`,
   where the block splits as `0 + 1 + (∑_{i ∈ Ico 2 12} i^{-s})`,
3. finite block, pointwise: `‖∑_{i ∈ Ico 2 12} i^{-s}‖ ≤ ∑_{i ∈ Ico 2 12} i^{-Re s}
   ≤ ∑_{i ∈ Ico 2 12} i^{-9 / 5} ≤ 7097/10000`
   (ten rational constants 29/100, 139/1000, 83/1000, 553/10000, 399/10000,
   302/10000, 238/10000, 192/10000, 159/10000, 134/10000 — each certified by
   exact integer arithmetic: `m^9 * a^5 ≥ b^5` for `m^{-9 / 5} ≤ a/b`),
4. tail, antitone integral test (Mathlib
   `AntitoneOn.tsum_comp_add_le_integral`):
   `∑'_{i ≥ 0} (i+12)^{-Re s} ≤ ∫_{11}^∞ x^{-Re s} dx
   = 11^{1-σ}/(σ-1) ≤ 25/136` (using `11^{4 / 5} ≥ 34 / 5`, i.e. `11^4·5^5 ≥ 34^5`),
5. hence `‖ζ(s) − 1‖ ≤ 7097/10000 + 25/136 = 151899/170000 < 1` and
   `‖ζ(s)‖ ≥ 1 − 151899/170000 = 18101/170000 > 0`.

The constants are conservative (each strictly exceeds the true value with
margin), so the bound is uniform on the whole slice, not just at σ = 9 / 5.

ENGINEERING NOTE: the `n + k` shift lemmas (`summable_nat_add_iff`,
`Summable.comp_injective`, `change`/`isDefEq`) trigger whnf divergence on
the complex-power term `1/(n+k:ℂ)^s` in this toolchain.  All shifted
quantities are therefore kept in the light form: the complex tail is
handled through its pointwise norm (real `rpow`), and real shifts go
through `summable_nat_add_iff` on `rpow` terms (fast) and
`AntitoneOn.tsum_comp_add_le_integral` (fast).

HONESTY: no RH claim.  A pure analytic estimate on the right of the
critical strip; no new axioms, no `sorry`.
-/

import Mathlib

open Set Complex Real Finset Filter MeasureTheory
open scoped Topology

set_option linter.unnecessarySimpa false

namespace OnlineZetaNonvanishing

variable {s : ℂ}

/-! ## 1.  Private helpers -/

/-- For `0 < m`, `0 < a`, `0 < b`: `m^{-9 / 5} ≤ a/b` is certified by the exact
integer inequality `m^9 * a^5 ≥ b^5`. -/
private lemma rpow95_le (m a b : ℕ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (h : m ^ 9 * a ^ 5 ≥ b ^ 5) : (m : ℝ) ^ (-(9 / 5 : ℝ)) ≤ (a : ℝ) / (b : ℝ) := by
  have h1 : (b : ℝ) / (a : ℝ) ≤ (m : ℝ) ^ (9 / 5 : ℝ) := by
    by_contra hnc
    have hlt : (m : ℝ) ^ (9 / 5 : ℝ) < (b : ℝ) / (a : ℝ) := not_le.mp hnc
    have hlt5 : ((m : ℝ) ^ (9 / 5 : ℝ)) ^ 5 < ((b : ℝ) / (a : ℝ)) ^ 5 :=
      pow_lt_pow_left₀ hlt (rpow_nonneg (by positivity : 0 ≤ (m : ℝ)) (9 / 5 : ℝ))
        (by norm_num : (5 : ℕ) ≠ 0)
    have hpow : (m : ℝ) ^ 9 = ((m : ℝ) ^ (9 / 5 : ℝ)) ^ 5 := by
      rw [← Real.rpow_natCast (m : ℝ) 9]
      have hexp : (9 : ℝ) = (9 / 5 : ℝ) * 5 := by norm_num
      apply Eq.trans (congrArg (fun e => (m : ℝ) ^ e) hexp)
      rw [← Real.rpow_natCast ((m : ℝ) ^ (9 / 5 : ℝ)) 5]
      exact Real.rpow_mul (by positivity : 0 ≤ (m : ℝ)) (9 / 5 : ℝ) 5
    rw [← hpow, div_pow] at hlt5
    -- hlt5 : (m:ℝ)^9 < (b:ℝ)^5 / (a:ℝ)^5
    have hcontra : (m : ℝ) ^ 9 * (a : ℝ) ^ 5 < (b : ℝ) ^ 5 := by
      calc
        (m : ℝ) ^ 9 * (a : ℝ) ^ 5 < ((b : ℝ) ^ 5 / (a : ℝ) ^ 5) * (a : ℝ) ^ 5 :=
            mul_lt_mul_of_pos_right hlt5 (by positivity : 0 < (a : ℝ) ^ 5)
        _ = (b : ℝ) ^ 5 := by
          have hnz : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
          field_simp [hnz]
    have hcast : (m : ℝ) ^ 9 * (a : ℝ) ^ 5 ≥ (b : ℝ) ^ 5 := by exact_mod_cast h
    linarith
  calc
    (m : ℝ) ^ (-(9 / 5 : ℝ)) = ((m : ℝ) ^ (9 / 5 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg (by positivity : 0 ≤ (m : ℝ)) (9 / 5 : ℝ)]
    _ ≤ (a : ℝ) / (b : ℝ) := by
      -- Avoid the whnf pathology of `div_le_div_iff₀` on ℝ: bridge through
      -- `inv_le_comm₀`, which reduces the goal to `b / a ≤ m^(9 / 5)` = `h1`.
      have hp1 : 0 < (m : ℝ) ^ (9 / 5 : ℝ) := rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
      have hpa : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
      have hpb : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
      have hdiv : 0 < (a : ℝ) / (b : ℝ) := div_pos hpa hpb
      rw [inv_le_comm₀ hp1 hdiv, inv_div]
      exact h1

/-- Pointwise norm computation, valid for ALL `i` (the `i = 0` term is
    `‖1/(0:ℂ)^s‖ = 0 = (0:ℝ)^{-Re s}`). -/
private lemma normTerm_eq (hs : (9 / 5 : ℝ) ≤ s.re) (i : ℕ) :
    ‖1 / (i : ℂ) ^ s‖ = (i : ℝ) ^ (-s.re) := by
  by_cases hi : i = 0
  · subst i
    have hz : s ≠ 0 := by
      intro h
      have : s.re = 0 := by simpa using congr_arg (fun z : ℂ => z.re) h
      linarith
    have hneg : -(s.re) ≠ 0 := by
      intro hn
      have : s.re = 0 := by
        have := (hn : -(s.re) = 0).symm
        simpa using this
      linarith
    rw [Nat.cast_zero, Nat.cast_zero]
    have hleft : ‖1 / (0 : ℂ)‖ = 0 := by
      rw [div_eq_mul_inv, inv_zero, mul_zero, norm_zero]
    rw [zero_cpow hz, hleft, zero_rpow hneg]
  · have hpos : 0 < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hnz : (i : ℂ) ^ s ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (ne_of_gt
        (Nat.pos_of_ne_zero (by omega)))))
    calc
      ‖1 / (i : ℂ) ^ s‖ = ‖(1 : ℂ)‖ / ‖(i : ℂ) ^ s‖ := by
        rw [norm_div _ _, norm_one]
      _ = 1 / ‖((i : ℝ) : ℂ) ^ s‖ := by
        congr 1
        norm_cast
      _ = 1 / ((i : ℝ) ^ s.re) := by
        rw [norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) s]
      _ = (i : ℝ) ^ (-s.re) := by
        have hpos2 : 0 < (i : ℝ) ^ s.re := rpow_pos_of_pos hpos _
        field_simp [hpos2]
        rw [Real.rpow_neg (by positivity : 0 ≤ (i : ℝ)) (s.re)]
        field_simp

/-- Tail variant of `normTerm_eq` with the light cast form `↑i + 12`.
    (The cast-of-sum form `↑(i + 12)` triggers whnf divergence in tsum
    contexts in this toolchain.) -/
private lemma normTailTerm_eq (hs : (9 / 5 : ℝ) ≤ s.re) (i : ℕ) :
    ‖1 / (↑(i + 12) : ℂ) ^ s‖ = (↑i + 12 : ℝ) ^ (-s.re) := by
  have h := normTerm_eq hs (i + 12)
  have hbase : (↑(i + 12) : ℝ) = (↑i + 12 : ℝ) := by
    norm_cast
  rw [hbase] at h
  exact h
/-- The explicit rational per-index block bound: `blockBound i` is the rational
    constant bounding `i^{-9/5}` for `i ∈ Ico (2 : ℕ) 12` (and `0` otherwise).
    Defined over `ℚ` so that its sum is computable by `norm_num`. -/
private def blockBound (i : ℕ) : ℚ :=
  if i = 2 then 29 / 100
  else if i = 3 then 139 / 1000
  else if i = 4 then 83 / 1000
  else if i = 5 then 553 / 10000
  else if i = 6 then 399 / 10000
  else if i = 7 then 302 / 10000
  else if i = 8 then 238 / 10000
  else if i = 9 then 192 / 10000
  else if i = 10 then 159 / 10000
  else if i = 11 then 134 / 10000
  else 0

/-- The `i = 0` term of the block is `1 / (0:ℂ)^s = 0`. -/
private lemma blockZero (hs : (9 / 5 : ℝ) ≤ s.re) : 1 / (↑(0 : ℕ) : ℂ) ^ s = 0 := by
  have hz : s ≠ 0 := by
    intro h
    have : s.re = 0 := by simpa using congr_arg (fun z : ℂ => z.re) h
    linarith
  rw [Nat.cast_zero, zero_cpow hz]
  norm_num

/-- The `i = 1` term of the block is `1`. -/
private lemma blockOne : 1 / (↑(1 : ℕ) : ℂ) ^ s = 1 := by rw [Nat.cast_one, one_cpow, one_div_one]

/-- Summability of the real tail `(i + 12)^{-Re s}`. -/
private lemma realTailSummable (hs : (9 / 5 : ℝ) ≤ s.re) :
    Summable (fun i : ℕ => (i + 12 : ℝ) ^ (-s.re)) := by
  have hσ : 1 < s.re := by linarith
  have hsumP : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) := by
    refine Summable.congr (summable_one_div_nat_rpow (p := s.re).mpr hσ) ?_
    intro n
    by_cases hn : n = 0
    · subst n
      norm_num
      rw [Real.rpow_neg (by norm_num : 0 ≤ (0 : ℝ)) (s.re)]
    · have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      field_simp
      rw [Real.rpow_neg (by positivity : 0 ≤ (n : ℝ)) (s.re)]
      field_simp
  have h' : Summable (fun n : ℕ => (↑(n + 12) : ℝ) ^ (-s.re)) :=
    (summable_nat_add_iff 12 (f := fun n : ℕ => (n : ℝ) ^ (-s.re))).mpr hsumP
  refine Summable.congr h' ?_
  intro i
  congr 1
  norm_cast

/-- Antitone integral test: `∑'_{i ≥ 0} (i+12)^{-Re s} ≤ ∫_{11}^∞ x^{-Re s} dx`. -/
private lemma realTailIntB (hs : (9 / 5 : ℝ) ≤ s.re) :
    (∑' i : ℕ, (i + 12 : ℝ) ^ (-s.re)) ≤ ∫ x in Ioi (11 : ℝ), x ^ (-s.re) := by
  have hant0 : AntitoneOn (fun x : ℝ => x ^ (-s.re)) (Ioi 0) :=
    antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -(s.re) ≤ 0)
  have hant : AntitoneOn (fun x : ℝ => x ^ (-s.re)) (Ici 11) :=
    hant0.mono (by
      intro x hx
      have hle : (11 : ℝ) ≤ x := by simpa using hx
      rw [Set.mem_Ioi]
      linarith [hle])
  have hint : IntegrableOn (fun x : ℝ => x ^ (-s.re)) (Ioi 11) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re) < -1) (by norm_num : 0 < (11 : ℝ))
  have hnn : ∀ t ∈ Ioi (11 : ℝ), 0 ≤ t ^ (-s.re) := by
    intro t ht
    have h11 : (11 : ℝ) < t := by simpa using ht
    exact (rpow_pos_of_pos (by linarith [h11] : 0 < t) _).le
  have hE : (∑' i : ℕ, (i + 12 : ℝ) ^ (-s.re)) =
      (∑' i : ℕ, (↑(i + 11 + 1) : ℝ) ^ (-s.re)) :=
    tsum_congr (fun i => by
      congr 1
      norm_cast)
  simpa [hE] using AntitoneOn.tsum_comp_add_le_integral 11 hant hint hnn

/-! ## 2.  The bound -/

/-- Phase 1 increment 3b: on the slice `9 / 5 ≤ Re s`, `|ζ(s)| ≥ 18101/170000 > 0`.
    Explicit and uniform on the slice; see the file header for the argument. -/
theorem zeta_norm_lower_re95 (hs : (9 / 5 : ℝ) ≤ s.re) :
    ‖riemannZeta s‖ ≥ (18101 : ℝ) / 170000 := by
  have hσ : 1 < s.re := by linarith
  -- (1) Euler tsum representation (the `n = 0` term is `1/0 = 0`).
  have hz : riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s :=
    zeta_eq_tsum_one_div_nat_cpow hσ
  have hsum0 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) :=
    Complex.summable_one_div_nat_cpow (p := s).mpr hσ
  -- (2) Split off the first 12 terms: `ζ s = (∑_{i<12} i^{-s}) + (∑'_{i} (i+12)^{-s})`.
  have hsplit : riemannZeta s = (∑ i ∈ Finset.range 12, 1 / (i : ℂ) ^ s) +
      ∑' i : ℕ, 1 / (↑(i + 12) : ℂ) ^ s := by
    rw [hz, ← Summable.sum_add_tsum_nat_add 12 hsum0]
  -- (3) The finite block: `∑_{i<12} = 1 + (∑_{i ∈ Ico 2 12})`
  --     (`i = 0` term is 0, `i = 1` term is 1).
  have hblock : (∑ i ∈ Finset.range 12, 1 / (i : ℂ) ^ s) =
      1 + ∑ i ∈ Finset.Ico (2 : ℕ) 12, 1 / (i : ℂ) ^ s := by
    have herr : Finset.range 12 = insert 1 (insert 0 (Finset.Ico (2 : ℕ) 12)) := by
      ext i
      simp
      omega
    have hn1 : 1 ∉ insert 0 (Finset.Ico (2 : ℕ) 12) := by
      simp
    have hn0 : 0 ∉ Finset.Ico (2 : ℕ) 12 := by
      simp
    rw [herr, Finset.sum_insert hn1, Finset.sum_insert hn0]
    rw [blockOne, blockZero hs, zero_add]
  -- (4) `ζ s − 1` is the block from 2 to 11 plus the tail.
  have hQT : riemannZeta s - 1 = (∑ i ∈ Finset.Ico (2 : ℕ) 12, 1 / (i : ℂ) ^ s) +
      ∑' i : ℕ, 1 / (↑(i + 12) : ℂ) ^ s := by
    rw [hsplit, hblock]
    ring
  -- (5) Finite block norm: `‖∑_{i ∈ Ico 2 12} i^{-s}‖ ≤ ∑_{i ∈ Ico 2 12} i^{-Re s}`.
  have hQnorm : ‖∑ i ∈ Finset.Ico (2 : ℕ) 12, 1 / (i : ℂ) ^ s‖ ≤
      ∑ i ∈ Finset.Ico (2 : ℕ) 12, (i : ℝ) ^ (-s.re) := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico (2 : ℕ) 12, ‖1 / (i : ℂ) ^ s‖ :=
          norm_sum_le (Finset.Ico (2 : ℕ) 12) (fun i : ℕ => 1 / (i : ℂ) ^ s)
      _ = ∑ i ∈ Finset.Ico (2 : ℕ) 12, (i : ℝ) ^ (-s.re) := by
        congr 1
        funext i
        exact normTerm_eq hs i
  -- (6) Block bound: `∑_{i ∈ Ico 2 12} i^{-Re s} ≤ 7097/10000`.
  have hQsum : (∑ i ∈ Finset.Ico (2 : ℕ) 12, (i : ℝ) ^ (-s.re)) ≤ 7097/10000 := by
    have hexp : (∑ i ∈ Finset.Ico (2 : ℕ) 12, (i : ℝ) ^ (-s.re)) ≤
        (∑ i ∈ Finset.Ico (2 : ℕ) 12, (i : ℝ) ^ (-(9 / 5 : ℝ))) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have h2le : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).1
      exact rpow_le_rpow_of_exponent_le (by linarith [h2le])
        (by linarith : -s.re ≤ -(9 / 5 : ℝ))
    have h2 : (2 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 29/100 :=
      rpow95_le 2 29 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h3 : (3 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 139/1000 :=
      rpow95_le 3 139 1000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h4 : (4 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 83/1000 :=
      rpow95_le 4 83 1000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h5 : (5 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 553/10000 :=
      rpow95_le 5 553 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h6 : (6 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 399/10000 :=
      rpow95_le 6 399 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h7 : (7 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 302/10000 :=
      rpow95_le 7 302 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h8 : (8 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 238/10000 :=
      rpow95_le 8 238 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h9 : (9 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 192/10000 :=
      rpow95_le 9 192 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h10 : (10 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 159/10000 :=
      rpow95_le 10 159 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h11 : (11 : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 134/10000 :=
      rpow95_le 11 134 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hpoint : ∀ i ∈ Finset.Ico (2 : ℕ) 12, (i : ℝ) ^ (-(9 / 5 : ℝ)) ≤
        (blockBound i : ℝ) := by
      intro i hi
      have hlo : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hhi : i < 12 := (Finset.mem_Ico.mp hi).2
      interval_cases i
      · have hc : ((29 / 100 : ℚ) : ℝ) = (29 : ℝ) / 100 := by norm_num
        simpa [blockBound, hc] using h2
      · have hc : ((139 / 1000 : ℚ) : ℝ) = (139 : ℝ) / 1000 := by norm_num
        simpa [blockBound, hc] using h3
      · have hc : ((83 / 1000 : ℚ) : ℝ) = (83 : ℝ) / 1000 := by norm_num
        simpa [blockBound, hc] using h4
      · have hc : ((553 / 10000 : ℚ) : ℝ) = (553 : ℝ) / 10000 := by norm_num
        simpa [blockBound, hc] using h5
      · have hc : ((399 / 10000 : ℚ) : ℝ) = (399 : ℝ) / 10000 := by norm_num
        simpa [blockBound, hc] using h6
      · have hc : ((302 / 10000 : ℚ) : ℝ) = (302 : ℝ) / 10000 := by norm_num
        simpa [blockBound, hc] using h7
      · have hc : ((238 / 10000 : ℚ) : ℝ) = (238 : ℝ) / 10000 := by norm_num
        simpa [blockBound, hc] using h8
      · have hc : ((192 / 10000 : ℚ) : ℝ) = (192 : ℝ) / 10000 := by norm_num
        simpa [blockBound, hc] using h9
      · have hc : ((159 / 10000 : ℚ) : ℝ) = (159 : ℝ) / 10000 := by norm_num
        simpa [blockBound, hc] using h10
      · have hc : ((134 / 10000 : ℚ) : ℝ) = (134 : ℝ) / 10000 := by norm_num
        simpa [blockBound, hc] using h11
    calc
      (∑ i ∈ Finset.Ico (2 : ℕ) 12, (i : ℝ) ^ (-s.re)) ≤
          (∑ i ∈ Finset.Ico (2 : ℕ) 12, (i : ℝ) ^ (-(9 / 5 : ℝ))) := hexp
      _ ≤ ∑ i ∈ Finset.Ico (2 : ℕ) 12, (blockBound i : ℝ) :=
          Finset.sum_le_sum hpoint
      _ = (7097 : ℝ) / 10000 := by
        have hfin : Finset.Ico (2 : ℕ) 12 =
            ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) := by
          ext i
          simp [Finset.mem_Ico]
          omega
        rw [← Rat.cast_sum, hfin]
        norm_num [blockBound]
  -- (7) Tail: real-tail summability, antitone integral test, `≤ 25/136`.
  have hsumV : Summable (fun i : ℕ => (i + 12 : ℝ) ^ (-s.re)) :=
    realTailSummable hs
  have hsumV' : Summable (fun i : ℕ => ‖1 / (↑(i + 12) : ℂ) ^ s‖) :=
    Summable.congr hsumV (fun i => (normTailTerm_eq hs i).symm)
  have hInt : (∫ x in Ioi (11 : ℝ), x ^ (-s.re)) = 11 ^ (1 - s.re) / (s.re - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -s.re < -1) (by norm_num : 0 < (11 : ℝ))]
    -- goal: -(11 ^ (-s.re + 1)) / (-s.re + 1) = 11 ^ (1 - s.re) / (s.re - 1)
    have hden : (s.re - 1 : ℝ) ≠ 0 := by linarith
    have he1 : -s.re + 1 = -(s.re - 1) := by ring
    have he3 : 1 - s.re = -(s.re - 1) := by ring
    rw [he1, he3]
    field_simp [hden]
  have hIntB : 11 ^ (1 - s.re) / (s.re - 1) ≤ 25/136 := by
    have h1 : (11 : ℝ) ^ (1 - s.re) ≤ (11 : ℝ) ^ (-(4 / 5 : ℝ)) :=
      rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (11 : ℝ))
        (by linarith : 1 - s.re ≤ -(4 / 5 : ℝ))
    have h2 : (4 / 5 : ℝ) ≤ s.re - 1 := by linarith
    have h3 : (11 : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 5/34 := by
      have hcore : (34 / 5 : ℝ) ≤ (11 : ℝ) ^ (4 / 5 : ℝ) := by
        have hpow : ((11 : ℝ) ^ (4 / 5 : ℝ)) ^ 5 = (11 : ℝ) ^ 4 := by
          have hexp : (4 : ℝ) = (4 / 5 : ℝ) * 5 := by norm_num
          have hbridge : ((11 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℝ) =
              ((11 : ℝ) ^ (4 / 5 : ℝ)) ^ 5 :=
            Real.rpow_natCast ((11 : ℝ) ^ (4 / 5 : ℝ)) 5
          have hmul : (11 : ℝ) ^ ((4 / 5 : ℝ) * 5) =
              ((11 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℝ) :=
            Real.rpow_mul (by norm_num : 0 ≤ (11 : ℝ)) (4 / 5 : ℝ) 5
          have h4 : (11 : ℝ) ^ (4 : ℝ) = (11 : ℝ) ^ 4 :=
            Real.rpow_natCast (11 : ℝ) 4
          calc
            ((11 : ℝ) ^ (4 / 5 : ℝ)) ^ 5 = ((11 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℝ) :=
              hbridge.symm
            _ = (11 : ℝ) ^ ((4 / 5 : ℝ) * 5) := hmul.symm
            _ = (11 : ℝ) ^ (4 : ℝ) :=
              congrArg (fun e : ℝ => (11 : ℝ) ^ e) hexp.symm
            _ = (11 : ℝ) ^ 4 := h4
        have h5 : (34 / 5 : ℝ) ^ 5 ≤ (11 : ℝ) ^ 4 := by norm_num
        by_contra hnc
        have hlt : (11 : ℝ) ^ (4 / 5 : ℝ) < 34 / 5 := not_le.mp hnc
        have hlt5 : ((11 : ℝ) ^ (4 / 5 : ℝ)) ^ 5 < (34 / 5 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ hlt (rpow_nonneg (by norm_num : 0 ≤ (11 : ℝ)) (4 / 5 : ℝ))
            (by norm_num : (5 : ℕ) ≠ 0)
        rw [hpow] at hlt5
        linarith [h5]
      rw [Real.rpow_neg (by norm_num : 0 ≤ (11 : ℝ)) (4 / 5 : ℝ)]
      rw [← one_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      ring_nf
      rw [mul_comm (11 ^ (4 / 5 : ℝ)) 5]
      rw [← div_le_iff₀' (by norm_num : 0 < (5 : ℝ))]
      exact hcore
    calc
      11 ^ (1 - s.re) / (s.re - 1) ≤ (11 : ℝ) ^ (-(4 / 5 : ℝ)) / (s.re - 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt (by linarith : 0 < s.re - 1))
      _ ≤ (11 : ℝ) ^ (-(4 / 5 : ℝ)) / (4 / 5) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (11 : ℝ) ^ (-(4 / 5 : ℝ)))
      _ = (11 : ℝ) ^ (-(4 / 5 : ℝ)) * (5/4) := by
        rw [div_eq_mul_inv, (by norm_num : (4 / 5 : ℝ)⁻¹ = (5/4 : ℝ))]
      _ ≤ (5/34) * (5/4) := by
        exact mul_le_mul_of_nonneg_right h3 (by norm_num : 0 ≤ (5/4 : ℝ))
      _ = 25/136 := by norm_num
  have hV : (∑' i : ℕ, (i + 12 : ℝ) ^ (-s.re)) ≤ 25/136 := by
    calc
      _ ≤ ∫ x in Ioi (11 : ℝ), x ^ (-s.re) := realTailIntB hs
      _ = 11 ^ (1 - s.re) / (s.re - 1) := hInt
      _ ≤ 25/136 := hIntB
  have hTnorm : ‖∑' i : ℕ, 1 / (↑(i + 12) : ℂ) ^ s‖ ≤
      ∑' i : ℕ, (i + 12 : ℝ) ^ (-s.re) := by
    calc
      _ ≤ ∑' i : ℕ, ‖1 / (↑(i + 12) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hsumV'
      _ = ∑' i : ℕ, (i + 12 : ℝ) ^ (-s.re) := by
        congr 1
        funext i
        exact normTailTerm_eq hs i
  -- (8) Assemble: `‖ζ s − 1‖ ≤ 7097/10000 + 25/136`.
  have hbound : ‖riemannZeta s - 1‖ ≤ 7097/10000 + 25/136 := by
    calc
      ‖riemannZeta s - 1‖ =
          ‖(∑ i ∈ Finset.Ico (2 : ℕ) 12, 1 / (i : ℂ) ^ s) + ∑' i : ℕ, 1 / (↑(i + 12) : ℂ) ^ s‖ := by
        rw [hQT]
      _ ≤ ‖∑ i ∈ Finset.Ico (2 : ℕ) 12, 1 / (i : ℂ) ^ s‖ +
          ‖∑' i : ℕ, 1 / (↑(i + 12) : ℂ) ^ s‖ :=
          norm_add_le _ _
      _ ≤ (∑ i ∈ Finset.Ico (2 : ℕ) 12, (i : ℝ) ^ (-s.re)) +
          ‖∑' i : ℕ, 1 / (↑(i + 12) : ℂ) ^ s‖ :=
          add_le_add_left hQnorm ‖∑' i : ℕ, 1 / (↑(i + 12) : ℂ) ^ s‖
      _ ≤ (7097/10000 : ℝ) + ‖∑' i : ℕ, 1 / (↑(i + 12) : ℂ) ^ s‖ :=
          add_le_add_left hQsum ‖∑' i : ℕ, 1 / (↑(i + 12) : ℂ) ^ s‖
      _ ≤ (7097/10000 : ℝ) + (∑' i : ℕ, (i + 12 : ℝ) ^ (-s.re)) :=
          add_le_add_right hTnorm (7097/10000 : ℝ)
      _ ≤ (7097/10000 : ℝ) + 25/136 :=
          add_le_add_right hV (7097/10000 : ℝ)
  -- (9) Reverse triangle: `‖ζ s‖ = ‖1 + (ζ s − 1)‖ ≥ 1 − ‖ζ s − 1‖`.
  have hRevTri : 1 - ‖riemannZeta s - 1‖ ≤ ‖riemannZeta s‖ := by
    have hz1 : 1 + (riemannZeta s - 1) = riemannZeta s := by ring_nf
    have h := norm_sub_le (1 + (riemannZeta s - 1)) (riemannZeta s - 1)
    have hlhs : (1 + (riemannZeta s - 1)) - (riemannZeta s - 1) = (1 : ℂ) := by
      ring_nf
    rw [hlhs] at h
    have h' : (1 : ℝ) ≤ ‖riemannZeta s‖ + ‖riemannZeta s - 1‖ := by
      simpa only [norm_one, hz1] using h
    linarith
  calc
    ‖riemannZeta s‖ ≥ 1 - ‖riemannZeta s - 1‖ := hRevTri
    _ ≥ 1 - (7097/10000 + 25/136) := by
      exact sub_le_sub_left hbound 1
    _ = (18101 : ℝ) / 170000 := by norm_num

/-- Corollary: `ζ(s) ≠ 0` on the slice `9 / 5 ≤ Re s`. -/
theorem riemannZeta_nonzero_re95 (hs : (9 / 5 : ℝ) ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have hbound := zeta_norm_lower_re95 hs
  rw [hz, norm_zero] at hbound
  have hpos : 0 < (18101 : ℝ) / 170000 := by norm_num
  linarith

end OnlineZetaNonvanishing
