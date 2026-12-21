import RhAttack.OnlineZetaEta6
open OnlineZetaEta6 Complex Real Topology Filter

/-!
# `etaEuler` termwise UPPER bound (D13 shared core)

Shared-core building block for the **D13 annulus `‖ffun‖` upper bound**
(regions 3 + 4 of `docs/ONLINE-FORMALIZATION-SCOPE.md`): a termwise upper
bound on the Euler-transformed eta partial sum

    etaEuler s K = ∑_{k<K} 2^{-(k+1)} · Δ^k a_1,
    deltaEta s k = ∑_{j≤k} (-1)^j · C(k,j) · (j+1)^{-s}.

These are the structural triangle-inequality layers; the numeric constant and
the region-3/4 wiring (the `1 - 2^{1-s}` denominator bound, the engine error,
and `ffun = (s-1)·ζ`) are the next increment.  Validated standalone
(`lake env lean`), axiom-clean `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section
namespace OnlineZetaEtaUpper

set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 400000

/-- Termwise upper bound for `etaEuler`: triangle inequality on the finite sum. -/
lemma norm_etaEuler_le (s : ℂ) (K : ℕ) :
    ‖etaEuler s K‖ ≤ ∑ k ∈ Finset.range K, ‖(1/2:ℂ)^(k+1)‖ * ‖deltaEta s k‖ := by
  dsimp only [etaEuler]
  calc ‖∑ k ∈ Finset.range K, (1/2:ℂ)^(k+1) * deltaEta s k‖
      ≤ ∑ k ∈ Finset.range K, ‖(1/2:ℂ)^(k+1) * deltaEta s k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range K, ‖(1/2:ℂ)^(k+1)‖ * ‖deltaEta s k‖ := by
        congr 1; ext k; exact norm_mul _ _

/-- `‖(1/2:ℂ)^(k+1)‖ = (1/2)^(k+1)` (natural power of a positive real). -/
lemma norm_half_pow (k : ℕ) : ‖(1/2:ℂ)^(k+1)‖ = (1/2:ℝ)^(k+1) := by
  rw [norm_pow]
  congr 1
  simp

/-- Termwise upper bound for `deltaEta`. -/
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

end OnlineZetaEtaUpper

#print axioms OnlineZetaEtaUpper.norm_etaEuler_le
#print axioms OnlineZetaEtaUpper.norm_half_pow
#print axioms OnlineZetaEtaUpper.norm_deltaEta_le