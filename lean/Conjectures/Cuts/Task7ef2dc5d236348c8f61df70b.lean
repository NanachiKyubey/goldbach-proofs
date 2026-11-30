import Mathlib
import Conjectures.Goldbach.CosetLograngeAp

/-!
# L-goldbach-cut-7ef2dc5d236348c8f61df70b

Upper range for the overall psi error: some origin `X₀` makes
`|ψ(x) - x| ≤ x / (10080 · log x)` for every `x ≥ X₀`.

Method: the Siegel-Walfisz theorem of `Conjectures.Goldbach.CosetLograngeAp`
(`OAI.LargePrimeGaps.siegelWalfisz`) specialised to the primitive character of level `1`,
which is the prime number theorem `ψ(x) = x + O(x (log x)^(-2))`.  Choosing
`X₀ ≥ ⌈x₀⌉₊` and `X₀ ≥ ⌈exp (max 1 (10080 M))⌉₊`, the bound
`M x / (log x)^2 ≤ x / (10080 log x)` follows from `10080 M ≤ log x`.
-/

open OAI.LargePrimeGaps

namespace Conjectures.Cuts.Task7ef2dc5d236348c8f61df70b_aux

lemma char_one_apply (n : ℕ) : ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) : ℂ) = 1 := by
  have h : (n : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
  rw [h]
  simpa using MulChar.one_apply_coe (1 : (ZMod 1)ˣ)

lemma sum_range_eq_sum_Ioc (x2 : ℕ) :
    (∑ n ∈ Finset.range (x2 + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) =
      ∑ n ∈ Finset.Ioc (0 : ℕ) x2, (ArithmeticFunction.vonMangoldt n : ℝ) := by
  have hset : Finset.range (x2 + 1) = insert 0 (Finset.Ioc (0 : ℕ) x2) := by
    ext n
    simp [Finset.mem_range]
  rw [hset, Finset.sum_insert]
  · have h0 : (ArithmeticFunction.vonMangoldt 0 : ℝ) = 0 := by simp
    rw [h0, zero_add]
  · simp

theorem psi_error_upper_range :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → |∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x2| ≤ ↑x2 / ((10080 : ℝ) * Real.log ↑x2) := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := siegelWalfisz 2 1 (by norm_num) (by norm_num)
  refine ⟨max (max ⌈x₀⌉₊ ⌈Real.exp (max 1 (10080 * M))⌉₊) 3, ?_⟩
  intro x2 hx2
  have h1 : ⌈x₀⌉₊ ≤ x2 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx2)
  have h2 : ⌈Real.exp (max 1 (10080 * M))⌉₊ ≤ x2 :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx2)
  have hx0le : x₀ ≤ (x2 : ℝ) := by
    have h := Nat.le_ceil x₀
    exact le_trans h (by exact_mod_cast h1)
  have hexp : Real.exp (max 1 (10080 * M)) ≤ (x2 : ℝ) := by
    have h := Nat.le_ceil (Real.exp (max 1 (10080 * M)))
    exact le_trans h (by exact_mod_cast h2)
  have hlog : max 1 (10080 * M) ≤ Real.log (x2 : ℝ) := by
    have h := Real.log_exp (max 1 (10080 * M))
    rw [← h]
    exact Real.log_le_log (Real.exp_pos _) hexp
  have hlog1 : (1 : ℝ) ≤ Real.log (x2 : ℝ) := le_trans (le_max_left _ _) hlog
  have hlogM : 10080 * M ≤ Real.log (x2 : ℝ) := le_trans (le_max_right _ _) hlog
  have hlogpos : 0 < Real.log (x2 : ℝ) := lt_of_lt_of_le one_pos hlog1
  have hB : ((1 : ℕ) : ℝ) ≤ Real.log (x2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact hlog1
  have hbound := hSW (x2 : ℝ) hx0le 1 (by norm_num) hB (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one
  have hcast : primeCharacterError (x2 : ℝ) (1 : DirichletCharacter ℂ 1) =
      ((↑(∑ x4 ∈ Finset.range (x2 + 1), (ArithmeticFunction.vonMangoldt x4 : ℝ)) - (x2 : ℝ) : ℝ) : ℂ) := by
    unfold primeCharacterError primeCharacterPrefix
    rw [if_pos rfl, Nat.floor_natCast]
    have hterm : ∀ n : ℕ, ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
        (ArithmeticFunction.vonMangoldt n : ℂ)) = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
      intro n
      rw [char_one_apply, one_mul]
    have hsum : (∑ n ∈ Finset.Ioc (0 : ℕ) x2,
        ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (ArithmeticFunction.vonMangoldt n : ℂ))) =
        ((↑(∑ n ∈ Finset.Ioc (0 : ℕ) x2, (ArithmeticFunction.vonMangoldt n : ℝ)) : ℝ) : ℂ) := by
      simp_rw [hterm]
      exact (Complex.ofReal_sum (Finset.Ioc (0 : ℕ) x2)
        (fun n => (ArithmeticFunction.vonMangoldt n : ℝ))).symm
    rw [hsum, ← sum_range_eq_sum_Ioc]
    push_cast
    ring
  rw [hcast] at hbound
  rw [Complex.norm_real] at hbound
  have hrpow : Real.log (x2 : ℝ) ^ (-(2 : ℝ)) = ((Real.log (x2 : ℝ)) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hlogpos.le, Real.rpow_two]
  rw [hrpow] at hbound
  have hx2pos : (0 : ℝ) ≤ (x2 : ℝ) := Nat.cast_nonneg x2
  have hkey : M * (x2 : ℝ) * ((Real.log (x2 : ℝ)) ^ 2)⁻¹ * (10080 * Real.log (x2 : ℝ)) ≤ (x2 : ℝ) := by
    have hq : 10080 * M * Real.log (x2 : ℝ) ≤ (Real.log (x2 : ℝ)) ^ 2 := by nlinarith
    have hident : M * (x2 : ℝ) * ((Real.log (x2 : ℝ)) ^ 2)⁻¹ * (10080 * Real.log (x2 : ℝ)) =
        (x2 : ℝ) * ((10080 * M * Real.log (x2 : ℝ)) / (Real.log (x2 : ℝ)) ^ 2) := by
      field_simp
    rw [hident]
    exact mul_le_of_le_one_right hx2pos (div_le_one_of_le₀ hq (sq_nonneg _))
  have hden : (0 : ℝ) < 10080 * Real.log (x2 : ℝ) := by positivity
  have hbound' : |∑ x4 ∈ Finset.range (x2 + 1), (ArithmeticFunction.vonMangoldt x4 : ℝ) - (x2 : ℝ)| ≤
      M * (x2 : ℝ) * ((Real.log (x2 : ℝ)) ^ 2)⁻¹ := by
    simpa [Real.norm_eq_abs] using hbound
  have hmul : |∑ x4 ∈ Finset.range (x2 + 1), (ArithmeticFunction.vonMangoldt x4 : ℝ) - (x2 : ℝ)| *
      (10080 * Real.log (x2 : ℝ)) ≤
      M * (x2 : ℝ) * ((Real.log (x2 : ℝ)) ^ 2)⁻¹ * (10080 * Real.log (x2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hbound' hden.le
  rw [le_div_iff₀ hden]
  linarith

end Conjectures.Cuts.Task7ef2dc5d236348c8f61df70b_aux

theorem Conjectures.Cuts.Task7ef2dc5d236348c8f61df70b : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → |∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x2| ≤ ↑x2 / ((10080 : ℝ) * Real.log ↑x2) :=
  Conjectures.Cuts.Task7ef2dc5d236348c8f61df70b_aux.psi_error_upper_range
