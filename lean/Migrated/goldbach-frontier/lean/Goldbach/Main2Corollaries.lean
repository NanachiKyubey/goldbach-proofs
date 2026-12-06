import Goldbach.Main2

/-!
# Goldbach.Main2Corollaries: Goldbach numbers on short arithmetic progressions

From the progression bound: under GRH, every arithmetic progression of more than
`C (log 2X)^B` even numbers inside `[X, 2X]`, with any step, contains a sum of two primes; and
likewise a difference `q − p` of primes with `q ≤ 4X`.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- If `x ≤ c · x^(2/3) · m` with `x > 0`, then `x ≤ (c m)^3`. -/
private theorem le_cube_of_le_mul_rpow {x c m : ℝ} (hx : 0 < x)
    (h : x ≤ c * x ^ (2 / 3 : ℝ) * m) : x ≤ (c * m) ^ 3 := by
  have hpow : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
    rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx.le]
    norm_num
  have h3 : x ^ 3 ≤ (c * x ^ (2 / 3 : ℝ) * m) ^ 3 := pow_le_pow_left₀ hx.le h 3
  have h4 : (c * x ^ (2 / 3 : ℝ) * m) ^ 3 = (c * m) ^ 3 * x ^ 2 := by
    rw [show c * x ^ (2 / 3 : ℝ) * m = (c * m) * x ^ (2 / 3 : ℝ) by ring, mul_pow, hpow]
  rw [h4] at h3
  have hx2 : 0 < x ^ 2 := by positivity
  have h5 : x * x ^ 2 ≤ (c * m) ^ 3 * x ^ 2 := by
    calc x * x ^ 2 = x ^ 3 := by ring
      _ ≤ (c * m) ^ 3 * x ^ 2 := h3
  exact le_of_mul_le_mul_right h5 hx2

/-- Abstract form: a family of sets with the progression bound contains no long progression. -/
private theorem progression_hits {E : ℕ → Finset ℕ}
    (hP : ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      (((range H).filter (fun j => n₀ + d * j ∈ E X)).card : ℝ) ≤
        C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      C * (Real.log (2 * X)) ^ B < (H : ℝ) → ∃ j, j < H ∧ n₀ + d * j ∉ E X := by
  obtain ⟨C, B, hC, h⟩ := hP
  refine ⟨C ^ 3, 3 * B, by positivity, fun X n₀ d H hX hd hH => ?_⟩
  by_contra hno
  push Not at hno
  have hall : (range H).filter (fun j => n₀ + d * j ∈ E X) = range H := by
    apply Finset.filter_true_of_mem
    intro j hj
    exact hno j (Finset.mem_range.mp hj)
  have hb := h X n₀ d H hX hd
  rw [hall, Finset.card_range] at hb
  have hX1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by
    have : (3 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have hL : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg hX1
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have h0 : 0 ≤ C ^ 3 * (Real.log (2 * (X : ℝ))) ^ (3 * B) :=
      mul_nonneg (by positivity) (pow_nonneg hL _)
    linarith
  have hcube := le_cube_of_le_mul_rpow hHpos hb
  have : (C * (Real.log (2 * (X : ℝ))) ^ B) ^ 3 = C ^ 3 * (Real.log (2 * (X : ℝ))) ^ (3 * B) := by
    rw [mul_pow, ← pow_mul, mul_comm B 3]
  rw [this] at hcube
  linarith

/-- **Goldbach numbers on short progressions.**  Under GRH there are `C, B` such that every
arithmetic progression `n₀ + d j`, `j < H`, of even numbers inside `[X, 2X]` with
`H > C (log 2X)^B` contains a sum of two primes.  The step `d` is arbitrary. -/
theorem goldbach_progression_contains_sum (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (∀ j, j < L → Even (n₀ + d * j) ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X) →
      C * (Real.log (2 * X)) ^ B < (L : ℝ) →
      ∃ j, j < L ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n₀ + d * j := by
  obtain ⟨C, B, hC, h⟩ := progression_hits (E := sumFailures) (goldbach_progression_sum H)
  refine ⟨C, B, hC, fun X n₀ d L hX hd hin hL => ?_⟩
  obtain ⟨j, hj, hnot⟩ := h X n₀ d L hX hd hL
  refine ⟨j, hj, ?_⟩
  obtain ⟨hev, hlo, hhi⟩ := hin j hj
  by_contra hno
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hev, hno⟩)

/-- The same for differences: the progression contains some `n = q − p` with `p, q` prime and
`q ≤ 4X`. -/
theorem goldbach_progression_contains_diff (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (∀ j, j < L → Even (n₀ + d * j) ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X) →
      C * (Real.log (2 * X)) ^ B < (L : ℝ) →
      ∃ j, j < L ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + (n₀ + d * j) = q := by
  obtain ⟨C, B, hC, h⟩ := progression_hits (E := diffFailuresAt) (goldbach_progression_diff H)
  refine ⟨C, B, hC, fun X n₀ d L hX hd hin hL => ?_⟩
  obtain ⟨j, hj, hnot⟩ := h X n₀ d L hX hd hL
  refine ⟨j, hj, ?_⟩
  obtain ⟨hev, hlo, hhi⟩ := hin j hj
  by_contra hno
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hev, hno⟩)

end Goldbach
