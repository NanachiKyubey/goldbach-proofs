import Mathlib

/-!
Mean value of the squared local factor `∏_{p | n, p > 2} (p-1)/(p-2)`, and the log-square
window bound built on it.

The mean-value block is copied verbatim (modulo the namespace) from the accepted module
`Conjectures.Goldbach.BeaumontScaledDeletionSurvival`, namespace `GoldbachSquareMean` (its
lemmas there are private, hence not importable), which proves
`(∑ n ∈ Icc 1 M, singular n ^ 2) ≤ 4 * M` by expanding the squared Euler factors over subsets
of the odd prime factors, counting multiples of each subset product exactly, and bounding the
resulting Euler product by a telescoping rational product.

The new part is the window: the range of the statement is `Icc 1 (x7 - x6)` with
`x6 = ⌊x3/2⌋`, `x7 = ⌊(x3 + 123 (log x3)^2)/2⌋`, so `x7 - x6 ≤ 123 (log x3)^2 / 2 + 1 ≤ 66 (log x3)^2`
for `x3 ≥ 2` (as `(log 2)^2 > 1/4`), and the mean-value bound gives the constant `264`.
-/

namespace Conjectures.Cuts.Task9b18ac785d47109464f363e1_aux
open Finset


private def oddFactors (n : ℕ) : Finset ℕ := n.primeFactors.filter (2 < ·)

private noncomputable def singular (n : ℕ) : ℝ :=
  ∏ p ∈ oddFactors n, (1 + 1 / ((p : ℝ) - 2))

private noncomputable def increment (p : ℕ) : ℝ := (1 + 1 / ((p : ℝ) - 2))^2 - 1

private theorem increment_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ increment p := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h : 0 ≤ 1 / ((p : ℝ) - 2) := div_nonneg zero_le_one (by linarith)
  unfold increment
  nlinarith [sq_nonneg (1 / ((p : ℝ) - 2))]

/-- A telescoping rational product bounds the averaged Euler factors at integers from 5 onwards. -/
private theorem tail_product (N : ℕ) (hN : 4 ≤ N) :
    ∏ p ∈ Icc 5 N, (1 + increment p / (p : ℝ)) ≤ 2 * ((N : ℝ) - 2) / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hI : Icc 5 (k + 1) = insert (k + 1) (Icc 5 k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, prod_insert (by simp)]
    have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hinc := increment_nonneg (p := k + 1) (by omega)
    calc
      _ ≤ (1 + increment (k+1) / ((k+1 : ℕ) : ℝ)) * (2 * ((k : ℝ) - 2) / k) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by
        simp only [increment, Nat.cast_succ]
        rw [show (k : ℝ) + 1 - 2 = (k : ℝ) - 1 by ring]
        have h0 : (k : ℝ) ≠ 0 := by linarith
        have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (k : ℝ) + 1 ≠ 0 := by linarith
        calc
          _ = 2 * ((k : ℝ) - 1) / (k + 1) - 2 / ((k + 1) * (k - 1 : ℝ)^2) := by
            field_simp [h0, h1, h2]
            ring
          _ ≤ _ := sub_le_self _ (by positivity)

/-- Every odd prime factor of a positive integer at most `M` is 3 or lies in this tail. -/
private def candidates (M : ℕ) : Finset ℕ := insert 3 (Icc 5 (M+4))

private theorem candidates_ge_three {M p : ℕ} (hp : p ∈ candidates M) : 3 ≤ p := by
  rcases mem_insert.mp hp with rfl | hp
  · decide
  · have := (mem_Icc.mp hp).1
    omega

private theorem candidates_product (M : ℕ) :
    ∏ p ∈ candidates M, (1 + increment p / (p : ℝ)) ≤ 4 := by
  have htail := tail_product (M+4) (by omega)
  have hpos : (0 : ℝ) < (M+4 : ℕ) := by positivity
  have hbound : 2 * (((M+4 : ℕ) : ℝ) - 2) / (M+4 : ℕ) ≤ 2 :=
    (div_le_iff₀ hpos).mpr (by linarith)
  rw [candidates, prod_insert (by simp)]
  have hthree : 1 + increment 3 / (3 : ℝ) = 2 := by norm_num [increment]
  change (1 + increment 3 / (3 : ℝ)) * _ ≤ 4
  rw [hthree]
  linarith [htail.trans hbound]

private theorem oddFactors_subset {M n : ℕ} (hn : n ≤ M) : oddFactors n ⊆ candidates M := by
  intro p hp
  obtain ⟨hdiv, hodd⟩ := mem_filter.mp hp
  have hpN := Nat.le_of_mem_primeFactors hdiv
  have hfour : p ≠ 4 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 4) (Nat.prime_of_mem_primeFactors hdiv)
  by_cases h : p = 3
  · exact mem_insert.mpr (Or.inl h)
  · exact mem_insert.mpr (Or.inr (mem_Icc.mpr ⟨by omega, by omega⟩))

private def divisorProduct (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

private noncomputable def subsetWeight (t : Finset ℕ) : ℝ := ∏ p ∈ t, increment p

/-- A subset of the odd prime factors contributes only at multiples of its product. -/
private theorem square_le_divisor_sum {n M : ℕ} (hn : n ≤ M) :
    singular n ^ 2 ≤ ∑ t ∈ (candidates M).powerset,
      if divisorProduct t ∣ n then subsetWeight t else 0 := by
  classical
  let A := oddFactors n
  have hdiv (t : Finset ℕ) (ht : t ∈ A.powerset) : divisorProduct t ∣ n := by
    have hsub : t ⊆ n.primeFactors :=
      (mem_powerset.mp ht).trans (filter_subset _ _)
    exact (Finset.prod_dvd_prod_of_subset t n.primeFactors id hsub).trans n.prod_primeFactors_dvd
  calc
    singular n ^ 2 = ∏ p ∈ A, (1 + increment p) := by
      unfold singular
      rw [← Finset.prod_pow]
      apply prod_congr rfl
      intro p _
      dsimp [increment]
      ring
    _ = ∑ t ∈ A.powerset, subsetWeight t := Finset.prod_one_add A
    _ = ∑ t ∈ A.powerset, if divisorProduct t ∣ n then subsetWeight t else 0 := by
      exact sum_congr rfl fun t ht ↦ (ite_eq_left (hdiv t ht)).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun t ht ↦ mem_powerset.mpr ((mem_powerset.mp ht).trans (oddFactors_subset hn))
      · intro t ht _
        split_ifs
        · exact prod_nonneg fun p hp ↦ increment_nonneg (candidates_ge_three (mem_powerset.mp ht hp))
        · exact le_rfl

private theorem multiples_count (M d : ℕ) : ((Icc 1 M).filter (fun n ↦ d ∣ n)).card = M / d := by
  have sets : (Icc 1 M).filter (fun n ↦ d ∣ n) = (range M.succ).filter (fun n ↦ n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [sets, Nat.card_multiples']

/-- Average the expanded factors using the exact count `M / d` of positive multiples. -/
private theorem prefix_square (M : ℕ) : (∑ n ∈ Icc 1 M, singular n ^ 2) ≤ 4*(M : ℝ) := by
  classical
  let P := candidates M
  calc
    (∑ n ∈ Icc 1 M, singular n ^ 2) ≤ ∑ n ∈ Icc 1 M, ∑ t ∈ P.powerset,
        if divisorProduct t ∣ n then subsetWeight t else 0 :=
      sum_le_sum fun n hn ↦ square_le_divisor_sum (mem_Icc.mp hn).2
    _ = ∑ t ∈ P.powerset, ∑ n ∈ Icc 1 M,
        if divisorProduct t ∣ n then subsetWeight t else 0 := Finset.sum_comm
    _ ≤ ∑ t ∈ P.powerset, (M : ℝ) * (∏ p ∈ t, increment p / (p : ℝ)) := by
      apply sum_le_sum
      intro t ht
      have hw : 0 ≤ subsetWeight t := prod_nonneg fun p hp ↦
        increment_nonneg (candidates_ge_three (mem_powerset.mp ht hp))
      rw [← sum_filter, sum_const, multiples_count, nsmul_eq_mul]
      calc
        _ ≤ ((M : ℝ) / (divisorProduct t : ℝ)) * subsetWeight t :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le hw
        _ = _ := by
          rw [Finset.prod_div_distrib]
          simp only [divisorProduct, Nat.cast_prod, subsetWeight]
          ring
    _ = (M : ℝ) * ∏ p ∈ P, (1 + increment p / (p : ℝ)) := by
      rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ 4 * (M : ℝ) := by
      rw [mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (candidates_product M) (Nat.cast_nonneg _)


/-- The squared local factor of an even integer is the squared singular-series factor. -/
private lemma sq_le_singular_sq (n : ℕ) :
    (if Even n then ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) else (0 : ℝ)) ^ (2 : ℕ) ≤ singular n ^ (2 : ℕ) := by
  split_ifs with h
  · have hfac : ∀ p ∈ n.primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
      intro p hp
      have hp2 : 2 < p := (mem_filter.mp hp).2
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp
      ring
    rw [Finset.prod_congr rfl hfac]
    have hsg : singular n =
        ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
      unfold singular oddFactors
      rfl
    rw [hsg]
  · simpa using sq_nonneg (singular n)

/-- The window bound: the mean value over `Icc 1 (x7 - x6)` against the log-square scale. -/
private lemma window_bound (x3 : ℝ) (hx3 : (2 : ℝ) ≤ x3) :
    (∑ n ∈ Finset.Icc (1 : ℕ) (⌊(x3 + (123 : ℝ) * Real.log x3 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ - ⌊x3 / (2 : ℝ)⌋₊),
      (if Even n then ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) else (0 : ℝ)) ^ (2 : ℕ))
      ≤ (264 : ℝ) * Real.log x3 ^ (2 : ℕ) := by
  set L := Real.log x3
  have hL : (1 : ℝ) / 2 ≤ L := by
    have h1 : Real.log (2 : ℝ) ≤ L := Real.log_le_log (by norm_num) hx3
    have h2 : (1 : ℝ) / 2 < Real.log (2 : ℝ) := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  have hL2 : (1 : ℝ) / 4 ≤ L ^ (2 : ℕ) := by nlinarith
  set x6 := ⌊x3 / (2 : ℝ)⌋₊
  set x7 := ⌊(x3 + (123 : ℝ) * L ^ (2 : ℕ)) / (2 : ℝ)⌋₊
  have hx7 : ((x7 : ℕ) : ℝ) ≤ (x3 + (123 : ℝ) * L ^ (2 : ℕ)) / (2 : ℝ) := by
    refine Nat.floor_le ?_
    positivity
  have hx6 : x3 / (2 : ℝ) - 1 ≤ ((x6 : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one (x3 / (2 : ℝ))
    have hcast : ((x6 + 1 : ℕ) : ℝ) = ((x6 : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith
  have hsum : (∑ n ∈ Finset.Icc (1 : ℕ) (x7 - x6),
      (if Even n then ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) else (0 : ℝ)) ^ (2 : ℕ))
      ≤ (4 : ℝ) * ((x7 - x6 : ℕ) : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (x7 - x6), singular n ^ (2 : ℕ) :=
        Finset.sum_le_sum (fun n _ => sq_le_singular_sq n)
      _ ≤ (4 : ℝ) * ((x7 - x6 : ℕ) : ℝ) := prefix_square (x7 - x6)
  refine hsum.trans ?_
  have hM : ((x7 - x6 : ℕ) : ℝ) ≤ (66 : ℝ) * L ^ (2 : ℕ) := by
    by_cases h : x6 ≤ x7
    · have hcast : ((x7 - x6 : ℕ) : ℝ) = ((x7 : ℕ) : ℝ) - ((x6 : ℕ) : ℝ) := by
        rw [Nat.cast_sub h]
      rw [hcast]
      linarith
    · have h0 : x7 - x6 = 0 := by omega
      simp [h0]
      positivity
  nlinarith

end Conjectures.Cuts.Task9b18ac785d47109464f363e1_aux

theorem Conjectures.Cuts.Task9b18ac785d47109464f363e1 :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Even x1 then ∏ x2 ∈ x1.primeFactors with (2 : ℕ) < x2, (↑x2 - (1 : ℝ)) / (↑x2 - (2 : ℝ)) else (0 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : ℕ := ⌊x3 / (2 : ℝ)⌋₊;         have x7 : ℕ := ⌊(x3 + (123 : ℝ) * x5) / (2 : ℝ)⌋₊;         ∑ x8 ∈ Finset.Icc (1 : ℕ) (x7 - x6), x1 x8 ^ (2 : ℕ) ≤ x2 * x5 := by
  refine ⟨264, by norm_num, fun x3 hx3 => ?_⟩
  dsimp only
  exact Conjectures.Cuts.Task9b18ac785d47109464f363e1_aux.window_bound x3 hx3
