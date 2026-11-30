import Mathlib

open Finset
open ArithmeticFunction

private theorem card_primeFactors_le_three (q : ℕ) (hlo : 31 ≤ q) (hhi : q ≤ 105) :
    q.primeFactors.card ≤ 3 := by
  interval_cases q <;> decide +kernel

theorem Conjectures.Cuts.Task6c99c5136de7ae465d774f36 : (∀ (x1 x2 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (1 : ℕ) ≤ x2 → |∑ x6 ∈ Finset.range (x2 + (1 : ℕ)) with x6.Coprime x1, ArithmeticFunction.vonMangoldt x6 - ∑ x6 ∈ Finset.range (x2 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x6| ≤ (3 : ℝ) * Real.log ↑x2) := by
  intro q x hqlo hqhi hx
  let omitted := ((range (x + 1)).filter fun n => ¬ n.Coprime q)
  let contributing := omitted.filter fun n => vonMangoldt n ≠ 0
  let cover := ∏ p ∈ q.primeFactors, p ^ Nat.log p x
  have cover_pos : 0 < cover := Finset.prod_pos fun p hp =>
    pow_pos (Nat.pos_of_mem_primeFactors hp) _
  have contributes_dvd (n : ℕ) (hn : n ∈ contributing) : n ∣ cover := by
    obtain ⟨homit, hnonzero⟩ := mem_filter.mp hn
    obtain ⟨hbound, hnotCoprime⟩ := mem_filter.mp homit
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp
      (vonMangoldt_ne_zero_iff.mp hnonzero)
    have hpdvd : p ∣ q := by
      rwa [Nat.coprime_pow_left_iff hk, hp.coprime_iff_not_dvd, not_not] at hnotCoprime
    have hpq := hp.mem_primeFactors hpdvd (by omega : q ≠ 0)
    have hklog : k ≤ Nat.log p x := Nat.le_log_of_pow_le hp.one_lt
      (Nat.le_of_lt_succ (mem_range.mp hbound))
    exact (pow_dvd_pow p hklog).trans
      (Finset.dvd_prod_of_mem (fun r => r ^ Nat.log r x) hpq)
  have hlogCover : Real.log (cover : ℝ) ≤ (q.primeFactors.card : ℝ) * Real.log (x : ℝ) := by
    have hcover : cover ≤ x ^ q.primeFactors.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p _ => Nat.pow_log_le_self p (by omega : x ≠ 0)
    have hcast : (cover : ℝ) ≤ (x : ℝ) ^ q.primeFactors.card := by exact_mod_cast hcover
    simpa only [Real.log_pow] using
      Real.log_le_log (by exact_mod_cast cover_pos) hcast
  have hsum : (∑ n ∈ omitted, vonMangoldt n) ≤ Real.log (cover : ℝ) := by
    rw [← vonMangoldt_sum, ← Finset.sum_filter_ne_zero (s := omitted)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun n hn => Nat.mem_divisors.mpr ⟨contributes_dvd n hn, cover_pos.ne'⟩)
      (fun _ _ _ => vonMangoldt_nonneg)
  have hcard : (q.primeFactors.card : ℝ) ≤ 3 := by
    exact_mod_cast card_primeFactors_le_three q hqlo hqhi
  have hxlog : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hsplit := sum_filter_add_sum_filter_not (range (x + 1))
     (fun n => n.Coprime q) vonMangoldt
  have hdiff :
      (∑ n ∈ (range (x + 1)).filter (fun n => n.Coprime q), vonMangoldt n) -
        (∑ n ∈ range (x + 1), vonMangoldt n) = -(∑ n ∈ omitted, vonMangoldt n) := by
    dsimp [omitted]
    linarith only [hsplit]
  rw [hdiff, abs_neg, abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  exact hsum.trans (hlogCover.trans (mul_le_mul_of_nonneg_right hcard hxlog))
