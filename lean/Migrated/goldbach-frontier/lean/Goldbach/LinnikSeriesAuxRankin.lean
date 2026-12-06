import Goldbach.LinnikSeriesAuxOrbit

/-!
# Module G, part 3: divisor bounds for the series tail

Elementary bounds for `hWeight` on the divisors of a positive integer: nonnegativity,
`h(d) d ≤ 3^ω(n)`, at most `2^ω(n)` squarefree divisors, the split of `ω(n)` at a level `y`,
and the Rankin bound with exponent one for the divisors above a level `B`.
-/

namespace Goldbach.LkG

open Finset Goldbach.Linnik
open scoped Classical

noncomputable section

lemma prime_gt_two_of_odd {d p : ℕ} (hd : Odd d) (hp : p ∈ d.primeFactors) : 2 < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hne : p ≠ 2 := by
    rintro rfl
    rcases hd with ⟨m, rfl⟩
    omega
  exact lt_of_le_of_ne hpp.two_le (Ne.symm hne)

lemma hW_nonneg (d : ℕ) : 0 ≤ hWeight d := by
  unfold hWeight
  split_ifs with hd
  · apply prod_nonneg
    intro p hp
    have h2 : (2 : ℝ) < p := by exact_mod_cast prime_gt_two_of_odd hd.1 hp
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  · exact le_rfl

lemma hW_of_not {d : ℕ} (hd : ¬ eligible d) : hWeight d = 0 := by
  unfold hWeight
  rw [if_neg hd]

lemma orderTerm_nonneg (d : ℕ) : 0 ≤ orderTerm d := by
  unfold orderTerm
  have := hW_nonneg d
  positivity

/-- `h(d) d ≤ 3^ω(n)` for every divisor `d` of `n ≠ 0`. -/
lemma hW_mul_le {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ n.divisors) :
    hWeight d * d ≤ 3 ^ n.primeFactors.card := by
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  by_cases he : eligible d
  · unfold hWeight
    rw [if_pos he]
    have hprod : ((d : ℕ) : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree he.2]
    rw [hprod, ← prod_mul_distrib]
    calc ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 2) * p) ≤ ∏ _p ∈ d.primeFactors, (3 : ℝ) := by
          apply prod_le_prod
          · intro p hp
            have h2 : (2 : ℝ) < p := by exact_mod_cast prime_gt_two_of_odd he.1 hp
            have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
            positivity
          · intro p hp
            have h3 : (3 : ℝ) ≤ p := by exact_mod_cast prime_gt_two_of_odd he.1 hp
            have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
            linarith
      _ = 3 ^ d.primeFactors.card := prod_const _
      _ ≤ 3 ^ n.primeFactors.card :=
          pow_le_pow_right₀ (by norm_num) (card_le_card (Nat.primeFactors_mono hdn hn))
  · rw [hW_of_not he, zero_mul]
    positivity

/-- At most `2^ω(n)` eligible divisors. -/
lemma card_eligible_divisors_le {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.filter eligible).card ≤ 2 ^ n.primeFactors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn Nat.primeFactors
  · intro d hd
    have hd' := mem_filter.mp hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd'.1
    exact mem_powerset.mpr (Nat.primeFactors_mono hdn hn)
  · intro d₁ hd₁ d₂ hd₂ h
    have h1 := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd₁).2.2
    have h2 := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd₂).2.2
    have h' : d₁.primeFactors = d₂.primeFactors := h
    rw [← h1, ← h2, h']

lemma sum_hW_mul_le {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, hWeight d * d ≤ 6 ^ n.primeFactors.card := by
  have hsplit : ∑ d ∈ n.divisors, hWeight d * d =
      ∑ d ∈ n.divisors.filter eligible, hWeight d * d := by
    rw [sum_filter]
    refine sum_congr rfl fun d _ => ?_
    split_ifs with he
    · rfl
    · rw [hW_of_not he, zero_mul]
  rw [hsplit]
  calc ∑ d ∈ n.divisors.filter eligible, hWeight d * d
      ≤ ∑ _d ∈ n.divisors.filter eligible, (3 : ℝ) ^ n.primeFactors.card :=
        sum_le_sum fun d hd => hW_mul_le hn (mem_filter.mp hd).1
    _ = (n.divisors.filter eligible).card * (3 : ℝ) ^ n.primeFactors.card := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ n.primeFactors.card : ℕ) : ℝ) * 3 ^ n.primeFactors.card := by
        gcongr
        exact_mod_cast card_eligible_divisors_le hn
    _ = 6 ^ n.primeFactors.card := by
        push_cast
        rw [← mul_pow]
        norm_num

/-- Split of the number of prime factors at a level `y`. -/
lemma card_primeFactors_split {n : ℕ} (hn : n ≠ 0) (y : ℕ) :
    n.primeFactors.card ≤ (y + 1) + (n.primeFactors.filter (fun p => y < p)).card ∧
    y ^ (n.primeFactors.filter (fun p => y < p)).card ≤ n := by
  constructor
  · have hc := card_filter_add_card_filter_not (s := n.primeFactors) (fun p => y < p)
    have hsmall : (n.primeFactors.filter (fun p => ¬ y < p)).card ≤ y + 1 := by
      calc _ ≤ (range (y + 1)).card := by
            apply card_le_card
            intro p hp
            have := (mem_filter.mp hp).2
            rw [mem_range]
            omega
        _ = y + 1 := card_range _
    omega
  · calc y ^ (n.primeFactors.filter (fun p => y < p)).card
        ≤ ∏ p ∈ n.primeFactors.filter (fun p => y < p), p :=
          pow_card_le_prod _ _ _ (fun p hp => (mem_filter.mp hp).2.le)
      _ ≤ ∏ p ∈ n.primeFactors, p := by
          apply Nat.le_of_dvd
          · apply prod_pos
            intro p hp
            exact (Nat.prime_of_mem_primeFactors hp).pos
          · exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

/-- Rankin bound with exponent one for the divisors above `B`, uniformly in `0 < n ≤ N`. -/
lemma rankin_tail {n N j : ℕ} (hn : n ≠ 0) (hnN : n ≤ N) (hj : 0 < j) {B : ℝ} (hB : 0 < B) :
    ∑ d ∈ n.divisors.filter (fun d : ℕ => B < (d : ℝ)), hWeight d ≤
      6 ^ (6 ^ j + 1) * (N : ℝ) ^ ((j : ℝ)⁻¹) / B := by
  set m := (n.primeFactors.filter (fun p => 6 ^ j < p)).card with hm
  obtain ⟨h1, h2⟩ := card_primeFactors_split hn (6 ^ j)
  have h6 : (6 : ℝ) ^ n.primeFactors.card ≤ 6 ^ (6 ^ j + 1) * 6 ^ m := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) h1
  have hpow : ((6 : ℝ) ^ m) ^ j ≤ N := by
    have e : (6 ^ m) ^ j = (6 ^ j) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    have : ((6 ^ m) ^ j : ℕ) ≤ N := by rw [e]; exact h2.trans hnN
    exact_mod_cast this
  have h6m : (6 : ℝ) ^ m ≤ (N : ℝ) ^ ((j : ℝ)⁻¹) := by
    have := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ (j : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hj.ne'] at this
  calc ∑ d ∈ n.divisors.filter (fun d : ℕ => B < (d : ℝ)), hWeight d
      ≤ ∑ d ∈ n.divisors.filter (fun d : ℕ => B < (d : ℝ)), hWeight d * d / B := by
        apply sum_le_sum
        intro d hd
        have hBd : B < d := (mem_filter.mp hd).2
        have hW := hW_nonneg d
        rw [mul_div_assoc]
        have : 1 ≤ (d : ℝ) / B := by rw [le_div_iff₀ hB]; linarith
        nlinarith
    _ ≤ ∑ d ∈ n.divisors, hWeight d * d / B := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro d _ _
        have := hW_nonneg d
        positivity
    _ = (∑ d ∈ n.divisors, hWeight d * d) / B := by rw [sum_div]
    _ ≤ 6 ^ n.primeFactors.card / B := by
        gcongr
        exact sum_hW_mul_le hn
    _ ≤ 6 ^ (6 ^ j + 1) * 6 ^ m / B := by gcongr
    _ ≤ 6 ^ (6 ^ j + 1) * (N : ℝ) ^ ((j : ℝ)⁻¹) / B := by gcongr

end

end Goldbach.LkG
