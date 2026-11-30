import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Prime.Int

open Finset ArithmeticFunction

namespace APCoprimeEulerLoss

/-- Each prime dividing the modulus contributes once for each of its positive powers ≤ X. -/
theorem noncoprime_sum_eq (q X : ℕ) (hq : 0 < q) (hX : 0 < X) :
    (∑ m ∈ (range (X + 1)).filter (fun m => ¬ Nat.Coprime m q), vonMangoldt m) =
      ∑ p ∈ q.primeFactors, (Nat.log p X : ℝ) * Real.log (p : ℝ) := by
  let powers (p : ℕ) := (Icc 1 (Nat.log p X)).image (fun k : ℕ => p ^ k)
  calc
    _ = ∑ m ∈ q.primeFactors.biUnion powers, vonMangoldt m := by
      refine (sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)).symm
      · obtain ⟨p, hp, hpow⟩ := mem_biUnion.mp hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hpow
        obtain ⟨hkpos, hkle⟩ := mem_Icc.mp hk
        have pp := Nat.prime_of_mem_primeFactors hp
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.pow_le_of_le_log hX.ne' hkle)), ?_⟩
        intro hc
        exact pp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff hkpos p q).mp hc)
          (Nat.dvd_of_mem_primeFactors hp)
      · obtain ⟨hmrange, hnc⟩ := mem_filter.mp hm
        apply vonMangoldt_eq_zero_iff.mpr
        intro hpow
        obtain ⟨p, k, pp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpow
        have hd : p ∣ q := by
          by_contra hnd
          exact hnc ((Nat.coprime_pow_left_iff hk p q).mpr (pp.coprime_iff_not_dvd.mpr hnd))
        have hle := Nat.le_of_lt_succ (mem_range.mp hmrange)
        exact hnot (mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨pp, hd, hq.ne'⟩,
          mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le pp.one_lt hle⟩, rfl⟩⟩)
    _ = ∑ p ∈ q.primeFactors, ∑ m ∈ powers p, vonMangoldt m := by
      apply sum_biUnion
      intro p hp r hr hne
      apply Finset.disjoint_left.mpr
      intro m hpm hrm
      obtain ⟨i, hi, hpi⟩ := mem_image.mp hpm
      obtain ⟨j, hj, hrj⟩ := mem_image.mp hrm
      exact hne ((Nat.prime_of_mem_primeFactors hp).pow_inj' (Nat.prime_of_mem_primeFactors hr)
        (Nat.ne_of_gt (mem_Icc.mp hi).1) (Nat.ne_of_gt (mem_Icc.mp hj).1) (hpi.trans hrj.symm)).1
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      unfold powers
      rw [sum_image (fun a _ b _ hab => Nat.pow_right_injective pp.two_le hab)]
      calc
        _ = ∑ _k ∈ Icc 1 (Nat.log p X), Real.log (p : ℝ) := by
          apply sum_congr rfl
          intro k hk
          rw [vonMangoldt_apply_pow (Nat.ne_of_gt (mem_Icc.mp hk).1), vonMangoldt_apply_prime pp]
        _ = _ := by simp

/-- Removing terms not coprime to q costs at most one log X for each distinct prime divisor. -/
theorem ap_coprime_euler_loss :
    ∀ q X : ℕ, 0 < q → 2 ≤ X →
      (∑ m ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt m) -
      (∑ m ∈ (Finset.range (X + 1)).filter (fun m => Nat.Coprime m q), ArithmeticFunction.vonMangoldt m) ≤
      (q.primeFactors.card : ℝ) * Real.log (X : ℝ) := by
  intro q X hq hX
  have hpos : 0 < X := by omega
  calc
    _ = ∑ m ∈ (range (X + 1)).filter (fun m => ¬ Nat.Coprime m q), vonMangoldt m := by
      exact sub_eq_iff_eq_add.mpr
        (sum_filter_not_add_sum_filter (range (X + 1)) (fun m => Nat.Coprime m q) (fun m => vonMangoldt m)).symm
    _ = ∑ p ∈ q.primeFactors, (Nat.log p X : ℝ) * Real.log (p : ℝ) := noncoprime_sum_eq q X hq hpos
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log (X : ℝ) := by
      apply sum_le_sum
      intro p hp
      refine Real.le_log_of_pow_le (mod_cast (Nat.prime_of_mem_primeFactors hp).pos) ?_
      exact_mod_cast Nat.pow_log_le_self p hpos.ne'
    _ = _ := by simp

end APCoprimeEulerLoss

theorem Conjectures.Cuts.Task4b6310b7112755a68eec1c95 : (∀ (x1 x2 : ℕ), (0 : ℕ) < x1 → (2 : ℕ) ≤ x2 → ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)) with x5.Coprime x1, ArithmeticFunction.vonMangoldt x5 ≤ ↑x1.primeFactors.card * Real.log ↑x2) := APCoprimeEulerLoss.ap_coprime_euler_loss
