import Mathlib

/-!
Imprimitive principal-character loss.

The difference between the twisted and untwisted von Mangoldt sums is the Λ-mass on
n ≤ y not coprime to d. Such n with Λ(n) ≠ 0 are powers of a prime p dividing d, and for
each prime p the mass of its powers up to N is at most the sum of Λ over the divisors of
the largest power p^a ≤ N, which equals log p^a ≤ log N.
-/

namespace Conjectures.Cuts.Taske6f794747559aa8949538c2cAux

open Finset

theorem prime_part_le (p N : ℕ) (hp : p.Prime) (hN : N ≠ 0) :
    ∑ n ∈ Icc 1 N, (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0)
      ≤ Real.log N := by
  have hsum : ∑ n ∈ Icc 1 N, (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0)
      ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_filter, ← Finset.sum_filter_ne_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨_, h2⟩, hpn⟩, hne⟩ := hn
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
      obtain ⟨q, k, hq, _, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpn)
      rw [← hpq] at h2 ⊢
      rw [Nat.mem_divisors]
      exact ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt h2), pow_ne_zero _ hp.ne_zero⟩
    · intro _ _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  rw [ArithmeticFunction.vonMangoldt_sum] at hsum
  refine hsum.trans ?_
  have h1 : 0 < p ^ Nat.log p N := pow_pos hp.pos _
  have h2 : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p hN
  exact Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)

end Conjectures.Cuts.Taske6f794747559aa8949538c2cAux

theorem Conjectures.Cuts.Taske6f794747559aa8949538c2c : (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2], 73.2 ≤ x1 → ‖∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x5) * (1 : DirichletCharacter ℂ x2) ↑x5 - ∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x5)‖ ≤ ↑x2.primeFactors.card * Real.log x1) := by
  intro y d _ hy
  have h73 : (0 : ℝ) < 73.2 := by norm_num
  have hy0 : 0 < y := lt_of_lt_of_le h73 hy
  have hy1 : (1 : ℝ) ≤ y := by
    have : (1 : ℝ) ≤ 73.2 := by norm_num
    linarith
  have hNpos : 0 < ⌊y⌋₊ := Nat.floor_pos.mpr hy1
  have hNy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0.le
  have hlogN : Real.log (⌊y⌋₊ : ℕ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast hNpos) hNy
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ d) n
          - (ArithmeticFunction.vonMangoldt n : ℂ)‖
        ≤ ∑ p ∈ d.primeFactors,
            (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) := by
    intro n _
    have hnn : ∀ q : ℕ, 0 ≤ (if q ∣ n then ArithmeticFunction.vonMangoldt n else 0) := by
      intro q
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_refl 0
    by_cases hc : n.Coprime d
    · have hu : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hc
      rw [MulChar.one_apply hu, mul_one, sub_self, norm_zero]
      exact Finset.sum_nonneg fun q _ => hnn q
    · have hu : ¬ IsUnit (n : ZMod d) := fun h => hc ((ZMod.isUnit_iff_coprime n d).mp h)
      rw [MulChar.map_nonunit _ hu, mul_zero, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, NeZero.ne d⟩
      calc ArithmeticFunction.vonMangoldt n
          = (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) := by simp [hpn]
        _ ≤ ∑ q ∈ d.primeFactors, (if q ∣ n then ArithmeticFunction.vonMangoldt n else 0) :=
          Finset.single_le_sum (f := fun q => if q ∣ n then ArithmeticFunction.vonMangoldt n else 0)
            (fun q _ => hnn q) hmem
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  calc ∑ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0)
      ≤ ∑ p ∈ d.primeFactors, Real.log y := by
        apply Finset.sum_le_sum
        intro p hp
        exact (Conjectures.Cuts.Taske6f794747559aa8949538c2cAux.prime_part_le p ⌊y⌋₊
          (Nat.prime_of_mem_primeFactors hp) hNpos.ne').trans hlogN
    _ = (d.primeFactors.card : ℝ) * Real.log y := by
        rw [Finset.sum_const, nsmul_eq_mul]
