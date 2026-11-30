import Mathlib

/-!
Imprimitive character difference bound.

χ and its primitive character χ* agree on n coprime to q. Otherwise χ(n) = 0, and
χ*(n) ≠ 0 forces n coprime to the conductor f. If moreover Λ(n) ≠ 0, then n is a power of a
prime p with p ∣ q and p ∤ f, hence p ∣ q / f. Since ‖χ*(n)‖ ≤ 1, the difference is at most
the Λ-mass on powers of primes dividing q / f, and each such prime contributes at most
log of its largest power up to N, which is at most log x.
-/

namespace Conjectures.Cuts.Taskdfe0792554c468bc87ae172aAux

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

end Conjectures.Cuts.Taskdfe0792554c468bc87ae172aAux

theorem Conjectures.Cuts.Taskdfe0792554c468bc87ae172a : (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (1 : ℝ) ≤ x1 → ‖∑ x6 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x6) * x4 ↑x6 - ∑ x6 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x6) * x4.primitiveCharacter ↑x6‖ ≤ ↑(x2 / x4.conductor).primeFactors.card * Real.log x1) := by
  intro x q _ χ hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hNpos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hNx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have hlogN : Real.log (⌊x⌋₊ : ℕ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hNpos) hNx
  have hfq : χ.conductor ∣ q := χ.conductor_dvd_level
  have hq0 : q ≠ 0 := NeZero.ne q
  have hquot : q / χ.conductor ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hfq
    rw [h, zero_mul] at this
    exact hq0 this.symm
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ n
          - (ArithmeticFunction.vonMangoldt n : ℂ) * χ.primitiveCharacter n‖
        ≤ ∑ p ∈ (q / χ.conductor).primeFactors,
            (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) := by
    intro n _
    have hnn : ∀ r : ℕ, 0 ≤ (if r ∣ n then ArithmeticFunction.vonMangoldt n else 0) := by
      intro r
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_refl 0
    have hsumnn : 0 ≤ ∑ p ∈ (q / χ.conductor).primeFactors,
        (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) :=
      Finset.sum_nonneg fun r _ => hnn r
    by_cases hc : n.Coprime q
    · have hic : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
      have heq := χ.primitiveCharacter_apply_of_isCoprime hic
      simp only [Int.cast_natCast] at heq
      rw [heq, sub_self, norm_zero]
      exact hsumnn
    · have hu : ¬ IsUnit (n : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h)
      rw [MulChar.map_nonunit _ hu, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      by_cases hcf : n.Coprime χ.conductor
      · obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        have hpf : ¬ p ∣ χ.conductor := fun h =>
          hp.not_dvd_one (by rw [← hcf.gcd_eq_one]; exact Nat.dvd_gcd hpn h)
        have hpquot : p ∣ q / χ.conductor := by
          have hmul : q = χ.conductor * (q / χ.conductor) := (Nat.mul_div_cancel' hfq).symm
          rw [hmul] at hpq
          rcases (Nat.Prime.dvd_mul hp).mp hpq with h | h
          · exact absurd h hpf
          · exact h
        have hmem : p ∈ (q / χ.conductor).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hpquot, hquot⟩
        calc ArithmeticFunction.vonMangoldt n * ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖
            ≤ ArithmeticFunction.vonMangoldt n * 1 :=
              mul_le_mul_of_nonneg_left (χ.primitiveCharacter.norm_le_one _)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) := by simp [hpn]
          _ ≤ ∑ r ∈ (q / χ.conductor).primeFactors,
                (if r ∣ n then ArithmeticFunction.vonMangoldt n else 0) :=
              Finset.single_le_sum
                (f := fun r => if r ∣ n then ArithmeticFunction.vonMangoldt n else 0)
                (fun r _ => hnn r) hmem
      · have hu' : ¬ IsUnit (n : ZMod χ.conductor) := fun h =>
          hcf ((ZMod.isUnit_iff_coprime n χ.conductor).mp h)
        rw [MulChar.map_nonunit _ hu', norm_zero, mul_zero]
        exact hsumnn
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  calc ∑ p ∈ (q / χ.conductor).primeFactors, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0)
      ≤ ∑ p ∈ (q / χ.conductor).primeFactors, Real.log x := by
        apply Finset.sum_le_sum
        intro p hp
        exact (Conjectures.Cuts.Taskdfe0792554c468bc87ae172aAux.prime_part_le p ⌊x⌋₊
          (Nat.prime_of_mem_primeFactors hp) hNpos.ne').trans hlogN
    _ = ((q / χ.conductor).primeFactors.card : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]
