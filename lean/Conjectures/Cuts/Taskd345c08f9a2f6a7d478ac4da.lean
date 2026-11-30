import Mathlib
import Conjectures.QuadraticPrimes.LeventCosineOrthogonality

theorem Conjectures.Cuts.Taskd345c08f9a2f6a7d478ac4da :
    (∀ (x1 : ℕ), ∑ x2 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) with Nat.Prime x2, ∑ x3 ∈ Finset.range ((2 : ℕ) * x1) with x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x1, ∑ x4 ∈ (Finset.range x2).erase (0 : ℕ), Real.cos ((2 : ℝ) * Real.pi * (↑x4 : ℝ) * (↑(x3 ^ (2 : ℕ) + (1 : ℕ)) : ℝ) / (↑x2 : ℝ)) + (↑(Finset.filter Nat.Prime (Finset.Ioc x1 ((2 : ℕ) * x1))).card : ℝ) * (↑{x2 ∈ Finset.range ((2 : ℕ) * x1) | x2 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x1}.card : ℝ) = ∑ x2 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) with Nat.Prime x2, ∑ x3 ∈ Finset.range ((2 : ℕ) * x1) with x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x1, if x3 ^ (2 : ℕ) + (1 : ℕ) = x2 then (↑x2 : ℝ) else (0 : ℝ)) := by
  intro X
  set P := Finset.filter Nat.Prime (Finset.Ioc X (2 * X))
  set N := {m ∈ Finset.range (2 * X) | m ^ 2 + 1 < 2 * X}
  have hcard : (P.card : ℝ) * (N.card : ℝ) = ∑ _p ∈ P, ∑ _n ∈ N, (1 : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hp_ioc : p ∈ Finset.Ioc X (2 * X) := (Finset.mem_filter.mp hp).1
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hXp : X < p := (Finset.mem_Ioc.mp hp_ioc).1
  have hn_lt : n ^ 2 + 1 < 2 * X := (Finset.mem_filter.mp hn).2
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_prime.pos
  let f : ℕ → ℝ := fun k => Real.cos (2 * Real.pi * (k : ℝ) * ((n ^ 2 + 1 : ℕ) : ℝ) / (p : ℝ))
  have hf0 : f 0 = 1 := by simp [f]
  have herase : (∑ k ∈ (Finset.range p).erase 0, f k) + 1 = ∑ k ∈ Finset.range p, f k := by
    rw [← hf0]
    exact Finset.sum_erase_add (Finset.range p) f h0_mem
  change (∑ k ∈ (Finset.range p).erase 0, f k) + 1 = _
  rw [herase]
  have hortho :
      (∑ k ∈ Finset.range p,
        Real.cos (2 * Real.pi * (k : ℝ) * (((n ^ 2 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (p : ℝ))) =
      if Nat.mod (n ^ 2 + 1) p = Nat.mod 0 p then (p : ℝ) else 0 :=
    Conjectures.QuadraticPrimes.LeventCosineOrthogonality p (n ^ 2 + 1) 0 hp_prime.pos
  have hsum_eq :
      (∑ k ∈ Finset.range p, f k) =
      ∑ k ∈ Finset.range p,
        Real.cos (2 * Real.pi * (k : ℝ) * (((n ^ 2 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (p : ℝ)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [f]
  rw [hsum_eq, hortho]
  have hdvd_mod : (p ∣ n ^ 2 + 1) ↔ Nat.mod (n ^ 2 + 1) p = 0 := Nat.dvd_iff_mod_eq_zero
  have hzero_mod : Nat.mod 0 p = 0 := Nat.zero_mod p
  have hdvd_iff : (Nat.mod (n ^ 2 + 1) p = Nat.mod 0 p) ↔ (n ^ 2 + 1 = p) := by
    rw [hzero_mod, ← hdvd_mod]
    constructor
    · rintro ⟨q, hq⟩
      have hq1 : q = 1 := by
        rcases eq_or_ne q 0 with rfl | hq0
        · omega
        · have hq_lt2 : q < 2 := by nlinarith
          omega
      rw [hq1, mul_one] at hq
      exact hq
    · rintro rfl
      exact dvd_rfl
  by_cases hnp : n ^ 2 + 1 = p
  · have hm : Nat.mod (n ^ 2 + 1) p = Nat.mod 0 p := hdvd_iff.mpr hnp
    rw [if_pos hm, if_pos hnp]
  · have hm : ¬ (Nat.mod (n ^ 2 + 1) p = Nat.mod 0 p) := fun h => hnp (hdvd_iff.mp h)
    rw [if_neg hm, if_neg hnp]
