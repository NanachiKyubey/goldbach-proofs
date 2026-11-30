import Mathlib

theorem Conjectures.Cuts.Taskaed01bbd716671cb69d572fd : (∀ (x1 : ℤ), (∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ (↑x2 : ℤ) + (↑x3 : ℤ) = (2 : ℤ) * x1 ∧ |(↑x2 : ℤ) - (↑x3 : ℤ)| ^ (3 : ℕ) ≤ ((2 : ℤ) * x1) ^ (2 : ℕ)) ↔ ∃ (x2 : ℤ), (0 : ℤ) ≤ x2 ∧ (2 : ℤ) ≤ x1 - x2 ∧ Nat.Prime (x1 - x2).toNat ∧ Nat.Prime (x1 + x2).toNat ∧ (2 : ℤ) * x2 ^ (3 : ℕ) ≤ x1 ^ (2 : ℕ)) := by
  intro center
  constructor
  · rintro ⟨p, q, hp, hq, hsum, hgap⟩
    by_cases h : (p : ℤ) ≤ q
    · have hlo : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      have hd : |(p : ℤ) - q| = 2 * (center - p) := by
        rw [abs_of_nonpos (by omega)]
        omega
      rw [hd] at hgap
      refine ⟨center - p, by omega, by omega, ?_, ?_, ?_⟩
      · simpa only [show center - (center - (p : ℤ)) = p by omega, Int.toNat_natCast] using hp
      · simpa only [show center + (center - (p : ℤ)) = q by omega, Int.toNat_natCast] using hq
      · nlinarith only [hgap]
    · have hlo : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
      have hd : |(p : ℤ) - q| = 2 * (center - q) := by
        rw [abs_of_nonneg (by omega)]
        omega
      rw [hd] at hgap
      refine ⟨center - q, by omega, by omega, ?_, ?_, ?_⟩
      · simpa only [show center - (center - (q : ℤ)) = q by omega, Int.toNat_natCast] using hq
      · simpa only [show center + (center - (q : ℤ)) = p by omega, Int.toNat_natCast] using hp
      · nlinarith only [hgap]
  · rintro ⟨d, hd, hlo, hp, hq, hgap⟩
    refine ⟨(center - d).toNat, (center + d).toNat, hp, hq, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      omega
    · rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      rw [show center - d - (center + d) = -(2 * d) by omega, abs_neg,
        abs_of_nonneg (by omega)]
      nlinarith only [hgap]
