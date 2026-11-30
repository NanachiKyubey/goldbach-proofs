import Mathlib

/- Cut of L-goldbach-cut-39a7c9bfd1028e263cc3e532.

   The frozen target asks every admissible target either for a Goldbach pair or for two
   high-segment semiprime representations with different prime summands.  The cut splits
   that disjunction into its existence half and its multiplicity half.

   child 1 zh: 对 D* 内每个非哥德巴赫的 n，存在至少一条高段半素数表示 n = p + r*v，
               其中 p、r、v 均为素数，r < v，r 不整除 n，且 r^3 > n。
   child 1 en: Every non-Goldbach target in the range admits at least one high-segment
               representation n = p + r*v with p, r, v prime, r < v, r not dividing n
               and r^3 > n.

   child 2 zh: 对此类 n，若已给定一条上述表示，则还存在第二条表示，其素数加数 p
               与第一条不同。
   child 2 en: For such an n, given any one such representation, a second representation
               exists whose prime summand differs from the given one. -/

theorem Conjectures.Cuts.Cut6f8d27190b160d9b93afff47
    (hp1 : ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n →
      (n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
      ¬ (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = n) →
      ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ),
        Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬ x6 ∣ n ∧ n < x6 ^ (3 : ℕ) ∧
          n = x5 + x6 * x7)
    (hp2 : ∀ (n : ℕ) (x5 : ℕ) (x6 : ℕ) (x7 : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n →
      (n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
      ¬ (∃ (y5 : ℕ) (y6 : ℕ), Nat.Prime y5 ∧ Nat.Prime y6 ∧ y5 + y6 = n) →
      (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬ x6 ∣ n ∧ n < x6 ^ (3 : ℕ) ∧
        n = x5 + x6 * x7) →
      ∃ (x8 : ℕ) (x9 : ℕ) (x10 : ℕ),
        x5 ≠ x8 ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬ x9 ∣ n ∧
          n < x9 ^ (3 : ℕ) ∧ n = x8 + x9 * x10) :
    (∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1) ∨ ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x10) := by
  intro x1 hbig h30 hExp
  by_cases hG : ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1
  · exact Or.inl hG
  · obtain ⟨x5, x6, x7, h5, h6, h7, hlt, hnd, hpow, heq⟩ := hp1 x1 hbig h30 hExp hG
    have hone : Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬ x6 ∣ x1 ∧
        x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7 := ⟨h5, h6, h7, hlt, hnd, hpow, heq⟩
    obtain ⟨x8, x9, x10, hne, g8, g9, g10, glt, gnd, gpow, geq⟩ := hp2 x1 x5 x6 x7 hbig h30 hExp hG hone
    exact Or.inr ⟨x5, x6, x7, x8, x9, x10, hne, hone, g8, g9, g10, glt, gnd, gpow, geq⟩