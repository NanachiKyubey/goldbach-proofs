import Mathlib

-- child 1 zh: 偶数上界 x2 再按模 8 细分：x2 是 8 的倍数时，2*x2^6 的哥德巴赫表示个数为正。
-- child 1 en: Refining the even upper bound x2 modulo 8: when x2 is a multiple of 8, the number of Goldbach representations of 2*x2^6 is positive.
-- child 2 zh: 偶数上界 x2 再按模 8 细分：x2 除以 8 余 4 时，2*x2^6 的哥德巴赫表示个数为正。
-- child 2 en: Refining the even upper bound x2 modulo 8: when x2 leaves remainder 4 modulo 8, the number of Goldbach representations of 2*x2^6 is positive.
theorem Conjectures.Cuts.Cut25552c1cc2a4557273c65242
    (h₁ :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (0 : ℕ) → x2 % (4 : ℕ) = (0 : ℕ) → x2 % (8 : ℕ) = (0 : ℕ) →
        (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card)
    (h₂ :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (0 : ℕ) → x2 % (4 : ℕ) = (0 : ℕ) → x2 % (8 : ℕ) = (4 : ℕ) →
        (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (0 : ℕ) → x2 % (4 : ℕ) = (0 : ℕ) → (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card) := by
  obtain ⟨N0, h0⟩ := h₁
  obtain ⟨N4, h4⟩ := h₂
  refine ⟨max N0 N4, fun n hn he hquad => ?_⟩
  have hlt : n % (8 : ℕ) < 8 := Nat.mod_lt _ (by decide)
  by_cases h8 : n % (8 : ℕ) = (0 : ℕ)
  · exact h0 n ((le_max_left N0 N4).trans hn) he hquad h8
  · have h84 : n % (8 : ℕ) = (4 : ℕ) := by omega
    exact h4 n ((le_max_right N0 N4).trans hn) he hquad h84
