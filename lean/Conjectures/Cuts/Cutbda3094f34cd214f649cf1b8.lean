import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- The module name is an unassigned local preview of a reduction.
theorem Conjectures.Cuts.Cutbda3094f34cd214f649cf1b8 :
  (∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∀ (x5 x6 : ℕ), x5 ≤ (4 : ℕ) * x6 → (4 : ℕ) * x6 ≤ (3 : ℕ) * x5 → ↑{x9 ∈ {x9 ∈ Finset.Ico ((2 : ℕ) ^ x5 / (4 : ℕ)) ((2 : ℕ) ^ x5 / (2 : ℕ)) | (∀ x10 < x5, x9 / (2 : ℕ) ^ x10 % (2 : ℕ) ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / (2 : ℕ) ^ x10 % (2 : ℕ) = (1 : ℕ)}.card = x6} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x4 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico ((2 : ℕ) ^ x5 / (4 : ℕ)) ((2 : ℕ) ^ x5 / (2 : ℕ)) | (∀ x10 < x5, x9 / (2 : ℕ) ^ x10 % (2 : ℕ) ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / (2 : ℕ) ^ x10 % (2 : ℕ) = (1 : ℕ)}.card = x6}.card) ^ ((1 : ℝ) - x3)) →
  (∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∀ (x5 x6 : ℕ), x5 ≤ (4 : ℕ) * x6 → (4 : ℕ) * x6 ≤ (3 : ℕ) * x5 → ↑{x9 ∈ {x9 ∈ Finset.Ico ((3 : ℕ) ^ x5 / (4 : ℕ)) ((3 : ℕ) ^ x5 / (2 : ℕ)) | (∀ x10 < x5, x9 / (3 : ℕ) ^ x10 % (3 : ℕ) ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / (3 : ℕ) ^ x10 % (3 : ℕ) = (1 : ℕ)}.card = x6} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x4 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico ((3 : ℕ) ^ x5 / (4 : ℕ)) ((3 : ℕ) ^ x5 / (2 : ℕ)) | (∀ x10 < x5, x9 / (3 : ℕ) ^ x10 % (3 : ℕ) ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / (3 : ℕ) ^ x10 % (3 : ℕ) = (1 : ℕ)}.card = x6}.card) ^ ((1 : ℝ) - x3)) →
  (∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∀ (x5 x6 : ℕ), x5 ≤ (4 : ℕ) * x6 → (4 : ℕ) * x6 ≤ (3 : ℕ) * x5 → ↑{x9 ∈ {x9 ∈ Finset.Ico ((4 : ℕ) ^ x5 / (4 : ℕ)) ((4 : ℕ) ^ x5 / (2 : ℕ)) | (∀ x10 < x5, x9 / (4 : ℕ) ^ x10 % (4 : ℕ) ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / (4 : ℕ) ^ x10 % (4 : ℕ) = (1 : ℕ)}.card = x6} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x4 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico ((4 : ℕ) ^ x5 / (4 : ℕ)) ((4 : ℕ) ^ x5 / (2 : ℕ)) | (∀ x10 < x5, x9 / (4 : ℕ) ^ x10 % (4 : ℕ) ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / (4 : ℕ) ^ x10 % (4 : ℕ) = (1 : ℕ)}.card = x6}.card) ^ ((1 : ℝ) - x3)) →
  (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∀ (x5 x6 : ℕ), x5 ≤ (4 : ℕ) * x6 → (4 : ℕ) * x6 ≤ (3 : ℕ) * x5 → ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x5 / (4 : ℕ)) (x1 ^ x5 / (2 : ℕ)) | (∀ x10 < x5, x9 / x1 ^ x10 % x1 ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / x1 ^ x10 % x1 = (1 : ℕ)}.card = x6} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x4 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x5 / (4 : ℕ)) (x1 ^ x5 / (2 : ℕ)) | (∀ x10 < x5, x9 / x1 ^ x10 % x1 ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / x1 ^ x10 % x1 = (1 : ℕ)}.card = x6}.card) ^ ((1 : ℝ) - x3)) := by
  classical
  intro two three four b hb
  by_cases hb2 : b = 2
  · subst b; exact two
  by_cases hb3 : b = 3
  · subst b; exact three
  by_cases hb4 : b = 4
  · subst b; exact four
  have h5 : 5 ≤ b := by omega
  have hpos : 0 < b := by omega
  -- Strip the low digit. This proves the bound without evaluating b to a numeral.
  have dbound (k : ℕ) : ∀ n : ℕ, n < b ^ k →
      (∀ i < k, n / b ^ i % b ≤ 1) → 4 * n + 1 ≤ b ^ k := by
    induction k with
    | zero =>
      intro n hn _
      simp only [pow_zero] at hn ⊢
      omega
    | succ k ih =>
      intro n hn digs
      have hq : n / b < b ^ k := (Nat.div_lt_iff_lt_mul hpos).2 (by simpa [pow_succ] using hn)
      have hqd (i : ℕ) (hi : i < k) : (n / b) / b ^ i % b ≤ 1 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact digs (i+1) (by omega)
      have hlast : n % b ≤ 1 := by simpa using digs 0 (Nat.zero_lt_succ k)
      have hsmall : 4 * (n % b) + 1 ≤ b := by omega
      calc
        4*n + 1 = (4*(n/b))*b + (4*(n % b)+1) := by
          calc
            4*n + 1 = 4*(n % b + b*(n/b))+1 := by rw [Nat.mod_add_div]
            _ = _ := by ring
        _ ≤ (4*(n/b)+1)*b := by
          rw [Nat.add_mul, one_mul]
          exact Nat.add_le_add_left hsmall _
        _ ≤ b^(k+1) := by simpa only [pow_succ] using Nat.mul_le_mul_right b (ih (n/b) hq hqd)
  refine ⟨1/2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro k j _ _
  have small (S : Finset ℕ) (hs : ∀ n ∈ S, b^k/4 ≤ n ∧ n < b^k ∧ (∀ i < k, n / b^i % b ≤ 1)) :
      (S.card : ℝ) ≤ 1 := by
    have hsub : S ⊆ {b^k/4} := by
      intro n hn
      obtain ⟨hl, hu, digits⟩ := hs n hn
      have hd := dbound k n hu digits
      exact Finset.mem_singleton.mpr (by omega)
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    exact_mod_cast hc
  refine (small _ ?_).trans ?_
  · intro n hn
    obtain ⟨hI,digits,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hI
    exact ⟨hl, lt_of_lt_of_le hu (Nat.div_le_self _ _), digits⟩
  · rw [one_mul]
    exact Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)
