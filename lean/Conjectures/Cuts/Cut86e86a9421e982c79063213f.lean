import Mathlib

-- child 1 zh: 子命题①：强制三因子右四分之一段的左半 Icc (X/2+1) (5X/8) 上，例外计数 ≤ C·X^(1−1/10000)。
-- child 1 en: Child 1: on Icc (X/2+1) (5X/8) inside the forced-three-factor right quarter, the exception count is at most C*X^(1-1/10000).
-- child 2 zh: 子命题②：其余 Icc (5X/8+1) (3X/4) 上同一定界。
-- child 2 en: Child 2: the same bound holds on Icc (5X/8+1) (3X/4).

theorem Conjectures.Cuts.Cut86e86a9421e982c79063213f
    (h₁ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc (X/2 + 1) (5*X/8)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ)))
    (h₂ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ↑{x4 ∈ Finset.Icc (x2 / (2 : ℕ) + (1 : ℕ)) ((3 : ℕ) * x2 / (4 : ℕ)) | Even x4 ∧ ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)), ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧ ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧ ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x1 * ↑x2 ^ ((1 : ℝ) - (1 / 10000 : ℝ))) := by
  classical
  obtain ⟨C₁, hC₁, hT₁⟩ := h₁
  obtain ⟨C₂, hC₂, hT₂⟩ := h₂
  refine ⟨C₁ + C₂ + 100, by linarith, ?_⟩
  intro X hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hb : (1:ℝ) ≤ (X:ℝ)^(1-(1/10000 : ℝ)) := by
    have h0 : (0:ℝ) ≤ (1-(1/10000 : ℝ)) := by norm_num
    have := Real.rpow_le_rpow_of_exponent_le hX1 h0
    simpa using this
  by_cases h8 : 8 ≤ X
  · have b1 := hT₁ X hX
    have b2 := hT₂ X hX
    have hunion : Finset.Icc (X/2 + 1) (3*X/4) = Finset.Icc (X/2 + 1) (5*X/8) ∪ Finset.Icc (5*X/8 + 1) (3*X/4) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hsplit : (Finset.Icc (X/2 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))
        = (Finset.Icc (X/2 + 1) (5*X/8)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2))) ∪ (Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2))) := by
      rw [hunion, Finset.filter_union]
    have hcard : ((Finset.Icc (X/2 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card
        ≤ ((Finset.Icc (X/2 + 1) (5*X/8)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card + ((Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card := by
      rw [hsplit]
      exact Finset.card_union_le _ _
    have hR : (((Finset.Icc (X/2 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ)
        ≤ (((Finset.Icc (X/2 + 1) (5*X/8)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) + (((Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) := by
      exact_mod_cast hcard
    linarith [hR, b1, b2]
  · have hXlt : X < 8 := by omega
    have hcard8 : ((Finset.Icc (X/2 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card ≤ 8 := by
      have hsub := Finset.filter_subset (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2))) (Finset.Icc (X/2 + 1) (3*X/4))
      have hle := Finset.card_le_card hsub
      have h2 : (Finset.Icc (X/2 + 1) (3*X/4)).card ≤ 4 := by
        rw [Nat.card_Icc]
        omega
      omega
    have hR8 : (((Finset.Icc (X/2 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ 8 := by exact_mod_cast hcard8
    have hCpos : (0:ℝ) < C₁ + C₂ + 100 := by linarith
    have hC : (8:ℝ) ≤ (C₁ + C₂ + 100) * (X:ℝ)^(1-(1/10000 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hb (le_of_lt hCpos)
      have h1 : (C₁ + C₂ + 100) * 1 = C₁ + C₂ + 100 := by ring
      linarith [this, h1]
    linarith [hR8, hC]
