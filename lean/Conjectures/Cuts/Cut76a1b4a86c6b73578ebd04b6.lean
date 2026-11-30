import Mathlib

-- child 1 zh: 子命题①：在区间 (X+X/3, X+2X/3] 上，互素移位陈素数例外计数 ≤ (1/2)·(2X)^(1−δ)。
-- child 1 en: Child 1: on (X+X/3, X+2X/3], the coprime shift-product Chen exception count is at most (1/2)*(2X)^(1-delta).
-- child 2 zh: 子命题②：在区间 (X+2X/3, 2X] 上，同一例外计数 ≤ (1/2)·(2X)^(1−δ)。
-- child 2 en: Child 2: on (X+2X/3, 2X], the same exception count is at most (1/2)*(2X)^(1-delta).

theorem Conjectures.Cuts.Cut76a1b4a86c6b73578ebd04b6
    (h₁ : ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc (X + X/3 + 1) (X + 2*X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card:ℝ)≤C*(X:ℝ)^(1-δ))
    (h₂ : ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc (X + 2*X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) :
    (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (3 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (x7 + (2 : ℕ)).Coprime (x6 - x7 + (2 : ℕ))}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  classical
  obtain ⟨δ₁, C₁, hδ₁, hδ₁u, hC₁, T₁, hT₁⟩ := h₁
  obtain ⟨δ₂, C₂, hδ₂, hδ₂u, hC₂, T₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, C₁ + C₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, by linarith, max (max T₁ T₂) 12, ?_⟩
  intro X hX
  have hXT : 12 ≤ X := le_trans (le_max_right (max T₁ T₂) 12) hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXt1 : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 12)) hX
  have hXt2 : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 12)) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  have hunion : Finset.Icc (X + X/3 + 1) (2*X) = Finset.Icc (X + X/3 + 1) (X + 2*X/3) ∪ Finset.Icc (X + 2*X/3 + 1) (2*X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))
      = (Finset.Icc (X + X/3 + 1) (X + 2*X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2))) ∪ (Finset.Icc (X + 2*X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card
      ≤ ((Finset.Icc (X + X/3 + 1) (X + 2*X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card + ((Finset.Icc (X + 2*X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card : ℝ)
      ≤ (((Finset.Icc (X + X/3 + 1) (X + 2*X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card : ℝ) + (((Finset.Icc (X + 2*X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card : ℝ) := by
    exact_mod_cast hcard
  have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc (X + X/3 + 1) (X + 2*X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card : ℝ) ≤ C₁ * (X:ℝ)^(1-min δ₁ δ₂) := le_trans b1 (mul_le_mul_of_nonneg_left e1 (le_of_lt hC₁))
  have c2 : (((Finset.Icc (X + 2*X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (p+2).Coprime ((n-p)+2)))).card : ℝ) ≤ C₂ * (X:ℝ)^(1-min δ₁ δ₂) := le_trans b2 (mul_le_mul_of_nonneg_left e2 (le_of_lt hC₂))
  have hid : (C₁ + C₂) * (X:ℝ)^(1-min δ₁ δ₂) = C₁ * (X:ℝ)^(1-min δ₁ δ₂) + C₂ * (X:ℝ)^(1-min δ₁ δ₂) := by ring
  linarith [hR, c1, c2, hid]
