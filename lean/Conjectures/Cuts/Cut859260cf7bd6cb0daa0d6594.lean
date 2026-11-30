import Mathlib

-- child 1 zh: 子命题①：双因子窗右四分之一段的左半 Icc (X+X/2+1) (X+5X/8) 上，例外计数 ≤ (1/8)·X^(1−δ)。
-- child 1 en: Child 1: on Icc (X+X/2+1) (X+5X/8) inside the two-factor window's right quarter, the exception count is at most (1/8)*X^(1-delta).
-- child 2 zh: 子命题②：其余 Icc (X+5X/8+1) (X+3X/4) 上同一计数 ≤ (1/8)·X^(1−δ)。
-- child 2 en: Child 2: the same bound holds on Icc (X+5X/8+1) (X+3X/4).

theorem Conjectures.Cuts.Cut859260cf7bd6cb0daa0d6594
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc (X + X/2 + 1) (X + 5*X/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card:ℝ) ≤ (1/8)*(X:ℝ)^(1-δ))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc (X + 5*X/8 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card:ℝ) ≤ (1/8)*(X:ℝ)^(1-δ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (↑{x5 ∈ Finset.Icc (x3 + x3 / (2 : ℕ) + (1 : ℕ)) (x3 + (3 : ℕ) * x3 / (4 : ℕ)) | x5 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧ (∃ x7 ∈ Finset.range (x6 + (3 : ℕ)), ∃ x8 ∈ Finset.range (x6 + (3 : ℕ)), Nat.Prime x7 ∧ Nat.Prime x8 ∧ x7 * x8 = x6 + (2 : ℕ) ∧ x7 ^ (5 : ℕ) ≤ x6 + (2 : ℕ) ∧ x6 + (2 : ℕ) ≤ x7 ^ (6 : ℕ)) ∧ ∃ x7 ∈ Finset.range (x5 - x6 + (3 : ℕ)), ∃ x8 ∈ Finset.range (x5 - x6 + (3 : ℕ)), Nat.Prime x7 ∧ Nat.Prime x8 ∧ x7 * x8 = x5 - x6 + (2 : ℕ) ∧ x7 ^ (5 : ℕ) ≤ x5 - x6 + (2 : ℕ) ∧ x5 - x6 + (2 : ℕ) ≤ x7 ^ (6 : ℕ)}.card : ℝ) ≤ (1 / 4 : ℝ) * (↑x3 : ℝ) ^ ((1 : ℝ) - x1)) := by
  classical
  obtain ⟨δ₁, hδ₁, hδ₁u, T₁, hT₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂u, T₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, max (max T₁ T₂) 1, ?_⟩
  intro X hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast le_trans (le_max_right (max T₁ T₂) 1) hX
  have hXt1 : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hXt2 : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  have hunion : Finset.Icc (X + X/2 + 1) (X + 3*X/4) = Finset.Icc (X + X/2 + 1) (X + 5*X/8) ∪ Finset.Icc (X + 5*X/8 + 1) (X + 3*X/4) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit2 : (Finset.Icc (X + X/2 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))
      = (Finset.Icc (X + X/2 + 1) (X + 5*X/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6))) ∪ (Finset.Icc (X + 5*X/8 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc (X + X/2 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card
      ≤ ((Finset.Icc (X + X/2 + 1) (X + 5*X/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card + ((Finset.Icc (X + 5*X/8 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card := by
    rw [hsplit2]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc (X + X/2 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ)
      ≤ (((Finset.Icc (X + X/2 + 1) (X + 5*X/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ) + (((Finset.Icc (X + 5*X/8 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ) := by
    exact_mod_cast hcard
  have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc (X + X/2 + 1) (X + 5*X/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ) ≤ (1/8)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1/8)
    linarith [le_trans b1 hle]
  have c2 : (((Finset.Icc (X + 5*X/8 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ) ≤ (1/8)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1/8)
    linarith [le_trans b2 hle]
  linarith [hR, c1, c2]
