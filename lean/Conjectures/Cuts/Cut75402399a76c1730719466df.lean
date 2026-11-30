import Mathlib

-- child 1 zh: 子命题①：高斯范数右四分之一段的左半 Icc (X/2+1) (5X/8) 上，例外计数 ≤ (1/8)·X^(1−δ)。
-- child 1 en: Child 1: on Icc (X/2+1) (5X/8) inside the Gaussian-norm right quarter, the exception count is at most (1/8)*X^(1-delta).
-- child 2 zh: 子命题②：其余 Icc (5X/8+1) (3X/4) 上同一计数 ≤ (1/8)·X^(1−δ)。
-- child 2 en: Child 2: the same bound holds on Icc (5X/8+1) (3X/4).

theorem Conjectures.Cuts.Cut75402399a76c1730719466df
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((Finset.Icc (X/2 + 1) (5*X/8)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/8)*(X : ℝ)^(1-δ))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/8)*(X : ℝ)^(1-δ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Icc (x3 / (2 : ℕ) + (1 : ℕ)) ((3 : ℕ) * x3 / (4 : ℕ)) | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6}.card ≤ (1 / 4 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1)) := by
  classical
  obtain ⟨δ₁, hδ₁, hδ₁u, X₁, hT₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂u, X₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, max (max X₁ X₂) 4, ?_⟩
  intro X hX
  have hX4 : 4 ≤ X := le_trans (le_max_right (max X₁ X₂) 4) hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXt1 : X₁ ≤ X := le_trans (le_trans (le_max_left X₁ X₂) (le_max_left (max X₁ X₂) 4)) hX
  have hXt2 : X₂ ≤ X := le_trans (le_trans (le_max_right X₁ X₂) (le_max_left (max X₁ X₂) 4)) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  have hunion : Finset.Icc (X/2 + 1) (3*X/4) = Finset.Icc (X/2 + 1) (5*X/8) ∪ Finset.Icc (5*X/8 + 1) (3*X/4) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc (X/2 + 1) (3*X/4)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))
      = (Finset.Icc (X/2 + 1) (5*X/8)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p)))) ∪ (Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p)))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc (X/2 + 1) (3*X/4)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card
      ≤ ((Finset.Icc (X/2 + 1) (5*X/8)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card + ((Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc (X/2 + 1) (3*X/4)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ)
      ≤ (((Finset.Icc (X/2 + 1) (5*X/8)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) + (((Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) := by
    exact_mod_cast hcard
  have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc (X/2 + 1) (5*X/8)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1/8)
    linarith [le_trans b1 hle]
  have c2 : (((Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1/8)
    linarith [le_trans b2 hle]
  linarith [hR, c1, c2]
