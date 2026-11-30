import Mathlib

-- child 1 zh: 子命题①：短窗右四分之一段的左半 Icc (X+H/2+1) (X+5H/8) 上，双陈例外计数 ≤ (1/8)·H^(1−δ)。
-- child 1 en: Child 1: on Icc (X+H/2+1) (X+5H/8) inside the short-window right quarter, the double-Chen exception count is at most (1/8)*H^(1-delta).
-- child 2 zh: 子命题②：其余 Icc (X+5H/8+1) (X+3H/4) 上同一计数 ≤ (1/8)·H^(1−δ)。
-- child 2 en: Child 2: the same bound holds on Icc (X+5H/8+1) (X+3H/4).

theorem Conjectures.Cuts.Cute7354b63528084371d95dc06
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X → (((Finset.Icc (X + H/2 + 1) (X + 5*H/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card:ℝ) ≤ (1/8)*(H:ℝ)^(1-δ))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X → (((Finset.Icc (X + 5*H/8 + 1) (X + 3*H/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card:ℝ) ≤ (1/8)*(H:ℝ)^(1-δ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ∀ (x5 : ℕ), x3 ≤ x5 ^ (2 : ℕ) → x5 ≤ x3 → ↑{x8 ∈ Finset.Icc (x3 + x5 / (2 : ℕ) + (1 : ℕ)) (x3 + (3 : ℕ) * x5 / (4 : ℕ)) | x8 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x9 ∈ Finset.range (x8 + (1 : ℕ)), (Nat.Prime x9 ∧ (x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x8 - x9) ∧ (x8 - x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ (1 / 4 : ℝ) * ↑x5 ^ ((1 : ℝ) - x1)) := by
  classical
  obtain ⟨δ₁, hδ₁, hδ₁u, T₁, hT₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂u, T₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, max T₁ T₂, ?_⟩
  intro X hX H hXH hHX
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  have b1 := hT₁ X hXt1 H hXH hHX
  have b2 := hT₂ X hXt2 H hXH hHX
  have hunion : Finset.Icc (X + H/2 + 1) (X + 3*H/4) = Finset.Icc (X + H/2 + 1) (X + 5*H/8) ∪ Finset.Icc (X + 5*H/8 + 1) (X + 3*H/4) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc (X + H/2 + 1) (X + 3*H/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))
      = (Finset.Icc (X + H/2 + 1) (X + 5*H/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2))) ∪ (Finset.Icc (X + 5*H/8 + 1) (X + 3*H/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc (X + H/2 + 1) (X + 3*H/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card
      ≤ ((Finset.Icc (X + H/2 + 1) (X + 5*H/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card + ((Finset.Icc (X + 5*H/8 + 1) (X + 3*H/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc (X + H/2 + 1) (X + 3*H/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ)
      ≤ (((Finset.Icc (X + H/2 + 1) (X + 5*H/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ) + (((Finset.Icc (X + 5*H/8 + 1) (X + 3*H/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ) := by
    exact_mod_cast hcard
  by_cases hH0 : H = 0
  · have hz1 : (H:ℝ)^(1-δ₁) = 0 := by
      have : (H:ℝ) = 0 := by exact_mod_cast hH0
      rw [this]
      exact Real.zero_rpow (by linarith : (1:ℝ) - δ₁ ≠ 0)
    have hz2 : (H:ℝ)^(1-δ₂) = 0 := by
      have : (H:ℝ) = 0 := by exact_mod_cast hH0
      rw [this]
      exact Real.zero_rpow (by linarith : (1:ℝ) - δ₂ ≠ 0)
    have hz : (H:ℝ)^(1-min δ₁ δ₂) = 0 := by
      have : (H:ℝ) = 0 := by exact_mod_cast hH0
      rw [this]
      exact Real.zero_rpow (by linarith [min_le_left δ₁ δ₂, hδ₁u] : (1:ℝ) - min δ₁ δ₂ ≠ 0)
    rw [hz]
    linarith [hR, b1, b2, hz1, hz2]
  · have hH1 : (1:ℝ) ≤ (H:ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have e1 : (H:ℝ)^(1-δ₁) ≤ (H:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_left δ₁ δ₂])
    have e2 : (H:ℝ)^(1-δ₂) ≤ (H:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_right δ₁ δ₂])
    have c1 : (((Finset.Icc (X + H/2 + 1) (X + 5*H/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ (1/8)*(H:ℝ)^(1-min δ₁ δ₂) := by
      have hle := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1/8)
      linarith [le_trans b1 hle]
    have c2 : (((Finset.Icc (X + 5*H/8 + 1) (X + 3*H/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ (1/8)*(H:ℝ)^(1-min δ₁ δ₂) := by
      have hle := mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1/8)
      linarith [le_trans b2 hle]
    linarith [hR, c1, c2]
