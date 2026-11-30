import Mathlib

-- child 1 zh: 子命题①：指定剩余类族右半段的左四分之一 Icc (X+X/2+1) (X+3X/4) 上，双陈例外计数 ≤ (1/4)·(X/d)^(1−1/2)。
-- child 1 en: Child 1: on the left quarter Icc (X+X/2+1) (X+3X/4) of the prescribed-residue right half, the double-Chen exception count is at most (1/4)*(X/d)^(1-1/2).
-- child 2 zh: 子命题②：指定剩余类族右半段的右四分之一 Icc (X+3X/4+1) (2X) 上，同一计数 ≤ (1/4)·(X/d)^(1−1/2)。
-- child 2 en: Child 2: on the right quarter Icc (X+3X/4+1) (2X), the same count is at most (1/4)*(X/d)^(1-1/2).

theorem Conjectures.Cuts.Cut322adeac7cc6c16de5bf88f4
    (h₁ : ∀ k : ℕ, ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ d a b : ℕ, 1 ≤ d → d.Coprime 6 → (d:ℝ) ≤ (Real.log (X:ℝ))^k → a < d → b < d → Nat.Coprime (a*(a+2)*b*(b+2)) d → (((Finset.Icc (X + X/2 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) ≤ (1/4)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2))
    (h₂ : ∀ k : ℕ, ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ d a b : ℕ, 1 ≤ d → d.Coprime 6 → (d:ℝ) ≤ (Real.log (X:ℝ))^k → a < d → b < d → Nat.Coprime (a*(a+2)*b*(b+2)) d → (((Finset.Icc (X + 3*X/4 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) ≤ (1/4)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2)) :
    (∀ (x1 : ℕ), ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ∀ (x5 x6 x7 : ℕ), (1 : ℕ) ≤ x5 → x5.Coprime (6 : ℕ) → ↑x5 ≤ Real.log ↑x3 ^ x1 → x6 < x5 → x7 < x5 → (x6 * (x6 + (2 : ℕ)) * x7 * (x7 + (2 : ℕ))).Coprime x5 → ↑{x14 ∈ Finset.Icc (x3 + x3 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x3) | x14 % (6 : ℕ) = (4 : ℕ) ∧ x14 % x5 = (x6 + x7) % x5 ∧ ¬∃ x15 ∈ Finset.range (x14 + (1 : ℕ)), (Nat.Prime x15 ∧ (x15 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x14 - x15) ∧ (x14 - x15 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ x15 % x5 = x6 ∧ (x14 - x15) % x5 = x7}.card ≤ (1 / 2 : ℝ) * (↑x3 / ↑x5) ^ ((1 : ℝ) - (1 / 2 : ℝ))) := by
  classical
  intro k
  obtain ⟨T₁, hT₁⟩ := h₁ k
  obtain ⟨T₂, hT₂⟩ := h₂ k
  refine ⟨max T₁ T₂, ?_⟩
  intro X hX d a b hd hdc hdlog ha hb hcop
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  have b1 := hT₁ X hXt1 d a b hd hdc hdlog ha hb hcop
  have b2 := hT₂ X hXt2 d a b hd hdc hdlog ha hb hcop
  have hunion : Finset.Icc (X + X/2 + 1) (2*X) = Finset.Icc (X + X/2 + 1) (X + 3*X/4) ∪ Finset.Icc (X + 3*X/4 + 1) (2*X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))
      = (Finset.Icc (X + X/2 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b)) ∪ (Finset.Icc (X + 3*X/4 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b)) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card
      ≤ ((Finset.Icc (X + X/2 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card + ((Finset.Icc (X + 3*X/4 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ)
      ≤ (((Finset.Icc (X + X/2 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) + (((Finset.Icc (X + 3*X/4 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) := by
    exact_mod_cast hcard
  have h2E : (1/4)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2) + (1/4)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2) = (1/2)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2) := by ring
  have hsum : (((Finset.Icc (X + X/2 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) + (((Finset.Icc (X + 3*X/4 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) ≤ (1/2)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2) := by
    linarith [b1, b2, h2E]
  exact le_trans hR hsum
