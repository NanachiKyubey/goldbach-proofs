import Mathlib

-- child 1 zh: 初始段 n ≤ 10^6 上的中段首次命中下界筛。
-- child 1 en: The middle first-hit lower sieve on the initial segment n at most 10^6.
-- child 2 zh: 尾段 n > 10^6 上的中段首次命中下界筛。
-- child 2 en: The middle first-hit lower sieve on the tail n greater than 10^6.

theorem Conjectures.Cuts.Cut1ceb519a65bc73618fb12b30
    (h₁ : let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → n ≤ (10 : ℕ) ^ (6 : ℕ) → Even n → V n (Z₁ n) - V n (Z₂ n)/8 ≤ (S n (Z₁ n):ℝ))
    (h₂ : let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → (10 : ℕ) ^ (6 : ℕ) < n → Even n → V n (Z₁ n) - V n (Z₂ n)/8 ≤ (S n (Z₁ n):ℝ)) :
    (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n → V n (Z₁ n) - V n (Z₂ n)/8 ≤ (S n (Z₁ n):ℝ)) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨N₁, hN₁64, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂64, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, le_max_of_le_left hN₁64, ?_⟩
  intro n hn he
  by_cases h : n ≤ (10 : ℕ) ^ (6 : ℕ)
  · exact hN₁ n (le_trans (le_max_left _ _) hn) h he
  · exact hN₂ n (le_trans (le_max_right _ _) hn) (lt_of_not_ge h) he
