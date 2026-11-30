import Mathlib

-- child 1 zh: 对模 4 余 0 的偶数 n，反射筛比值与常数 K 的偏差不超过任意给定的 ε。
-- child 1 en: For every even n congruent to 0 modulo 4 the reflected sieve ratio stays within any prescribed epsilon of K.
-- child 2 zh: 对模 4 余 2 的偶数 n，同一比值与常数 K 的偏差不超过任意给定的 ε。
-- child 2 en: For every even n congruent to 2 modulo 4 the same ratio stays within any prescribed epsilon of K.

theorem Conjectures.Cuts.Cut516d2dcc79d976941b9d2069
  (h₁ : by
    classical
    exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, n % 4 = 0 → |(S n (Z₁ n):ℝ)/V n (Z₁ n)-K| ≤ ε)
  (h₂ : by
    classical
    exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, n % 4 = 2 → |(S n (Z₁ n):ℝ)/V n (Z₁ n)-K| ≤ ε) :
  (by
    classical
    exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, Even n → |(S n (Z₁ n):ℝ)/V n (Z₁ n)-K| ≤ ε) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro ε hε
  rcases h₁ ε hε with ⟨T₁, hT₁⟩
  rcases h₂ ε hε with ⟨T₂, hT₂⟩
  refine ⟨max T₁ T₂, ?_⟩
  intro n hn heven
  have hk : ∃ k : ℕ, n = k + k := heven
  rcases hk with ⟨k, hke⟩
  have hsplit : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases hsplit with hA | hB
  · exact hT₁ n (le_trans (le_max_left _ _) hn) hA
  · exact hT₂ n (le_trans (le_max_right _ _) hn) hB
