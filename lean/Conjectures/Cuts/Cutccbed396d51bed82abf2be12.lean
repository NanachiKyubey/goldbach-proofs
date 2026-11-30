import Mathlib

-- child 1 zh: 逐点幂次节省：存在 C, δ > 0，使 |S/V − K| ≤ C·n^(−δ) 对充分大偶数 n 成立。
-- child 1 en: A pointwise power saving: |S/V - K| is at most C*n^(-delta) for all sufficiently large even n.
-- child 2 zh: Archimedean 衰减：C·X^(−δ) 最终不超过任意 ε。
-- child 2 en: Archimedean decay: C*X^(-delta) is eventually at most any epsilon.
theorem Conjectures.Cuts.Cutccbed396d51bed82abf2be12
    (h₁ : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∃ C δ : ℝ, 0 < δ ∧ 0 < C ∧ ∃ T₀ : ℕ, ∀ n : ℕ, T₀ ≤ n → Even n → |(S n (Z₁ n):ℝ)/V n (Z₁ n)-K| ≤ C*(n:ℝ)^(-δ)))
    (h₂ : ∀ (x1 x2 x3 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x2 → (0 : ℝ) < x3 → ∃ (x7 : ℕ), ∀ (x8 : ℕ), x7 ≤ x8 → x1 * ↑x8 ^ (-x2) ≤ x3)
    : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, Even n → |(S n (Z₁ n):ℝ)/V n (Z₁ n)-K| ≤ ε) := by
  dsimp only at h₁ ⊢
  intro ε hε
  obtain ⟨C, δ, hδ, hC, T₀, hT⟩ := h₁
  obtain ⟨X₀, hX₀⟩ := h₂ C δ ε hC hδ hε
  refine ⟨max T₀ X₀, fun n hn hEven => ?_⟩
  have h1 : T₀ ≤ n := le_trans (le_max_left T₀ X₀) hn
  have h2 : X₀ ≤ n := le_trans (le_max_right T₀ X₀) hn
  exact le_trans (hT n h1 hEven) (hX₀ n h2)
