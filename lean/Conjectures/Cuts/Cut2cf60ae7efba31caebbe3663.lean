import Mathlib

-- child 1 zh: 短窗方差不一致幂次节省：存在 C, δ > 0，使均方误差 ≤ C·X^(−δ)·|D|。
-- child 1 en: A uniform power saving for the short-window variance: the mean square error is at most C*X^(-delta)*|D|.
-- child 2 zh: Archimedean 衰减：C·X^(−δ) 最终不超过任意 ε。
-- child 2 en: Archimedean decay: C*X^(-delta) is eventually at most any epsilon.
theorem Conjectures.Cuts.Cut2cf60ae7efba31caebbe3663
    (h₁ : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∃ C δ : ℝ, 0 < δ ∧ 0 < C ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter Even; (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ C*(X:ℝ)^(-δ)*(D.card:ℝ)))
    (h₂ : ∀ C δ ε : ℝ, 0 < C → 0 < δ → 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → C*(X:ℝ)^(-δ) ≤ ε)
    : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter Even; (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ ε*(D.card:ℝ)) := by
  dsimp only at h₁ ⊢
  intro ε hε
  obtain ⟨C, δ, hδ, hC, T, hT⟩ := h₁
  obtain ⟨X₀, hX₀⟩ := h₂ C δ ε hC hδ hε
  refine ⟨max T X₀, fun X H hX hh1 hh2 => ?_⟩
  have hT' : T ≤ X := le_trans (le_max_left T X₀) hX
  have hX' : X₀ ≤ X := le_trans (le_max_right T X₀) hX
  have hA := hT X H hT' hh1 hh2
  have hB := hX₀ X hX'
  exact le_trans hA (mul_le_mul_of_nonneg_right hB (by positivity))

