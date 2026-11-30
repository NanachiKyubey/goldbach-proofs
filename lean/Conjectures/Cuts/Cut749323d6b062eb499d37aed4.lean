import Mathlib

-- child 1 zh: 窗口长度 H 为偶数时，窗口内偶数 n 的粗糙方差和不超过 ε 乘以窗口内偶数个数。
-- child 1 en: For even window length H, the rough variance sum over even n in the window is at most epsilon times the number of even n in the window.
-- child 2 zh: 窗口长度 H 为奇数时的同一界。
-- child 2 en: The same bound for odd window length H.

theorem Conjectures.Cuts.Cut749323d6b062eb499d37aed4
  (h₁ : by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → H % 2 = 0 → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter Even; (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ ε*(D.card:ℝ))
  (h₂ : by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → H % 2 = 1 → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter Even; (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ ε*(D.card:ℝ)) :
  by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter Even; (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ ε*(D.card:ℝ) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := h₁ ε hε
  obtain ⟨T₂, hT₂⟩ := h₂ ε hε
  refine ⟨max T₁ T₂, ?_⟩
  intro X H hX hH1 hH2
  have hX1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hX2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  by_cases h : H % 2 = 0
  · exact hT₁ X H hX1 h hH1 hH2
  · have hodd : H % 2 = 1 := by omega
    exact hT₂ X H hX2 hodd hH1 hH2
