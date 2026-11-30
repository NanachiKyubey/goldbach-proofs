import Mathlib

-- child 1 zh: 3 不整除 n 的部分：短窗内 3 不整除的偶数 n 上，比值 S/V 与常数 K 的均方偏差不超过 ε 乘以该部分的个数。
-- child 1 en: The 3-free part: over even n in the short window with 3 not dividing n, the mean square deviation of S over V from K is at most eps times the size of that part.
-- child 2 zh: 3 整除 n 的部分：短窗内 3 的倍数的偶数 n 上，同一个均方偏差上界。
-- child 2 en: The 3-divisible part: the same mean square bound over even n in the short window that are multiples of 3.

theorem Conjectures.Cuts.Cut278da78dcc0828c0f12e3694
  (h₁ : by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter (fun n => Even n ∧ ¬ 3 ∣ n); (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ ε*(D.card:ℝ)))
  (h₂ : by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter (fun n => Even n ∧ 3 ∣ n); (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ ε*(D.card:ℝ)))
  : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter Even; (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ ε*(D.card:ℝ)) := by
  classical
  dsimp only at h₁ h₂
  intro I P V S Z₁ K ε hε
  obtain ⟨T₁, hT₁⟩ := h₁ (ε/2) (by linarith)
  obtain ⟨T₂, hT₂⟩ := h₂ (ε/2) (by linarith)
  refine ⟨max T₁ T₂, ?_⟩
  intro X H hTX hXH hHX D
  have e₁ := hT₁ X H ((le_max_left _ _).trans hTX) hXH hHX
  have e₂ := hT₂ X H ((le_max_right _ _).trans hTX) hXH hHX
  let D₁ : Finset ℕ := (Finset.Icc X (X+H)).filter (fun n => Even n ∧ ¬ 3 ∣ n)
  let D₂ : Finset ℕ := (Finset.Icc X (X+H)).filter (fun n => Even n ∧ 3 ∣ n)
  have hsub : D₁ ∪ D₂ ⊆ D := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn1 | hn2
    · obtain ⟨hIcc, hEven, _⟩ := Finset.mem_filter.mp hn1
      exact Finset.mem_filter.mpr ⟨hIcc, hEven⟩
    · obtain ⟨hIcc, hEven, _⟩ := Finset.mem_filter.mp hn2
      exact Finset.mem_filter.mpr ⟨hIcc, hEven⟩
  have hcover : D ⊆ D₁ ∪ D₂ := by
    intro n hn
    obtain ⟨hIcc, hEven⟩ := Finset.mem_filter.mp hn
    by_cases h3 : 3 ∣ n
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hIcc, hEven, h3⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hIcc, hEven, h3⟩))
  have hd : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hn1
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hn2
    exact h1 h2
  have hU : D₁ ∪ D₂ = D := Finset.Subset.antisymm hsub hcover
  have hsum : (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) =
      (∑ n ∈ D₁, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) +
      (∑ n ∈ D₂, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) := by
    rw [← hU, Finset.sum_union hd]
  have hcard : D.card = D₁.card + D₂.card := by
    rw [← hU, Finset.card_union_of_disjoint hd]
  calc (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2)
      = (∑ n ∈ D₁, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) +
        (∑ n ∈ D₂, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) := hsum
    _ ≤ (ε/2)*(D₁.card:ℝ) + (ε/2)*(D₂.card:ℝ) := add_le_add e₁ e₂
    _ = (ε/2)*((D₁.card:ℝ) + (D₂.card:ℝ)) := by ring
    _ = (ε/2)*(D.card:ℝ) := by rw [hcard, Nat.cast_add]
    _ ≤ ε*(D.card:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith : ε/2 ≤ ε) (Nat.cast_nonneg _)
