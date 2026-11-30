import Mathlib

-- child 1 zh: 中央区间内单坐标粗糙数的个数除以单坐标筛体积，趋于三次根截断的 Buchstab 常数。
-- child 1 en: The one-coordinate rough count on the central interval, divided by its sieve volume, tends to the cube-root Buchstab constant.
-- child 2 zh: 对充分大的偶数，反射对计数除以联合筛体积，与单坐标归一化计数平方的差趋于零。
-- child 2 en: Along even targets the normalized reflected pair count differs from the squared normalized one-coordinate count by a quantity tending to zero.

theorem Conjectures.Cuts.Cut804519e392f63a590c708889
    (h₁ : let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3);
      let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime;
      let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
      let F := fun n : ℕ => (((I n).filter (fun u => Z₁ n < u.minFac)).card : ℝ) / (((I n).card : ℝ) * ∏ p ∈ P (Z₁ n), (1-1/(p:ℝ)));
      Filter.Tendsto F Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)))
    (h₂ : let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3);
      let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime;
      let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ));
      let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card;
      let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
      let F := fun n : ℕ => (((I n).filter (fun u => Z₁ n < u.minFac)).card : ℝ) / (((I n).card : ℝ) * ∏ p ∈ P (Z₁ n), (1-1/(p:ℝ)));
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, Even n → |(S n (Z₁ n):ℝ)/V n (Z₁ n)-(F n)^2| ≤ ε) : (by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, Even n → |(S n (Z₁ n):ℝ)/V n (Z₁ n)-K| ≤ ε) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h₁.pow 2) (ε / 2) hhalf
  obtain ⟨M, hM⟩ := h₂ (ε / 2) hhalf
  refine ⟨max N M, ?_⟩
  intro n hn he
  have hsingle := hN n ((le_max_left N M).trans hn)
  rw [Real.dist_eq] at hsingle
  have hpair := hM n ((le_max_right N M).trans hn) he
  exact (abs_sub_le _ _ _).trans ((add_le_add hpair hsingle.le).trans (le_of_eq (add_halves ε)))
