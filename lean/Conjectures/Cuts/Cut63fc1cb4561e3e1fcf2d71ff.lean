import Mathlib

-- child 1 zh: 对每个至少为 720 的自然数 N，每个模六剩余类在闭中央窗中的点数乘以 20 后至少为 N。
-- child 1 en: For every N at least 720 and every residue modulo six, twenty times the number of class members in the closed central window is at least N.
-- child 2 zh: 在二幂中央窗的相容模六类上，两端冯·曼戈尔特权相对 3 的偏差之和至少为 −N/60。
-- child 2 en: In the admissible residue modulo six for a dyadic central window, the total bias of the two Mangoldt marginals relative to three is at least −N/60.
-- child 3 zh: 在同一模六类中，去除任一端被五整除的位置时，线性模型损失至多为 N/8。
-- child 3 en: Removing the positions where either end is divisible by five from the dyadic admissible row costs at most N/8 in the linear model.
-- child 4 zh: 在两端均避开五的剩余位置，两端冯·曼戈尔特权分别减去 3 后的乘积之和至少为 −N/8。
-- child 4 en: On the surviving positions where neither end is divisible by five, the sum of products of the two Mangoldt weights centred at three is at least −N/8.

theorem Conjectures.Cuts.Cut63fc1cb4561e3e1fcf2d71ff
    (geometry : by
      classical
      let window (N : ℕ) := (Finset.range (N + 1)).filter
        (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let row (N a : ℕ) : Finset ℕ := (window N).filter (fun (p : ℕ) => p % 6 = a)
      exact ∀ N a : ℕ, 720 ≤ N → a < 6 → N ≤ 20 * (row N a).card)
    (marginals : by
      classical
      let window (N : ℕ) := (Finset.range (N + 1)).filter
        (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let row (N a : ℕ) : Finset ℕ := (window N).filter (fun (p : ℕ) => p % 6 = a)
      let residue (N : ℕ) : ℕ := if N % 6 = 2 then 1 else 5
      let v (p : ℕ) : ℝ := ArithmeticFunction.vonMangoldt p
      let bias (N p : ℕ) := v p + v (N - p) - 6
      exact ∃ K : ℕ, ∀ k ≥ K,
        let N : ℕ := 2 ^ k;
        -(N : ℝ) / 60 ≤ ∑ p ∈ row N (residue N), bias N p)
    (sieveLoss : by
      classical
      let window (N : ℕ) := (Finset.range (N + 1)).filter
        (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let row (N a : ℕ) : Finset ℕ := (window N).filter (fun (p : ℕ) => p % 6 = a)
      let residue (N : ℕ) : ℕ := if N % 6 = 2 then 1 else 5
      let v (p : ℕ) : ℝ := ArithmeticFunction.vonMangoldt p
      let loss (N p : ℕ) : ℝ :=
        if 5 ∣ p ∨ 5 ∣ (N - p) then 3 * (v p + v (N - p)) - 9 else 0
      exact ∃ K : ℕ, ∀ k ≥ K,
        let N : ℕ := 2 ^ k;
        (∑ p ∈ row N (residue N), loss N p) ≤ (N : ℝ) / 8)
    (covariance : by
      classical
      let window (N : ℕ) := (Finset.range (N + 1)).filter
        (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let row (N a : ℕ) : Finset ℕ := (window N).filter (fun (p : ℕ) => p % 6 = a)
      let residue (N : ℕ) : ℕ := if N % 6 = 2 then 1 else 5
      let v (p : ℕ) : ℝ := ArithmeticFunction.vonMangoldt p
      let residual (N p : ℕ) : ℝ :=
        if 5 ∣ p ∨ 5 ∣ (N - p) then 0 else (v p - 3) * (v (N - p) - 3)
      exact ∃ K : ℕ, ∀ k ≥ K,
        let N : ℕ := 2 ^ k;
        -(N : ℝ) / 8 ≤ ∑ p ∈ row N (residue N), residual N p)
    : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := (2 : ℕ) ^ x3;         have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};         x1 * ↑x5 ≤ ∑ x7 ∈ x6, ArithmeticFunction.vonMangoldt x7 * ArithmeticFunction.vonMangoldt (x5 - x7)) := by
  classical
  let window (N : ℕ) := (Finset.range (N + 1)).filter
    (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
  let row (N a : ℕ) : Finset ℕ := (window N).filter (fun (p : ℕ) => p % 6 = a)
  let residue (N : ℕ) : ℕ := if N % 6 = 2 then 1 else 5
  let v (p : ℕ) : ℝ := ArithmeticFunction.vonMangoldt p
  let bias (N p : ℕ) := v p + v (N - p) - 6
  let loss (N p : ℕ) : ℝ :=
    if 5 ∣ p ∨ 5 ∣ (N - p) then 3 * (v p + v (N - p)) - 9 else 0
  let residual (N p : ℕ) : ℝ :=
    if 5 ∣ p ∨ 5 ∣ (N - p) then 0 else (v p - 3) * (v (N - p) - 3)
  obtain ⟨K₁, hbias⟩ := marginals
  obtain ⟨K₂, hloss⟩ := sieveLoss
  obtain ⟨K₃, hres⟩ := covariance
  refine ⟨1 / 8, by norm_num, max 720 (max K₁ (max K₂ K₃)), ?_⟩
  intro k hk
  let N : ℕ := 2 ^ k
  let B := row N (residue N)
  change (1 / 8 : ℝ) * (N : ℝ) ≤ ∑ p ∈ window N, v p * v (N - p)
  have hmin : 720 ≤ k := le_trans (le_max_left _ _) hk
  have htail := le_trans (le_max_right _ _) hk
  have hk₁ : K₁ ≤ k := le_trans (le_max_left _ _) htail
  have htail' := le_trans (le_max_right _ _) htail
  have hk₂ : K₂ ≤ k := le_trans (le_max_left _ _) htail'
  have hk₃ : K₃ ≤ k := le_trans (le_max_right _ _) htail'
  have hN : 720 ≤ N := le_trans hmin k.lt_two_pow_self.le
  have ha : residue N < 6 := by
    dsimp only [residue]
    split <;> decide
  have hcN : N ≤ 20 * B.card := geometry N (residue N) hN ha
  have hc : (N : ℝ) ≤ 20 * (B.card : ℝ) := by exact_mod_cast hcN
  have hm : -(N : ℝ) / 60 ≤ ∑ p ∈ B, bias N p := hbias k hk₁
  have hl : (∑ p ∈ B, loss N p) ≤ (N : ℝ) / 8 := hloss k hk₂
  have hr : -(N : ℝ) / 8 ≤ ∑ p ∈ B, residual N p := hres k hk₃
  have vpos (p : ℕ) : 0 ≤ v p := ArithmeticFunction.vonMangoldt_nonneg
  have hsum := Finset.sum_le_sum (s := B)
    (f := fun p => 9 + 3 * bias N p - loss N p + residual N p)
    (g := fun p => v p * v (N - p)) (by
      intro p _
      by_cases h : 5 ∣ p ∨ 5 ∣ (N - p)
      · simp only [bias, loss, residual, if_pos h, add_zero]
        linarith only [mul_nonneg (vpos p) (vpos (N - p))]
      · simp only [bias, loss, residual, if_neg h, sub_zero]
        exact le_of_eq (by ring))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hB : B ⊆ window N := Finset.filter_subset _ _
  have hfull := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun p => v p * v (N - p)) hB
    (fun p _ _ => mul_nonneg (vpos p) (vpos (N - p)))
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  linarith only [hc, hm, hl, hr, hsum, hfull, hn]
