import Mathlib

-- child 1 en: For every fixed positive A, even targets with Mangoldt convolution at most A sqrt(n) log(n) have dyadic count o(sqrt(X)).
-- child 1 zh: 对每个固定正常数 A，偶目标中二元冯·曼戈尔特卷积不超过 A√n log n 的稀疏下尾在二倍区间内为 o(√X)。
-- child 2 en: At a target with no two-prime representation, proper prime powers contribute at most C sqrt(n) log(n) to the Mangoldt convolution, uniformly for n at least two.
-- child 2 zh: 在无法表示为两素数之和的目标上，真素数幂对二元冯·曼戈尔特卷积的贡献一致不超过 C√n log n。

theorem Conjectures.Cuts.Cutc9d19ff88f71d4022856f3aa
    (tail : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (({n : ℕ | n ∈ Finset.Ioc X (2*X) ∧ Even n ∧
        (∑ k ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt k *
          ArithmeticFunction.vonMangoldt (n-k)) ≤ A * Real.sqrt n * Real.log n} : Set ℕ).ncard : ℝ) ≤
        ε * Real.sqrt X)
    (powers : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) →
      (∑ k ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt k *
        ArithmeticFunction.vonMangoldt (n-k)) ≤ C * Real.sqrt n * Real.log n) : (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨C, hpowers⟩ := powers
  let A := max C 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨X₀, htail⟩ := tail A hA ε hε
  refine ⟨X₀, fun X hX => ?_⟩
  refine le_trans ?_ (htail X hX)
  apply Nat.cast_le.mpr
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ?_
  swap
  · apply (Finset.Ioc X (2*X)).finite_toSet.subset
    intro n hn
    exact hn.1
  intro n hn
  change n ∈ @Finset.filter ℕ _ (Classical.decPred _) _ at hn
  simp only [Finset.mem_filter] at hn
  obtain ⟨hI, hn4, heven, hnone⟩ := hn
  refine ⟨hI, heven, (hpowers n (by omega) hnone).trans ?_⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg _)) hlog
