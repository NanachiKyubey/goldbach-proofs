import Mathlib

-- child 1 zh: 对 N 模 4 余 0 的一类偶数：存在 c 大于 0 与阈值 T，使每个不小于 T 的此类 N 都满足 (1+c) 倍奇数集大小不超过两类表示子集的大小之和。
-- child 1 en: For the class of even N with N mod 4 equal to 0: some c greater than 0 and a threshold T such that every such N at least T satisfies the surplus inequality.
-- child 2 zh: 对 N 模 4 余 2 的一类偶数：存在 c 大于 0 与阈值 T，使每个不小于 T 的此类 N 都满足同样的不等式。
-- child 2 en: For the class of even N with N mod 4 equal to 2: some c greater than 0 and a threshold T such that every such N at least T satisfies the same inequality.

theorem Conjectures.Cuts.Cutf728192e0de1b1ec88c8f6cd
  (h₁ : by
    classical
    exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1); ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, N % 4 = 0 → ∀ [inst₂ : DecidablePred (W 2)] [inst₃ : DecidablePred (W 3)], let U := (Finset.Ioo 0 N).filter Odd; (1+c)*(U.card:ℝ) ≤ ((U.filter (W 2)).card:ℝ)+((U.filter (W 3)).card:ℝ))
  (h₂ : by
    classical
    exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1); ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, N % 4 = 2 → ∀ [inst₂ : DecidablePred (W 2)] [inst₃ : DecidablePred (W 3)], let U := (Finset.Ioo 0 N).filter Odd; (1+c)*(U.card:ℝ) ≤ ((U.filter (W 2)).card:ℝ)+((U.filter (W 3)).card:ℝ)) :
  (by
    classical
    exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1); ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N → let U := (Finset.Ioo 0 N).filter Odd; (1+c)*(U.card:ℝ) ≤ ((U.filter (W 2)).card:ℝ)+((U.filter (W 3)).card:ℝ)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  obtain ⟨c₁, hc₁, T₁, hT₁⟩ := h₁
  obtain ⟨c₂, hc₂, T₂, hT₂⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max T₁ T₂, ?_⟩
  intro N hN hEven
  have hN₁ : T₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN₂ : T₂ ≤ N := le_trans (le_max_right _ _) hN
  have hU : (0:ℝ) ≤ (((Finset.Ioo 0 N).filter Odd).card : ℝ) := by positivity
  have hEven' : N % 2 = 0 := by
    obtain ⟨r, hr⟩ := hEven
    omega
  by_cases h0 : N % 4 = 0
  · have h := hT₁ N hN₁ h0
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left c₁ c₂]) hU) h
  · have h2 : N % 4 = 2 := by omega
    have h := hT₂ N hN₂ h2
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right c₁ c₂]) hU) h
