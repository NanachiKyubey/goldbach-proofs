import Mathlib

-- child 1 zh: 初始有限段 2 ≤ N ≤ 1000 的情形，可用有限计算与显式常数处理。
-- child 1 en: The initial finite range 2 ≤ N ≤ 1000, which can be handled by a finite computation with an explicit constant.
-- child 2 zh: 尾段 N > 1000 的情形，需要筛法与三次 Weyl 和的混合估计。
-- child 2 en: The tail range N > 1000, which needs a sieve together with cubic Weyl sum estimates.

theorem Conjectures.Cuts.Cut20f6ac2667fad14ae7bf626a
  (h₁ : by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=3 → 0<P.leadingCoeff → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → N ≤ 1000 → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ |(p:ℤ)-(q:ℤ)|^3 ≤ m^2; ∀ [inst : DecidablePred bad], (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((5:ℝ)/8+ε))
  (h₂ : by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=3 → 0<P.leadingCoeff → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → 1000 < N → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ |(p:ℤ)-(q:ℤ)|^3 ≤ m^2; ∀ [inst : DecidablePred bad], (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((5:ℝ)/8+ε)) :
  (by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=3 → 0<P.leadingCoeff → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ |(p:ℤ)-(q:ℤ)|^3 ≤ m^2; (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((5:ℝ)/8+ε)) := by
  classical
  intro P hP hL ε hε
  obtain ⟨C₁, hC₁, h₁'⟩ := h₁ P hP hL ε hε
  obtain ⟨C₂, hC₂, h₂'⟩ := h₂ P hP hL ε hε
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro N hN
  have hpow : (0:ℝ) ≤ (N:ℝ)^((5:ℝ)/8+ε) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  by_cases hN1 : N ≤ 1000
  · have h := h₁' N hN hN1
    exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hpow)
  · have h := h₂' N hN (by omega)
    exact le_trans h (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hpow)
