import Mathlib

-- child 1 zh: 上界 N 为偶数时，四次多项式算术级数上的坏 n 个数不超过 C 乘 N 的 (3/4+ε) 次幂。
-- child 1 en: For even N, the number of bad n up to N for a quartic polynomial progression is at most C times N to the power 3/4 plus epsilon.
-- child 2 zh: 上界 N 为奇数时的同一界。
-- child 2 en: The same bound for odd N.

theorem Conjectures.Cuts.Cut2fbd2ed1d9f39613ffb6ebf5
  (h₁ : by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree=4 → 0<P.leadingCoeff → ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → N % 2 = 0 → ∀ d a b : ℕ, 1≤d → (d:ℝ) ≤ (1+Real.log (N:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ((d:ℤ) ∣ m-(a:ℤ)-(b:ℤ)) ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ p % d=a ∧ q % d=b; ∀ [inst : DecidablePred bad], (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((3:ℝ)/4+ε))
  (h₂ : by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree=4 → 0<P.leadingCoeff → ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → N % 2 = 1 → ∀ d a b : ℕ, 1≤d → (d:ℝ) ≤ (1+Real.log (N:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ((d:ℤ) ∣ m-(a:ℤ)-(b:ℤ)) ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ p % d=a ∧ q % d=b; ∀ [inst : DecidablePred bad], (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((3:ℝ)/4+ε)) :
  (by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree=4 → 0<P.leadingCoeff → ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, 1≤d → (d:ℝ) ≤ (1+Real.log (N:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ((d:ℤ) ∣ m-(a:ℤ)-(b:ℤ)) ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ p % d=a ∧ q % d=b; (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((3:ℝ)/4+ε)) := by
  classical
  intro P hP hL k ε hε
  obtain ⟨C₁, hC₁, h₁'⟩ := h₁ P hP hL k ε hε
  obtain ⟨C₂, hC₂, h₂'⟩ := h₂ P hP hL k ε hε
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro N hN d a b hd hdle ha hb hca hcb
  have hpow : (0:ℝ) ≤ (N:ℝ)^((3:ℝ)/4+ε) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  by_cases h : N % 2 = 0
  · have h' := h₁' N hN h d a b hd hdle ha hb hca hcb
    exact le_trans h' (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hpow)
  · have hodd : N % 2 = 1 := by omega
    have h' := h₂' N hN hodd d a b hd hdle ha hb hca hcb
    exact le_trans h' (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hpow)
