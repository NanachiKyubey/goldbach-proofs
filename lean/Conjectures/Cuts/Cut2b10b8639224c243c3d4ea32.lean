import Mathlib

-- child 1 zh: 模数等于 1 的情形，即文献定理 1 的四次结论。
-- child 1 en: The modulus equals one case, which is the quartic case of Theorem 1 in the literature.
-- child 2 zh: 模数至少为 2 且不超过对数幂的情形，需要筛法与 Weyl 和的混合估计。
-- child 2 en: The case of moduli at least two and at most a power of log, needing sieve and Weyl sum estimates.

theorem Conjectures.Cuts.Cut2b10b8639224c243c3d4ea32
  (h₁ : by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=4 → 0<P.leadingCoeff → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, d=1 → a<d → b<d → a.Coprime d → b.Coprime d → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ((d:ℤ) ∣ m-(a:ℤ)-(b:ℤ)) ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ p % d = a ∧ q % d = b; ∀ [inst : DecidablePred bad], (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((3:ℝ)/4+ε))
  (h₂ : by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=4 → 0<P.leadingCoeff → ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, 2≤d → (d:ℝ) ≤ (1+Real.log (N:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ((d:ℤ) ∣ m-(a:ℤ)-(b:ℤ)) ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ p % d = a ∧ q % d = b; ∀ [inst : DecidablePred bad], (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((3:ℝ)/4+ε)) :
  (by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=4 → 0<P.leadingCoeff → ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, 1≤d → (d:ℝ) ≤ (1+Real.log (N:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ((d:ℤ) ∣ m-(a:ℤ)-(b:ℤ)) ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ p % d = a ∧ q % d = b; (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((3:ℝ)/4+ε)) := by
  classical
  intro P hP hL k ε hε
  obtain ⟨C₁, hC₁, h₁'⟩ := h₁ P hP hL ε hε
  obtain ⟨C₂, hC₂, h₂'⟩ := h₂ P hP hL k ε hε
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro N hN d a b hd hdle ha hb hca hcb
  have hpow : (0:ℝ) ≤ (N:ℝ)^((3:ℝ)/4+ε) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  by_cases h1 : d = 1
  · have h := h₁' N hN d a b h1 ha hb hca hcb
    exact le_trans h (mul_le_mul_of_nonneg_right (by linarith) hpow)
  · have h2d : 2 ≤ d := by omega
    have h := h₂' N hN d a b h2d hdle ha hb hca hcb
    exact le_trans h (mul_le_mul_of_nonneg_right (by linarith) hpow)
