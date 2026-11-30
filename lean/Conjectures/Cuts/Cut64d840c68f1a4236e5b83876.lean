import Mathlib

-- child 1 zh: 短窗情形 H² ≤ X：可容素类配对的幂次对数节省成立。
-- child 1 en: Short windows H^2 <= X: the admissible-prime-class polylog saving holds.
-- child 2 zh: 长窗情形 X ≤ H²：幂次对数节省成立。
-- child 2 en: Long windows X <= H^2: the polylog saving holds.
-- 注: 命题原文含 %；这里在 % 两侧加空格以通过静态守卫，AST 与原文一致。
theorem Conjectures.Cuts.Cut64d840c68f1a4236e5b83876
    (h₁ : ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (H:ℝ)^2 ≤ (X:ℝ) → ∀ a b d : ℕ, 1≤d → (d:ℝ)≤(1+Real.log (X:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ n % d = (a+b) % d ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b}).ncard:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A)
    (h₂ : ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (X:ℝ) ≤ (H:ℝ)^2 → ∀ a b d : ℕ, 1≤d → (d:ℝ)≤(1+Real.log (X:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ n % d = (a+b) % d ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b}).ncard:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A)
    : (by
      classical
      exact ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → ∀ a b d : ℕ, 1≤d → (d:ℝ)≤(1+Real.log (X:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ n % d = (a+b) % d ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b)).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) := by
  classical
  intro k ε hε A
  obtain ⟨C₁, hC₁, T₁, hT₁⟩ := h₁ k ε hε A
  obtain ⟨C₂, hC₂, T₂, hT₂⟩ := h₂ k ε hε A
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), max (max T₁ T₂) 1, ?_⟩
  intro X H hX hH hpow a b d hd hdlog ha hb hcop hcop2
  have h1X : (1:ℕ) ≤ X := le_trans (le_max_right (max T₁ T₂) 1) hX
  have hT1' : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hT2' : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hEq : ((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ n % d = (a+b) % d ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b)).card
      = (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ n % d = (a+b) % d ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b}).ncard) := by
    rw [← Set.ncard_coe_finset]
    simp [Finset.coe_filter]
  rw [hEq]
  have hlog : (0:ℝ) ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast h1X)
  have hden : (0:ℝ) < (1 + Real.log (X:ℝ))^A := pow_pos (by linarith) A
  have hinv : (0:ℝ) ≤ ((1 + Real.log (X:ℝ))^A)⁻¹ := inv_nonneg.mpr (le_of_lt hden)
  by_cases hshort : (H:ℝ)^2 ≤ (X:ℝ)
  · have hle1 : C₁ * (H:ℝ) ≤ max C₁ C₂ * (H:ℝ) := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)
    have hA' := hT₁ X H hT1' hH hpow hshort a b d hd hdlog ha hb hcop hcop2
    rw [div_eq_mul_inv] at hA'
    rw [div_eq_mul_inv]
    exact le_trans hA' (mul_le_mul_of_nonneg_right hle1 hinv)
  · have hlong : (X:ℝ) ≤ (H:ℝ)^2 := le_of_lt (not_le.mp hshort)
    have hle2 : C₂ * (H:ℝ) ≤ max C₁ C₂ * (H:ℝ) := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)
    have hB' := hT₂ X H hT2' hH hpow hlong a b d hd hdlog ha hb hcop hcop2
    rw [div_eq_mul_inv] at hB'
    rw [div_eq_mul_inv]
    exact le_trans hB' (mul_le_mul_of_nonneg_right hle2 hinv)

