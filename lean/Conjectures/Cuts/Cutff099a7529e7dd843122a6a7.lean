import Mathlib

-- child 1 zh: 短窗情形 H² ≤ X：中心平移素数对仍有幂次对数节省。
-- child 1 en: Short windows H^2 <= X: the moving-prime-center polylog saving persists.
-- child 2 zh: 长窗情形 X ≤ H²：幂次对数节省成立。
-- child 2 en: Long windows X <= H^2: the polylog saving holds.
theorem Conjectures.Cuts.Cutff099a7529e7dd843122a6a7
    (h₁ : ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (H:ℝ)^2 ≤ (X:ℝ) → (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3}).ncard:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A)
    (h₂ : ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ) ≤ (H:ℝ)^2 → (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3}).ncard:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A)
    : (by
      classical
      exact ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3)).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) := by
  classical
  intro ε hε A
  obtain ⟨C₁, hC₁, T₁, hT₁⟩ := h₁ ε hε A
  obtain ⟨C₂, hC₂, T₂, hT₂⟩ := h₂ ε hε A
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), max (max T₁ T₂) 1, ?_⟩
  intro X H hX hH hpow
  have h1X : (1:ℕ) ≤ X := le_trans (le_max_right (max T₁ T₂) 1) hX
  have hT1' : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hT2' : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hEq : ((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3)).card
      = (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3}).ncard) := by
    rw [← Set.ncard_coe_finset]
    simp [Finset.coe_filter]
  rw [hEq]
  have hlog : (0:ℝ) ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast h1X)
  have hden : (0:ℝ) < (1 + Real.log (X:ℝ))^A := pow_pos (by linarith) A
  have hinv : (0:ℝ) ≤ ((1 + Real.log (X:ℝ))^A)⁻¹ := inv_nonneg.mpr (le_of_lt hden)
  by_cases hshort : (H:ℝ)^2 ≤ (X:ℝ)
  · have hle1 : C₁ * (H:ℝ) ≤ max C₁ C₂ * (H:ℝ) := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)
    have hA' := hT₁ X H hT1' hH hpow hshort
    rw [div_eq_mul_inv] at hA'
    rw [div_eq_mul_inv]
    exact le_trans hA' (mul_le_mul_of_nonneg_right hle1 hinv)
  · have hlong : (X:ℝ) ≤ (H:ℝ)^2 := le_of_lt (not_le.mp hshort)
    have hle2 : C₂ * (H:ℝ) ≤ max C₁ C₂ * (H:ℝ) := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)
    have hB' := hT₂ X H hT2' hH hlong
    rw [div_eq_mul_inv] at hB'
    rw [div_eq_mul_inv]
    exact le_trans hB' (mul_le_mul_of_nonneg_right hle2 hinv)
