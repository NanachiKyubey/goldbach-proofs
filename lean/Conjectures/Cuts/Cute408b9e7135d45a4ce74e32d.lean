import Mathlib

-- child 1 zh: 短窗情形 H² ≤ X：在 7/120+ε 门槛之上仍有幂次节省。
-- child 1 en: Short windows H^2 <= X: the power saving persists above the 7/120+eps threshold.
-- child 2 zh: 长窗情形 X ≤ H²：幂次节省成立。
-- child 2 en: Long windows X <= H^2: the power saving holds.
theorem Conjectures.Cuts.Cute408b9e7135d45a4ce74e32d
    (h₁ : ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (H:ℝ)^2 ≤ (X:ℝ) → (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)}).ncard:ℝ) ≤ C*(H:ℝ)^(1-δ))
    (h₂ : ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ) ≤ (H:ℝ)^2 → (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)}).ncard:ℝ) ≤ C*(H:ℝ)^(1-δ))
    : (by
      classical
      exact ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)^(1-δ)) := by
  classical
  intro ε hε
  obtain ⟨δ₁, C₁, hδ₁, hδ₁1, hC₁, T₁, hT₁⟩ := h₁ ε hε
  obtain ⟨δ₂, C₂, hδ₂, hδ₂1, hC₂, T₂, hT₂⟩ := h₂ ε hε
  refine ⟨min δ₁ δ₂, max C₁ C₂, lt_min hδ₁ hδ₂, by linarith [min_le_left δ₁ δ₂], lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), max (max T₁ T₂) 1, ?_⟩
  intro X H hX hH hpow
  have h1X : 1 ≤ (X : ℝ) := by
    have h1n : (1 : ℕ) ≤ X := le_trans (le_max_right (max T₁ T₂) 1) hX
    exact_mod_cast h1n
  have hT1' : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hT2' : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hEq : ((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card
      = (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)}).ncard) := by
    rw [← Set.ncard_coe_finset]
    simp [Finset.coe_filter]
  rw [hEq]
  by_cases hshort : (H : ℝ)^2 ≤ (X : ℝ)
  · have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
      have hx1 : (1 : ℝ) ≤ (X : ℝ)^((7:ℝ)/120+ε) := Real.one_le_rpow h1X (by positivity)
      linarith
    have hexp : (1 : ℝ) - δ₁ ≤ 1 - min δ₁ δ₂ := by linarith [min_le_left δ₁ δ₂]
    have hr : (H : ℝ)^(1-δ₁) ≤ (H : ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 hexp
    have hmul : C₁ * (H : ℝ)^(1-δ₁) ≤ max C₁ C₂ * (H : ℝ)^(1-min δ₁ δ₂) :=
      mul_le_mul (le_max_left C₁ C₂) hr (Real.rpow_nonneg (by positivity) _) (le_trans (le_of_lt hC₁) (le_max_left C₁ C₂))
    exact le_trans (hT₁ X H hT1' hH hpow hshort) hmul
  · have hlong : (X : ℝ) ≤ (H : ℝ)^2 := le_of_lt (not_le.mp hshort)
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
      have h2' : (1 : ℝ) ≤ (H : ℝ)^2 := le_trans h1X hlong
      nlinarith
    have hexp : (1 : ℝ) - δ₂ ≤ 1 - min δ₁ δ₂ := by linarith [min_le_right δ₁ δ₂]
    have hr : (H : ℝ)^(1-δ₂) ≤ (H : ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 hexp
    have hmul : C₂ * (H : ℝ)^(1-δ₂) ≤ max C₁ C₂ * (H : ℝ)^(1-min δ₁ δ₂) :=
      mul_le_mul (le_max_right C₁ C₂) hr (Real.rpow_nonneg (by positivity) _) (le_trans (le_of_lt hC₂) (le_max_right C₁ C₂))
    exact le_trans (hT₂ X H hT2' hH hlong) hmul
