import Mathlib

-- child 1 zh: 3 的倍数上的例外偶数在二进区间里仍是 o(√X)（该支奇异级数带额外因子 2）。
-- child 1 en: Exceptional even targets divisible by 3 are o(sqrt X) in each dyadic interval.
-- child 2 zh: 不是 3 的倍数的例外偶数在二进区间里仍是 o(√X)。
-- child 2 en: Exceptional even targets not divisible by 3 are o(sqrt X) in each dyadic interval.
theorem Conjectures.Cuts.Cut8ce57a2c0f1bee3e6bf32f6c
    (h₁ : (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n;
      ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (({n : ℕ | n ∈ (Finset.Ioc X (2*X) : Set ℕ) ∧ bad n ∧ 3 ∣ n}).ncard : ℝ) ≤ ε * Real.sqrt (X : ℝ)))
    (h₂ : (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n;
      ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (({n : ℕ | n ∈ (Finset.Ioc X (2*X) : Set ℕ) ∧ bad n ∧ ¬ 3 ∣ n}).ncard : ℝ) ≤ ε * Real.sqrt (X : ℝ)))
    : (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n;
      ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)) := by
  classical
  dsimp only []
  set bad : ℕ → Prop := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n with hbad
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨X₁, hX₁⟩ := h₁ (ε / 2) hε2
  obtain ⟨X₂, hX₂⟩ := h₂ (ε / 2) hε2
  refine ⟨max X₁ X₂, fun X hX => ?_⟩
  have hA := hX₁ X (le_trans (le_max_left X₁ X₂) hX)
  have hB := hX₂ X (le_trans (le_max_right X₁ X₂) hX)
  have hEq3 : (@Finset.filter ℕ (fun n : ℕ => bad n ∧ 3 ∣ n) (Classical.decPred (fun n : ℕ => bad n ∧ 3 ∣ n)) (Finset.Ioc X (2*X))).card
      = ({n : ℕ | n ∈ (Finset.Ioc X (2*X) : Set ℕ) ∧ bad n ∧ 3 ∣ n}).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [Finset.coe_filter]
  have hEqn3 : (@Finset.filter ℕ (fun n : ℕ => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n : ℕ => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc X (2*X))).card
      = ({n : ℕ | n ∈ (Finset.Ioc X (2*X) : Set ℕ) ∧ bad n ∧ ¬ 3 ∣ n}).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [Finset.coe_filter]
  have h3 : ((@Finset.filter ℕ (fun n : ℕ => bad n ∧ 3 ∣ n) (Classical.decPred (fun n : ℕ => bad n ∧ 3 ∣ n)) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε / 2 * Real.sqrt (X : ℝ) := by
    rw [hEq3]
    exact hA
  have hn3 : ((@Finset.filter ℕ (fun n : ℕ => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n : ℕ => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε / 2 * Real.sqrt (X : ℝ) := by
    rw [hEqn3]
    exact hB
  have hsub : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X)))
      ⊆ (@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc X (2*X)))
        ∪ (@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc X (2*X))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases hc : 3 ∣ n
    · exact Or.inl ⟨hn.1, hn.2, hc⟩
    · exact Or.inr ⟨hn.1, hn.2, hc⟩
  have hstep : ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ)
      ≤ ((@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc X (2*X))).card : ℝ)
        + ((@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc X (2*X))).card : ℝ) := by
    have hs : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card
        ≤ ((@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc X (2*X)))
          ∪ (@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc X (2*X)))).card :=
      Finset.card_le_card hsub
    have hu : ((@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc X (2*X)))
          ∪ (@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc X (2*X)))).card
        ≤ (@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc X (2*X))).card
          + (@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc X (2*X))).card :=
      Finset.card_union_le _ _
    exact_mod_cast le_trans hs hu
  calc ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ)
      ≤ ((@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc X (2*X))).card : ℝ)
        + ((@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc X (2*X))).card : ℝ) := hstep
    _ ≤ ε / 2 * Real.sqrt (X : ℝ) + ε / 2 * Real.sqrt (X : ℝ) := by linarith
    _ = ε * Real.sqrt (X : ℝ) := by ring

