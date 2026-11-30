import Mathlib

-- child 1 zh: 在每个充分大的倍增区间左半段 (X, X + X/2] 中，强哥猜例外偶数个数为 o(√X)。
-- child 1 en: On the left half (X, X + X/2] of each dyadic interval, the number of exceptional even Goldbach targets is o(√X).
-- child 2 zh: 在每个充分大的倍增区间右半段 (X + X/2, 2X] 中，强哥猜例外偶数个数为 o(√X)。
-- child 2 en: On the right half (X + X/2, 2X] of each dyadic interval, the number of exceptional even Goldbach targets is o(√X).

theorem Conjectures.Cuts.Cuta0e0a695e39d78dccb2a0ea9
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((Finset.Ioc X (X + X/2)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ))
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((Finset.Ioc (X + X/2) (2*X)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)) :
    (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)) := by
  intro bad ε hε
  obtain ⟨X₁, hX₁⟩ := h₁ (ε/2) (by linarith)
  obtain ⟨X₂, hX₂⟩ := h₂ (ε/2) (by linarith)
  have hiff : ∀ n : ℕ, bad n ↔ (4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p)) := by
    intro n
    have hex : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) ↔ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)) := by
      constructor
      · rintro ⟨p, q, hp, hq, hpq⟩
        have hq2 : 2 ≤ q := hq.two_le
        have hle : p ≤ n := by omega
        have hnp : n - p = q := by omega
        refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_⟩
        rw [hnp]
        exact hq
      · rintro ⟨p, hp, hpp, hnp⟩
        have hple : p ≤ n := by
          have := Finset.mem_range.mp hp
          omega
        exact ⟨p, n - p, hpp, hnp, by omega⟩
    exact ⟨fun h => ⟨h.1, h.2.1, fun hx => h.2.2 (hex.mpr hx)⟩, fun h => ⟨h.1, h.2.1, fun hx => h.2.2 (hex.mp hx)⟩⟩
  refine ⟨max X₁ X₂, ?_⟩
  intro X hX
  have b1 := hX₁ X (le_trans (le_max_left X₁ X₂) hX)
  have b2 := hX₂ X (le_trans (le_max_right X₁ X₂) hX)
  have hunion : Finset.Ioc X (2*X) = Finset.Ioc X (X + X/2) ∪ Finset.Ioc (X + X/2) (2*X) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hgoal : @Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))
      = (Finset.Ioc X (2*X)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p)) := by
    ext n
    rw [@Finset.mem_filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X)) n, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hiff n).mp h.2⟩, fun h => ⟨h.1, (hiff n).mpr h.2⟩⟩
  rw [hgoal]
  have hsplit : (Finset.Ioc X (2*X)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))
      = (Finset.Ioc X (X + X/2)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))
      ∪ (Finset.Ioc (X + X/2) (2*X)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p)) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Ioc X (2*X)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))).card
      ≤ ((Finset.Ioc X (X + X/2)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))).card
      + ((Finset.Ioc (X + X/2) (2*X)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hcardR : (((Finset.Ioc X (2*X)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ)
      ≤ (((Finset.Ioc X (X + X/2)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ)
      + (((Finset.Ioc (X + X/2) (2*X)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ) := by
    exact_mod_cast hcard
  linarith
