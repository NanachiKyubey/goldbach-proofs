import Mathlib

-- child 1 zh: 在起始段 [4, X/2] 上，哥猜例外偶数个数不超过 C 乘以 X 的 4/7+e 次幂。
-- child 1 en: On the starting segment [4, X/2] the exceptional even count is at most C times X to the power 4/7 plus e.
-- child 2 zh: 在剩余段 (X/2, X] 上，同类例外个数有同样的界。
-- child 2 en: On the remaining segment (X/2, X] the same exceptional count obeys the same bound.

theorem Conjectures.Cuts.Cutc6a69cba61841e2cabb1d108
    (h₁ : ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X → ((((Finset.Icc 4 (X/2)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C * (X:ℝ)^(4/7 + e)))
    (h₂ : ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X → ((((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C * (X:ℝ)^(4/7 + e))) :
    (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ C * (X:ℝ) ^ (4/7 + e)) := by
  intro bad e he
  obtain ⟨C₁, N₁, hC₁, hN₁⟩ := h₁ e he
  obtain ⟨C₂, N₂, hC₂, hN₂⟩ := h₂ e he
  refine ⟨C₁ + C₂, max (max N₁ N₂) 8, by linarith, ?_⟩
  intro X hX
  have hXt1 : N₁ ≤ X := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) 8)) hX
  have hXt2 : N₂ ≤ X := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) 8)) hX
  have hX8 : 8 ≤ X := le_trans (le_max_right (max N₁ N₂) 8) hX
  have b1 := hN₁ X hXt1
  have b2 := hN₂ X hXt2
  have hex : ∀ n : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) ↔ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq⟩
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
  have hsub : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)) ⊆
      ((Finset.Icc 4 (X/2)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))) ∪ ((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, hbad⟩ := hn
    have hb : 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)) := by
      have h := hbad
      simp only [bad] at h
      exact ⟨h.1, h.2.1, fun hx => h.2.2 ((hex n).mpr hx)⟩
    rcases Finset.mem_Icc.mp hmem with ⟨hlo, hhi⟩
    by_cases h : n ≤ X/2
    · exact Or.inl ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hb⟩
    · have hgt : X/2 < n := by omega
      exact Or.inr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hb⟩
  have hcard := Finset.card_le_card hsub
  have hcu := Finset.card_union_le ((Finset.Icc 4 (X/2)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))) ((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p))))
  have hnat : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card
      ≤ ((Finset.Icc 4 (X/2)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card + ((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card := le_trans hcard hcu
  have hR : ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ)
      ≤ (((Finset.Icc 4 (X/2)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) + (((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) := by
    exact_mod_cast hnat
  have hid : (C₁ + C₂) * (X:ℝ)^(4/7 + e) = C₁ * (X:ℝ)^(4/7 + e) + C₂ * (X:ℝ)^(4/7 + e) := by ring
  linarith [hR, b1, b2, hid]
