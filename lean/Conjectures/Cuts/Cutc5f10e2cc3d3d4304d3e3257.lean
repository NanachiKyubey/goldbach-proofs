import Mathlib

-- child 1 zh: 在窗口左半段上，哥猜例外偶数个数不超过 C 乘以 H 的 1−δ 次幂。
-- child 1 en: On the left half-window the exceptional even count is at most C times H to the power 1-delta.
-- child 2 zh: 在窗口右半段上，同类例外个数有同样的幂次界。
-- child 2 en: On the right half-window the same exceptional count obeys the same power bound.

theorem Conjectures.Cuts.Cutc5f10e2cc3d3d4304d3e3257
    (h₁ : ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → ((((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card:ℝ)) ≤ C*(H:ℝ)^(1-δ))
    (h₂ : ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → ((((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card:ℝ)) ≤ C*(H:ℝ)^(1-δ)) :
    (by
  classical
  exact ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)^(1-δ)) := by
  classical
  intro ε hε
  obtain ⟨δ₁, C₁, hδ₁, hδ₁u, hC₁, T₁, hT₁⟩ := h₁ ε hε
  obtain ⟨δ₂, C₂, hδ₂, hδ₂u, hC₂, T₂, hT₂⟩ := h₂ ε hε
  refine ⟨min δ₁ δ₂, C₁ + C₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, by linarith, max (max T₁ T₂) 1, ?_⟩
  intro X H hX hH hXH
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast le_trans (le_max_right (max T₁ T₂) 1) hX
  have hXt1 : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hXt2 : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hXpos : (0:ℝ) < (X:ℝ) := by linarith
  have hpowpos : (0:ℝ) < (X:ℝ)^((7:ℝ)/120 + ε) := Real.rpow_pos_of_pos hXpos _
  have hHpos : (0:ℝ) < (H:ℝ) := lt_of_lt_of_le hpowpos hXH
  have hHne : H ≠ 0 := by
    intro h0
    rw [h0] at hHpos
    simp at hHpos
  have hH1 : (1:ℝ) ≤ (H:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hHne
  have b1 := hT₁ X H hXt1 hH hXH
  have b2 := hT₂ X H hXt2 hH hXH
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
  have hsub : ((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))) ⊆
      ((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))) ∪ ((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, heven, hno⟩ := hn
    have hb : ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)) := fun hx => hno ((hex n).mpr hx)
    rcases Finset.mem_Icc.mp hmem with ⟨hlo, hhi⟩
    by_cases h : n ≤ X - H/2
    · exact Or.inl ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heven, hb⟩
    · have hgt : X - H/2 < n := by omega
      exact Or.inr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heven, hb⟩
  have hcard := Finset.card_le_card hsub
  have hcu := Finset.card_union_le ((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))) ((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p))))
  have hnat : ((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card
      ≤ ((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card + ((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card := le_trans hcard hcu
  have hR : (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card : ℝ)
      ≤ (((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) + (((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) := by
    exact_mod_cast hnat
  have e1 : (H:ℝ)^(1-δ₁) ≤ (H:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (H:ℝ)^(1-δ₂) ≤ (H:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C₁ * (H:ℝ)^(1-min δ₁ δ₂) := le_trans b1 (mul_le_mul_of_nonneg_left e1 (le_of_lt hC₁))
  have c2 : (((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C₂ * (H:ℝ)^(1-min δ₁ δ₂) := le_trans b2 (mul_le_mul_of_nonneg_left e2 (le_of_lt hC₂))
  have hid : (C₁ + C₂) * (H:ℝ)^(1-min δ₁ δ₂) = C₁ * (H:ℝ)^(1-min δ₁ δ₂) + C₂ * (H:ℝ)^(1-min δ₁ δ₂) := by ring
  linarith [hR, c1, c2, hid]
