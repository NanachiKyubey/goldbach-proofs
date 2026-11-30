import Mathlib

/-!
Bridge for L-goldbach-cut-faf7a3f63284dea7220001c5.

The frozen statement bounds the number of prime pairs with a long gap h.  The bridge splits the
counted set by whether the smaller prime is at most X/2, asks for half of the frozen bound on
each half, and adds the two cardinalities.
-/

-- child 1 zh: 小数素数不超过 X/2 的那一半，计数不超过冻结界的一半。
-- child 1 en: The half with the smaller prime at most X/2 carries at most half the frozen bound.

-- child 2 zh: 另一半同样不超过冻结界的一半。
-- child 2 en: The other half carries at most half the frozen bound.

theorem Conjectures.Cuts.Cut3a4c220b72a710735c6e1e18
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → (↑(({x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}).filter (fun x10 : ℕ => x10 ≤ x4 / 2)).card : ℝ) ≤ (1 / 2 : ℝ) * (((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / ((↑x10 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, ((↑x10 : ℝ) - (1 : ℝ)) / ((↑x10 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ)))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → (↑(({x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}).filter (fun x10 : ℕ => ¬ (x10 ≤ x4 / 2))).card : ℝ) ≤ (1 / 2 : ℝ) * (((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / ((↑x10 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, ((↑x10 : ℝ) - (1 : ℝ)) / ((↑x10 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → (↑{x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}.card : ℝ) ≤ (((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / ((↑x10 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, ((↑x10 : ℝ) - (1 : ℝ)) / ((↑x10 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ))) := by
  intro e he
  obtain ⟨N₁, hT₁⟩ := h₁ e he
  obtain ⟨N₂, hT₂⟩ := h₂ e he
  refine ⟨max N₁ N₂, fun X h hX hh1 hh2 hh3 => ?_⟩
  have hX1 : N₁ ≤ X := le_trans (le_max_left N₁ N₂) hX
  have hX2 : N₂ ≤ X := le_trans (le_max_right N₁ N₂) hX
  have b1 := hT₁ X h hX1 hh1 hh2 hh3
  have b2 := hT₂ X h hX2 hh1 hh2 hh3
  have hsum := Finset.card_filter_add_card_filter_not (s := ({x10 ∈ Finset.range (X + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + h ≤ X ∧ Nat.Prime (x10 + h)})) (fun x10 : ℕ => x10 ≤ X / 2)
  have hcardR : (↑({x10 ∈ Finset.range (X + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + h ≤ X ∧ Nat.Prime (x10 + h)}).card : ℝ) = (↑(({x10 ∈ Finset.range (X + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + h ≤ X ∧ Nat.Prime (x10 + h)}).filter (fun x10 : ℕ => x10 ≤ X / 2)).card : ℝ) + (↑(({x10 ∈ Finset.range (X + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + h ≤ X ∧ Nat.Prime (x10 + h)}).filter (fun x10 : ℕ => ¬ (x10 ≤ X / 2))).card : ℝ) := by
    rw [← hsum]
    push_cast
    ring
  rw [hcardR]
  linarith
