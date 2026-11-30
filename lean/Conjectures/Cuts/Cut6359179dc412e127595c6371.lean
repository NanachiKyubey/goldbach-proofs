import Mathlib

/-!
Bridge for the Gaussian-norm exceptional count on the right quarter.

The frozen statement asks for a power saving in the count of even targets in
the interval between half of X and five eighths of X that fail to be a sum of
two primes of the shape a squared plus b squared plus one.  This bridge splits
that interval at nine sixteenths of X and asks for the same shape of power
saving on each half, with half the constant.
-/

-- child 1 zh: 例外计数在 Icc (X/2+1) (9X/16) 上不超过 (1/16)·X^(1−δ)。
-- child 1 en: The exceptional count on Icc (X/2+1) (9X/16) is at most (1/16)*X^(1-delta).

-- child 2 zh: 同一计数在 Icc (9X/16+1) (5X/8) 上不超过 (1/16)·X^(1−δ)。
-- child 2 en: The same count on Icc (9X/16+1) (5X/8) is at most (1/16)*X^(1-delta).

theorem Conjectures.Cuts.Cut6359179dc412e127595c6371
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (↑(((Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) ((9 : ℕ) * X / (16 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) : ℝ) ≤ (1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) - δ))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (↑(((Finset.Icc ((9 : ℕ) * X / (16 : ℕ) + (1 : ℕ)) ((5 : ℕ) * X / (8 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) : ℝ) ≤ (1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) - δ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Icc (x3 / (2 : ℕ) + (1 : ℕ)) ((5 : ℕ) * x3 / (8 : ℕ)) | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6}.card ≤ (1 / 8 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1)) := by
  obtain ⟨δ₁, hδ₁0, hδ₁1, X₁, hb₁⟩ := h₁
  obtain ⟨δ₂, hδ₂0, hδ₂1, X₂, hb₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁1,
    max (max X₁ X₂) 2, ?_⟩
  intro X hX
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left X₁ X₂) (le_max_left (max X₁ X₂) 2)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right X₁ X₂) (le_max_left (max X₁ X₂) 2)) hX
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by
    have h : (1 : ℕ) ≤ X := by omega
    exact_mod_cast h
  have b1 := hb₁ X hX1
  have b2 := hb₂ X hX2
  have hsub : ((Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) ((5 : ℕ) * X / (8 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)) ⊆ ((Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) ((9 : ℕ) * X / (16 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)) ∪ ((Finset.Icc ((9 : ℕ) * X / (16 : ℕ) + (1 : ℕ)) ((5 : ℕ) * X / (8 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)) := by
    intro x5 hx5
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hx5 ⊢
    obtain ⟨⟨hlo, hhi⟩, hP⟩ := hx5
    by_cases h : x5 ≤ (9 : ℕ) * X / (16 : ℕ)
    · exact Or.inl ⟨⟨hlo, h⟩, hP⟩
    · have h2 : (9 : ℕ) * X / (16 : ℕ) < x5 := Nat.lt_of_not_le h
      exact Or.inr ⟨⟨by omega, hhi⟩, hP⟩
  have hcard : (((Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) ((5 : ℕ) * X / (8 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) ≤ (((Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) ((9 : ℕ) * X / (16 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) + (((Finset.Icc ((9 : ℕ) * X / (16 : ℕ) + (1 : ℕ)) ((5 : ℕ) * X / (8 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (↑(((Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) ((5 : ℕ) * X / (8 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) : ℝ) ≤ (↑(((Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) ((9 : ℕ) * X / (16 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) : ℝ) + (↑(((Finset.Icc ((9 : ℕ) * X / (16 : ℕ) + (1 : ℕ)) ((5 : ℕ) * X / (8 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) : ℝ) := by
    exact_mod_cast hcard
  have e1 : (X : ℝ) ^ ((1 : ℝ) - δ₁) ≤ (X : ℝ) ^ ((1 : ℝ) - min δ₁ δ₂) :=
    Real.rpow_le_rpow_of_exponent_le hXr (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X : ℝ) ^ ((1 : ℝ) - δ₂) ≤ (X : ℝ) ^ ((1 : ℝ) - min δ₁ δ₂) :=
    Real.rpow_le_rpow_of_exponent_le hXr (by linarith [min_le_right δ₁ δ₂])
  calc (↑(((Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) ((5 : ℕ) * X / (8 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) : ℝ)
      ≤ (↑(((Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) ((9 : ℕ) * X / (16 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) : ℝ) + (↑(((Finset.Icc ((9 : ℕ) * X / (16 : ℕ) + (1 : ℕ)) ((5 : ℕ) * X / (8 : ℕ))).filter (fun x5 : ℕ => Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6)).card) : ℝ) := hcardR
    _ ≤ (1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) - δ₁) + (1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) - δ₂) := by linarith
    _ ≤ (1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) - min δ₁ δ₂) + (1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) - min δ₁ δ₂) := by
        have m1 := mul_le_mul_of_nonneg_left e1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        have m2 := mul_le_mul_of_nonneg_left e2 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        linarith
    _ = (1 / 8 : ℝ) * (X : ℝ) ^ ((1 : ℝ) - min δ₁ δ₂) := by ring
