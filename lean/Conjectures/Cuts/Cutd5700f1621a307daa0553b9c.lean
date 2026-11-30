import Mathlib

-- child 1 zh: 同一结论，仅限 x2 ≤ 1000000 的有限分支。
-- child 1 en: The same bound restricted to the finite branch x2 <= 1000000.
-- child 2 zh: 同一结论，仅限 x2 > 1000000 的分支。
-- child 2 en: The same bound restricted to the branch x2 > 1000000.

theorem Conjectures.Cuts.Cutd5700f1621a307daa0553b9c
    (h₁ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 → x2 ≤ (1000000 : ℕ) →     ∀ x4 ⊆ Finset.range x2,       (2 : ℕ) ≤ x4.card →         ∃ (x7 : ℝ) (x8 : ℝ),           (0 : ℝ) < x7 ∧             x7 < (1 : ℝ) ∧               (0 : ℝ) < x8 ∧                 ∀ (x9 : ℕ),                   have x10 : ℕ := (x9 + (1 : ℕ)) / (2 : ℕ);                   have x11 : Fin x10 → ℕ := fun (x11 : Fin x10) => if (2 : ℕ) * (↑x11 : ℕ) + (1 : ℕ) = x9 then x2 ^ (↑x11 : ℕ) else x2 ^ (↑x11 : ℕ) + x2 ^ (x9 - (1 : ℕ) - (↑x11 : ℕ));                   ∀ x12 ⊆ Finset.range (x2 ^ x9), (∀ x14 ∈ x12, Even x14 ∧ ¬∃ (x16 : ℕ) (x17 : ℕ), Nat.Prime x16 ∧ Nat.Prime x17 ∧ x16 + x17 = x14) → ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ ≤ x8 * ((1 : ℝ) + (↑(x4.card ^ x10) : ℝ)) ^ ((1 : ℝ) - x7))
    (h₂ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 → (1000000 : ℕ) < x2 →     ∀ x4 ⊆ Finset.range x2,       (2 : ℕ) ≤ x4.card →         ∃ (x7 : ℝ) (x8 : ℝ),           (0 : ℝ) < x7 ∧             x7 < (1 : ℝ) ∧               (0 : ℝ) < x8 ∧                 ∀ (x9 : ℕ),                   have x10 : ℕ := (x9 + (1 : ℕ)) / (2 : ℕ);                   have x11 : Fin x10 → ℕ := fun (x11 : Fin x10) => if (2 : ℕ) * (↑x11 : ℕ) + (1 : ℕ) = x9 then x2 ^ (↑x11 : ℕ) else x2 ^ (↑x11 : ℕ) + x2 ^ (x9 - (1 : ℕ) - (↑x11 : ℕ));                   ∀ x12 ⊆ Finset.range (x2 ^ x9), (∀ x14 ∈ x12, Even x14 ∧ ¬∃ (x16 : ℕ) (x17 : ℕ), Nat.Prime x16 ∧ Nat.Prime x17 ∧ x16 + x17 = x14) → ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ ≤ x8 * ((1 : ℝ) + (↑(x4.card ^ x10) : ℝ)) ^ ((1 : ℝ) - x7)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∀ x4 ⊆ Finset.range x2,       (2 : ℕ) ≤ x4.card →         ∃ (x7 : ℝ) (x8 : ℝ),           (0 : ℝ) < x7 ∧             x7 < (1 : ℝ) ∧               (0 : ℝ) < x8 ∧                 ∀ (x9 : ℕ),                   have x10 : ℕ := (x9 + (1 : ℕ)) / (2 : ℕ);                   have x11 : Fin x10 → ℕ := fun (x11 : Fin x10) => if (2 : ℕ) * (↑x11 : ℕ) + (1 : ℕ) = x9 then x2 ^ (↑x11 : ℕ) else x2 ^ (↑x11 : ℕ) + x2 ^ (x9 - (1 : ℕ) - (↑x11 : ℕ));                   ∀ x12 ⊆ Finset.range (x2 ^ x9), (∀ x14 ∈ x12, Even x14 ∧ ¬∃ (x16 : ℕ) (x17 : ℕ), Nat.Prime x16 ∧ Nat.Prime x17 ∧ x16 + x17 = x14) → ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ ≤ x8 * ((1 : ℝ) + (↑(x4.card ^ x10) : ℝ)) ^ ((1 : ℝ) - x7)) := by
  dsimp only
  dsimp only at h₁ h₂
  intro x2 hx2
  by_cases hle : x2 ≤ (1000000 : ℕ)
  · exact h₁ x2 hx2 hle
  · exact h₂ x2 hx2 (not_le.mp hle)
