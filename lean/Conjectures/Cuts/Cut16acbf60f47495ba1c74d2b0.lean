import Mathlib

-- child 1 zh: 同一反射型例外界，仅限 2 ≤ x7 ≤ 1000000 的有限范围。
-- child 1 en: The same reflection-type exception bound restricted to 2 <= x7 <= 1000000.
-- child 2 zh: 同一反射型例外界，仅限 x7 > 1000000 的范围。
-- child 2 en: The same reflection-type exception bound restricted to x7 > 1000000.

theorem Conjectures.Cuts.Cut16acbf60f47495ba1c74d2b0
    (h₁ : have x1 : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => if x2 % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => if x3 % (3 : ℕ) = (1 : ℕ) then (x3 + (2 : ℕ)) / (3 : ℕ) else x3 + (2 : ℕ); have x4 : ℕ → ℕ → Prop := fun (x4 x5 : ℕ) => (3 : ℕ) < (18 : ℕ) * x5 + x4 ∧ Nat.Prime ((18 : ℕ) * x5 + x4) ∧ (x2 x4 * x5 + x3 x4).primeFactorsList.length ≤ (2 : ℕ); have x5 : (x5 : ℕ) → ℕ → ZMod x5 → ZMod x5 := fun (x5 x6 : ℕ) (x7 : ZMod x5) => ((18 : ZMod x5) * x7 + ↑x6) * (↑(x2 x6) * x7 + ↑(x3 x6)); ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 ≤ (1000000 : ℕ) → ∃ (x9 : Finset ℕ), ↑x9.card ≤ x6 * ↑x7 ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧ ∀ x10 ∈ Finset.Icc (4 : ℕ) x7, x10 ∉ x9 → Even x10 → ∀ x14 ∈ x1, ∀ x16 ∈ x1, (x14 + x16) % (18 : ℕ) = x10 % (18 : ℕ) → (∀ (x19 : ℕ), Nat.Prime x19 → (5 : ℕ) ≤ x19 → ∀ (x22 : ZMod x19), ∃ (x23 : ZMod x19), x5 x19 x14 x23 * x5 x19 x16 (x22 - x23) ≠ (0 : ZMod x19)) → ∃ (x20 : ℕ) (x21 : ℕ), x4 x14 x20 ∧ x4 x16 x21 ∧ (18 : ℕ) * x20 + x14 + ((18 : ℕ) * x21 + x16) = x10)
    (h₂ : have x1 : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => if x2 % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => if x3 % (3 : ℕ) = (1 : ℕ) then (x3 + (2 : ℕ)) / (3 : ℕ) else x3 + (2 : ℕ); have x4 : ℕ → ℕ → Prop := fun (x4 x5 : ℕ) => (3 : ℕ) < (18 : ℕ) * x5 + x4 ∧ Nat.Prime ((18 : ℕ) * x5 + x4) ∧ (x2 x4 * x5 + x3 x4).primeFactorsList.length ≤ (2 : ℕ); have x5 : (x5 : ℕ) → ℕ → ZMod x5 → ZMod x5 := fun (x5 x6 : ℕ) (x7 : ZMod x5) => ((18 : ZMod x5) * x7 + ↑x6) * (↑(x2 x6) * x7 + ↑(x3 x6)); ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → (1000000 : ℕ) < x7 → ∃ (x9 : Finset ℕ), ↑x9.card ≤ x6 * ↑x7 ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧ ∀ x10 ∈ Finset.Icc (4 : ℕ) x7, x10 ∉ x9 → Even x10 → ∀ x14 ∈ x1, ∀ x16 ∈ x1, (x14 + x16) % (18 : ℕ) = x10 % (18 : ℕ) → (∀ (x19 : ℕ), Nat.Prime x19 → (5 : ℕ) ≤ x19 → ∀ (x22 : ZMod x19), ∃ (x23 : ZMod x19), x5 x19 x14 x23 * x5 x19 x16 (x22 - x23) ≠ (0 : ZMod x19)) → ∃ (x20 : ℕ) (x21 : ℕ), x4 x14 x20 ∧ x4 x16 x21 ∧ (18 : ℕ) * x20 + x14 + ((18 : ℕ) * x21 + x16) = x10) :
    (have x1 : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => if x2 % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => if x3 % (3 : ℕ) = (1 : ℕ) then (x3 + (2 : ℕ)) / (3 : ℕ) else x3 + (2 : ℕ); have x4 : ℕ → ℕ → Prop := fun (x4 x5 : ℕ) => (3 : ℕ) < (18 : ℕ) * x5 + x4 ∧ Nat.Prime ((18 : ℕ) * x5 + x4) ∧ (x2 x4 * x5 + x3 x4).primeFactorsList.length ≤ (2 : ℕ); have x5 : (x5 : ℕ) → ℕ → ZMod x5 → ZMod x5 := fun (x5 x6 : ℕ) (x7 : ZMod x5) => ((18 : ZMod x5) * x7 + ↑x6) * (↑(x2 x6) * x7 + ↑(x3 x6)); ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∃ (x9 : Finset ℕ), ↑x9.card ≤ x6 * ↑x7 ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧ ∀ x10 ∈ Finset.Icc (4 : ℕ) x7, x10 ∉ x9 → Even x10 → ∀ x14 ∈ x1, ∀ x16 ∈ x1, (x14 + x16) % (18 : ℕ) = x10 % (18 : ℕ) → (∀ (x19 : ℕ), Nat.Prime x19 → (5 : ℕ) ≤ x19 → ∀ (x22 : ZMod x19), ∃ (x23 : ZMod x19), x5 x19 x14 x23 * x5 x19 x16 (x22 - x23) ≠ (0 : ZMod x19)) → ∃ (x20 : ℕ) (x21 : ℕ), x4 x14 x20 ∧ x4 x16 x21 ∧ (18 : ℕ) * x20 + x14 + ((18 : ℕ) * x21 + x16) = x10) := by
  dsimp only
  dsimp only at h₁ h₂
  rcases h₁ with ⟨C₁, hC₁, f₁⟩
  rcases h₂ with ⟨C₂, hC₂, f₂⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro x7 hx7
  have hpow : (0 : ℝ) ≤ (x7 : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  by_cases hle : x7 ≤ (1000000 : ℕ)
  · obtain ⟨x9, hc, hp⟩ := f₁ x7 hx7 hle
    exact ⟨x9, le_trans hc (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow), hp⟩
  · obtain ⟨x9, hc, hp⟩ := f₂ x7 hx7 (not_le.mp hle)
    exact ⟨x9, le_trans hc (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow), hp⟩
