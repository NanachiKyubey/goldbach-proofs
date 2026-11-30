import Mathlib

-- child 1 zh: 上界 x7 模 3 余 0 时，存在幂节省大小的例外集，使区间内每个偶数都落在某个算术级数表示里。
-- child 1 en: For x7 congruent to 0 modulo 3, there is an exceptional set of power-saving size such that every even number in the range has a representation in one of the progressions.
-- child 2 zh: 上界 x7 模 3 不余 0 时的同一结论。
-- child 2 en: The same conclusion for x7 not congruent to 0 modulo 3.

theorem Conjectures.Cuts.Cutd9901d3bfa8e5e10d1bc1e74
  (h₁ : have x1 : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => if x2 % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => if x3 % (3 : ℕ) = (1 : ℕ) then (x3 + (2 : ℕ)) / (3 : ℕ) else x3 + (2 : ℕ); have x4 : ℕ → ℕ → Prop := fun (x4 x5 : ℕ) => (3 : ℕ) < (18 : ℕ) * x5 + x4 ∧ Nat.Prime ((18 : ℕ) * x5 + x4) ∧ (x2 x4 * x5 + x3 x4).primeFactorsList.length ≤ (2 : ℕ); have x5 : (x5 : ℕ) → ℕ → ZMod x5 → ZMod x5 := fun (x5 x6 : ℕ) (x7 : ZMod x5) => ((18 : ZMod x5) * x7 + ↑x6) * (↑(x2 x6) * x7 + ↑(x3 x6)); ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % 3 = 0 → ∃ (x9 : Finset ℕ), ↑x9.card ≤ x6 * ↑x7 ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧ ∀ x10 ∈ Finset.Icc (4 : ℕ) x7, x10 ∉ x9 → Even x10 → ∀ x14 ∈ x1, ∀ x16 ∈ x1, (x14 + x16) % (18 : ℕ) = x10 % (18 : ℕ) → (∀ (x19 : ℕ), Nat.Prime x19 → (5 : ℕ) ≤ x19 → ∀ (x22 : ZMod x19), ∃ (x23 : ZMod x19), x5 x19 x14 x23 * x5 x19 x16 (x22 - x23) ≠ (0 : ZMod x19)) → ∃ (x20 : ℕ) (x21 : ℕ), x4 x14 x20 ∧ x4 x16 x21 ∧ (18 : ℕ) * x20 + x14 + ((18 : ℕ) * x21 + x16) = x10)
  (h₂ : have x1 : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => if x2 % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => if x3 % (3 : ℕ) = (1 : ℕ) then (x3 + (2 : ℕ)) / (3 : ℕ) else x3 + (2 : ℕ); have x4 : ℕ → ℕ → Prop := fun (x4 x5 : ℕ) => (3 : ℕ) < (18 : ℕ) * x5 + x4 ∧ Nat.Prime ((18 : ℕ) * x5 + x4) ∧ (x2 x4 * x5 + x3 x4).primeFactorsList.length ≤ (2 : ℕ); have x5 : (x5 : ℕ) → ℕ → ZMod x5 → ZMod x5 := fun (x5 x6 : ℕ) (x7 : ZMod x5) => ((18 : ZMod x5) * x7 + ↑x6) * (↑(x2 x6) * x7 + ↑(x3 x6)); ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % 3 ≠ 0 → ∃ (x9 : Finset ℕ), ↑x9.card ≤ x6 * ↑x7 ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧ ∀ x10 ∈ Finset.Icc (4 : ℕ) x7, x10 ∉ x9 → Even x10 → ∀ x14 ∈ x1, ∀ x16 ∈ x1, (x14 + x16) % (18 : ℕ) = x10 % (18 : ℕ) → (∀ (x19 : ℕ), Nat.Prime x19 → (5 : ℕ) ≤ x19 → ∀ (x22 : ZMod x19), ∃ (x23 : ZMod x19), x5 x19 x14 x23 * x5 x19 x16 (x22 - x23) ≠ (0 : ZMod x19)) → ∃ (x20 : ℕ) (x21 : ℕ), x4 x14 x20 ∧ x4 x16 x21 ∧ (18 : ℕ) * x20 + x14 + ((18 : ℕ) * x21 + x16) = x10) :
  have x1 : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => if x2 % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => if x3 % (3 : ℕ) = (1 : ℕ) then (x3 + (2 : ℕ)) / (3 : ℕ) else x3 + (2 : ℕ); have x4 : ℕ → ℕ → Prop := fun (x4 x5 : ℕ) => (3 : ℕ) < (18 : ℕ) * x5 + x4 ∧ Nat.Prime ((18 : ℕ) * x5 + x4) ∧ (x2 x4 * x5 + x3 x4).primeFactorsList.length ≤ (2 : ℕ); have x5 : (x5 : ℕ) → ℕ → ZMod x5 → ZMod x5 := fun (x5 x6 : ℕ) (x7 : ZMod x5) => ((18 : ZMod x5) * x7 + ↑x6) * (↑(x2 x6) * x7 + ↑(x3 x6)); ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∃ (x9 : Finset ℕ), ↑x9.card ≤ x6 * ↑x7 ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧ ∀ x10 ∈ Finset.Icc (4 : ℕ) x7, x10 ∉ x9 → Even x10 → ∀ x14 ∈ x1, ∀ x16 ∈ x1, (x14 + x16) % (18 : ℕ) = x10 % (18 : ℕ) → (∀ (x19 : ℕ), Nat.Prime x19 → (5 : ℕ) ≤ x19 → ∀ (x22 : ZMod x19), ∃ (x23 : ZMod x19), x5 x19 x14 x23 * x5 x19 x16 (x22 - x23) ≠ (0 : ZMod x19)) → ∃ (x20 : ℕ) (x21 : ℕ), x4 x14 x20 ∧ x4 x16 x21 ∧ (18 : ℕ) * x20 + x14 + ((18 : ℕ) * x21 + x16) = x10 := by
  classical
  dsimp only at h₁ h₂ ⊢
  obtain ⟨C₁, hC₁, h₁'⟩ := h₁
  obtain ⟨C₂, hC₂, h₂'⟩ := h₂
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro x7 hx7
  have hnn : (0 : ℝ) ≤ (x7 : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg x7) _
  by_cases h : x7 % 3 = 0
  · obtain ⟨x9, hcard, hrest⟩ := h₁' x7 hx7 h
    refine ⟨x9, ?_, hrest⟩
    exact le_trans hcard (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hnn)
  · obtain ⟨x9, hcard, hrest⟩ := h₂' x7 hx7 h
    refine ⟨x9, ?_, hrest⟩
    exact le_trans hcard (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hnn)
