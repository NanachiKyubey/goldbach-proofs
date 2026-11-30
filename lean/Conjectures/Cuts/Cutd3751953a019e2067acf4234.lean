import Mathlib

-- child 1 zh: 下段分支 x4 不超过十的十二次方。
-- child 1 en: Lower branch where x4 is at most ten to the twelfth power.
-- child 2 zh: 上段分支 x4 超过十的十二次方。
-- child 2 en: Upper branch where x4 is greater than ten to the twelfth power.

theorem Conjectures.Cuts.Cutd3751953a019e2067acf4234
    (h1 : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x4 ≤ (1000000000000 : ℕ) → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x10 ∈ Finset.Ico x4 (x4 + x5) | Odd x10 ∧ x1 x10 = (1 : ℕ)}.card ∧ (0 : ℕ) ≤ x4))
    (h2 : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (1000000000000 : ℕ) < x4 → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x10 ∈ Finset.Ico x4 (x4 + x5) | Odd x10 ∧ x1 x10 = (1 : ℕ)}.card ∧ (0 : ℕ) ≤ x4)) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x10 ∈ Finset.Ico x4 (x4 + x5) | Odd x10 ∧ x1 x10 = (1 : ℕ)}.card ∧ (0 : ℕ) ≤ x4) := by
  intro _
  obtain ⟨a1, ha1, n1, hn1⟩ := h1
  obtain ⟨a2, ha2, n2, hn2⟩ := h2
  refine ⟨max a1 a2, Nat.lt_of_lt_of_le ha1 (le_max_left a1 a2), max n1 n2, ?_⟩
  intro x4 x5 hx hsq hle hodd
  by_cases hB : x4 ≤ (1000000000000 : ℕ)
  · obtain ⟨hcard, hpos⟩ := hn1 x4 x5 (le_trans (le_max_left n1 n2) hx) hB hsq hle hodd
    exact ⟨le_trans hcard (Nat.mul_le_mul_right _ (le_max_left a1 a2)), hpos⟩
  · obtain ⟨hcard, hpos⟩ := hn2 x4 x5 (le_trans (le_max_right n1 n2) hx) (by omega) hsq hle hodd
    exact ⟨le_trans hcard (Nat.mul_le_mul_right _ (le_max_right a1 a2)), hpos⟩
