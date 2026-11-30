import Mathlib

/-! Cut of `L-goldbach-cut-546f72845d950eebca16af53` into two tail ranges.

child 1 zh: 10^24 < n ≤ 10^30。
child 1 en: 10^24 < n <= 10^30.
child 2 zh: n > 10^30。
child 2 en: n > 10^30.
-/

theorem Conjectures.Cuts.Cut31000198f089defe81b164c1
    (h1 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x8 : ℕ) (x9 x10 : ℕ → ℝ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x12 : ℝ) => x3 x8 x9 x12 * x3 x8 x10 x12 * x2 (-↑x8 * x12)) x11; ∃ (x9 : ℕ), ∀ x10 ≥ x9, (10 : ℕ) ^ (24 : ℕ) < x10 → x10 ≤ (10 : ℕ) ^ (30 : ℕ) → Even x10 → -↑x10 / (288 : ℝ) ≤ (x8 x10 (x7 x10) (x7 x10)).re)
    (h2 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x8 : ℕ) (x9 x10 : ℕ → ℝ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x12 : ℝ) => x3 x8 x9 x12 * x3 x8 x10 x12 * x2 (-↑x8 * x12)) x11; ∃ (x9 : ℕ), ∀ x10 ≥ x9, (10 : ℕ) ^ (30 : ℕ) < x10 → Even x10 → -↑x10 / (288 : ℝ) ≤ (x8 x10 (x7 x10) (x7 x10)).re) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x8 : ℕ) (x9 x10 : ℕ → ℝ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x12 : ℝ) => x3 x8 x9 x12 * x3 x8 x10 x12 * x2 (-↑x8 * x12)) x11; ∃ (x9 : ℕ), ∀ x10 ≥ x9, (10 : ℕ) ^ (24 : ℕ) < x10 → Even x10 → -↑x10 / (288 : ℝ) ≤ (x8 x10 (x7 x10) (x7 x10)).re) := by
  dsimp only [] at h1 h2 ⊢
  obtain ⟨N1, H1⟩ := h1
  obtain ⟨N2, H2⟩ := h2
  refine ⟨max N1 N2, ?_⟩
  intro n hn h24 he
  by_cases h : n ≤ (10 : ℕ) ^ (30 : ℕ)
  · exact H1 n (le_trans (le_max_left _ _) hn) h24 h he
  · push_neg at h
    exact H2 n (le_trans (le_max_right _ _) hn) h he
