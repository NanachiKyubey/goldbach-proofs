import Mathlib

-- child 1 zh: 极长段位移尾段的近端：位移满足 ⌊n/2⌋ + ⌊n/4⌋ < h ≤ ⌊n/2⌋ + ⌊n/4⌋ + ⌊n/8⌋ 的部分，带符号超额至多为 n/36864。
-- child 1 en: Near part of the far extreme tail: over the shifts with floor(n/2) + floor(n/4) below h and h at most floor(n/2) + floor(n/4) + floor(n/8), the signed excess is at most n/36864.
-- child 2 zh: 极长段位移尾段的极端：位移满足 ⌊n/2⌋ + ⌊n/4⌋ + ⌊n/8⌋ < h 的部分，带符号超额至多为 n/36864。
-- child 2 en: Extreme part of the far extreme tail: over the shifts above floor(n/2) + floor(n/4) + floor(n/8), the signed excess is at most n/36864.

theorem Conjectures.Cuts.Cutcced202aa6fe6f0b3a3073bf
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (36864 : ℝ))
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (36864 : ℝ)) :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (18432 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  obtain ⟨N1, hN1⟩ := h₁
  obtain ⟨N2, hN2⟩ := h₂
  refine ⟨max N1 N2, ?_⟩
  intro x13 hx13 hev
  have hb1 := hN1 x13 (le_trans (le_max_left N1 N2) hx13) hev
  have hb2 := hN2 x13 (le_trans (le_max_right N1 N2) hx13) hev
  have hsplit :
      (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ))
      = (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ))
        + (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) := by
    calc
      (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ))
          = ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
            ((if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) + (if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ))) := by
            apply Finset.sum_congr rfl
            intro x hx
            by_cases h1 : x13.sqrt < x
            · by_cases hq : x13 / (2 : ℕ) + x13 / (4 : ℕ) < x
              · by_cases h3 : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ)
                · have hp : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x) := by omega
                  simp [h1, hq, h3, hp]
                · have hp : x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x := by omega
                  simp [h1, hq, h3, hp]
              · have hp : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x) := by omega
                simp [h1, hq, hp]
            · have hp : ¬ (x13.sqrt < x) := by omega
              simp [hp]
      _ = (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) + (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) := by
        rw [Finset.sum_add_distrib]
  rw [hsplit]
  calc (2 : ℝ) * ((∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) + (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)))
      = (2 : ℝ) * (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) + (2 : ℝ) * (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) := by ring
    _ ≤ ↑x13 / (36864 : ℝ) + ↑x13 / (36864 : ℝ) := by linarith
    _ = ↑x13 / (18432 : ℝ) := by ring
