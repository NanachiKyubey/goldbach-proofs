import Mathlib

-- child 1 zh: 上限为 x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) 的带位移区间，带符号超额至多为 n/73728。
-- child 1 en: The band with upper end x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ): the signed excess is at most n/73728.
-- child 2 zh: 上限为 x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) 以上的带位移区间，带符号超额至多为 n/73728。
-- child 2 en: The band above x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ): the signed excess is at most n/73728.

theorem Conjectures.Cuts.Cut6c3c907ff09623779e9cd520
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (73728 : ℝ))
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (73728 : ℝ)) :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (36864 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  obtain ⟨N1, hN1⟩ := h₁
  obtain ⟨N2, hN2⟩ := h₂
  refine ⟨max N1 N2, ?_⟩
  intro x13 hx13 hev
  have hb1 := hN1 x13 (le_trans (le_max_left N1 N2) hx13) hev
  have hb2 := hN2 x13 (le_trans (le_max_right N1 N2) hx13) hev
  have hsplit :
      (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ))
      = (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ))
        + (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) := by
    calc
      (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ))
          = ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
            ((if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) + (if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ))) := by
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hq : x13.sqrt < x
            ·
              by_cases hq2 : x13 / (2 : ℕ) + x13 / (4 : ℕ) < x
              ·
                by_cases hA : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ)
                ·
                  by_cases hB : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ)
                  ·
                    have hphB : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x) := Nat.not_lt.mpr hB
                    simp [hq, hq2, hA, hB, hphB] <;> omega
                  ·
                    have hphB : x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x := Nat.lt_of_not_ge hB
                    simp [hq, hq2, hA, hB, hphB] <;> omega
                ·
                  by_cases hB : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ)
                  ·
                    have hphB : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x) := Nat.not_lt.mpr hB
                    simp [hq, hq2, hB, hA, hphB] <;> omega
                  ·
                    have hphB : x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x := Nat.lt_of_not_ge hB
                    simp [hq, hq2, hA, hB, hphB] <;> omega
              ·
                by_cases hA : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ)
                ·
                  by_cases hB : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ)
                  ·
                    have hphB : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x) := Nat.not_lt.mpr hB
                    simp [hq, hA, hB, hq2, hphB] <;> omega
                  ·
                    have hphB : x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x := Nat.lt_of_not_ge hB
                    simp [hq, hA, hq2, hB, hphB] <;> omega
                ·
                  by_cases hB : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ)
                  ·
                    have hphB : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x) := Nat.not_lt.mpr hB
                    simp [hq, hB, hq2, hA, hphB] <;> omega
                  ·
                    have hphB : x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x := Nat.lt_of_not_ge hB
                    simp [hq, hq2, hA, hB, hphB] <;> omega
            ·
              by_cases hq2 : x13 / (2 : ℕ) + x13 / (4 : ℕ) < x
              ·
                by_cases hA : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ)
                ·
                  by_cases hB : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ)
                  ·
                    have hphB : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x) := Nat.not_lt.mpr hB
                    simp [hq2, hA, hB, hq, hphB] <;> omega
                  ·
                    have hphB : x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x := Nat.lt_of_not_ge hB
                    simp [hq2, hA, hq, hB, hphB] <;> omega
                ·
                  by_cases hB : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ)
                  ·
                    have hphB : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x) := Nat.not_lt.mpr hB
                    simp [hq2, hB, hq, hA, hphB] <;> omega
                  ·
                    have hphB : x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x := Nat.lt_of_not_ge hB
                    simp [hq2, hq, hA, hB, hphB] <;> omega
              ·
                by_cases hA : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ)
                ·
                  by_cases hB : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ)
                  ·
                    have hphB : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x) := Nat.not_lt.mpr hB
                    simp [hA, hB, hq, hq2, hphB] <;> omega
                  ·
                    have hphB : x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x := Nat.lt_of_not_ge hB
                    simp [hA, hq, hq2, hB, hphB] <;> omega
                ·
                  by_cases hB : x ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ)
                  ·
                    have hphB : ¬ (x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x) := Nat.not_lt.mpr hB
                    simp [hB, hq, hq2, hA, hphB] <;> omega
                  ·
                    have hphB : x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x := Nat.lt_of_not_ge hB
                    simp [hq, hq2, hA, hB, hphB] <;> omega
      _ = (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) + (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) := by
        rw [Finset.sum_add_distrib]
  rw [hsplit]
  calc (2 : ℝ) * ((∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) + (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)))
      = (2 : ℝ) * (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) + (2 : ℝ) * (∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
          if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (8 : ℕ) < x16 ∧ x16 ≤ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) := by ring
    _ ≤ ↑x13 / (73728 : ℝ) + ↑x13 / (73728 : ℝ) := by linarith
    _ = ↑x13 / (36864 : ℝ) := by ring
