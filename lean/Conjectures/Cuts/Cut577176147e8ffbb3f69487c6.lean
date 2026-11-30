import Mathlib

-- child 1 zh: 有界基段 x3 ≤ 4096。存在常数 x1 与阈值 x2，使这一段上每个 x3 的中央带外偶例外集仍被一个大小不超过 x1 乘 x3 的 4/7 次幂的集合盖住，且盖不住的偶数有素数表示。
-- child 1 en: The bounded base segment x3 <= 4096: some constant x1 and threshold x2 keep the same exceptional-set bound and the same prime-representation conclusion on this finite range.
-- child 2 zh: 尾部区间 4096 ≤ x3。同一结论，自带常数与阈值。
-- child 2 en: The tail segment 4096 <= x3: the same conclusion with its own constant and threshold.

theorem Conjectures.Cuts.Cut577176147e8ffbb3f69487c6
    (h1 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, x3 ≤ 4096 → ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ ¬(2 : ℕ) * x7 ≤ (3 : ℕ) * x3}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re)
    (h2 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, 4096 ≤ x3 → ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ ¬(2 : ℕ) * x7 ≤ (3 : ℕ) * x3}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ ¬(2 : ℕ) * x7 ≤ (3 : ℕ) * x3}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re) := by
  classical
  obtain ⟨c1, hc1, t1, hP1⟩ := h1
  obtain ⟨c2, hc2, t2, hP2⟩ := h2
  refine ⟨max c1 c2, lt_max_of_lt_left hc1, max t1 t2, ?_⟩
  intro x3 hx3
  have ht1 : t1 ≤ x3 := le_trans (le_max_left t1 t2) hx3
  have ht2 : t2 ≤ x3 := le_trans (le_max_right t1 t2) hx3
  have hnn : (0 : ℝ) ≤ (x3 : ℝ) ^ (4 / 7 : ℝ) := Real.rpow_nonneg (by positivity) _
  by_cases hcut : x3 ≤ 4096
  · obtain ⟨s, hs, hmem⟩ := hP1 x3 ht1 hcut
    refine ⟨s, ?_, hmem⟩
    calc (s.card : ℝ) ≤ c1 * (x3 : ℝ) ^ (4 / 7 : ℝ) := hs
      _ ≤ max c1 c2 * (x3 : ℝ) ^ (4 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left c1 c2) hnn
  · obtain ⟨s, hs, hmem⟩ := hP2 x3 ht2 (le_of_lt (Nat.lt_of_not_le hcut))
    refine ⟨s, ?_, hmem⟩
    calc (s.card : ℝ) ≤ c2 * (x3 : ℝ) ^ (4 / 7 : ℝ) := hs
      _ ≤ max c1 c2 * (x3 : ℝ) ^ (4 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right c1 c2) hnn
