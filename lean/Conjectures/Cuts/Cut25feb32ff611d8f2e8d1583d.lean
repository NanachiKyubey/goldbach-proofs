import Mathlib

/-!
# Cut of `L-goldbach-cut-9f1be57250cb12a50413b978`

The frozen statement asks for one threshold beyond which the signed minor-arc integral with the
de-cohered weight stays above the linear floor minus nine n over eleven thousand five hundred
twenty.  This file isolates the two magnitude ranges that such a threshold has to cover and
proves that together they imply the frozen statement.

* premise one (magnitude range up to ten to the nineteenth): the same one-sided floor at every
  even n that is at most ten to the nineteenth.
* premise two (tail beyond ten to the nineteenth): the same floor at every even n strictly
  larger than ten to the nineteenth.

Combination: both ranges cover every even n, each bound holds from its own threshold onwards,
and the maximum of the two thresholds therefore works for the frozen statement.  The two pieces
are independent, so either can be attacked separately.
-/

-- child 1 zh: 存在阈值，使所有 n 不小于该阈值且 n ≤ 10^19 的偶数 n 满足去相干权重的次弧积分实部不小于 -9n/11520。
-- child 1 en: There is a threshold such that every even n which is at least the threshold and at most ten to the nineteenth has de-cohered minor-arc integral real part at least minus nine n over eleven thousand five hundred twenty.
-- child 2 zh: 存在阈值，使所有 n 不小于该阈值且大于 10^19 的偶数 n 满足同一一侧下界。
-- child 2 en: There is a threshold such that every even n which is at least the threshold and strictly larger than ten to the nineteenth satisfies the same one-sided lower bound.

theorem Conjectures.Cuts.Cut25feb32ff611d8f2e8d1583d
    (h₁ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (if x4 ^ (3 : ℕ) ≤ x2 then ↑(0 : ℝ) else if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * x1 (↑x4 * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x5 / (2 : ℕ)); have x6 : ℕ → ℝ → ℝ := fun (x6 : ℕ) (x7 : ℝ) => (∑ x8 ∈ Finset.range (x5 x6), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / ↑(x5 x6); ∃ (x7 : ℕ), ∀ x8 ≥ x7, Even x8 → x8 ≤ 10 ^ 19 → (-9 : ℝ) * ↑x8 / (11520 : ℝ) ≤ (∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 x8)ᶜ.indicator (fun (x12 : ℝ) => ↑((1 : ℝ) - x6 x8 x12) * x2 x8 x12 * x2 x8 x12 * x1 (-↑x8 * x12)) x11).re)
    (h₂ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (if x4 ^ (3 : ℕ) ≤ x2 then ↑(0 : ℝ) else if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * x1 (↑x4 * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x5 / (2 : ℕ)); have x6 : ℕ → ℝ → ℝ := fun (x6 : ℕ) (x7 : ℝ) => (∑ x8 ∈ Finset.range (x5 x6), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / ↑(x5 x6); ∃ (x7 : ℕ), ∀ x8 ≥ x7, Even x8 → 10 ^ 19 < x8 → (-9 : ℝ) * ↑x8 / (11520 : ℝ) ≤ (∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 x8)ᶜ.indicator (fun (x12 : ℝ) => ↑((1 : ℝ) - x6 x8 x12) * x2 x8 x12 * x2 x8 x12 * x1 (-↑x8 * x12)) x11).re) :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (if x4 ^ (3 : ℕ) ≤ x2 then ↑(0 : ℝ) else if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * x1 (↑x4 * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x5 / (2 : ℕ)); have x6 : ℕ → ℝ → ℝ := fun (x6 : ℕ) (x7 : ℝ) => (∑ x8 ∈ Finset.range (x5 x6), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / ↑(x5 x6); ∃ (x7 : ℕ), ∀ x8 ≥ x7, Even x8 → (-9 : ℝ) * ↑x8 / (11520 : ℝ) ≤ (∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 x8)ᶜ.indicator (fun (x12 : ℝ) => ↑((1 : ℝ) - x6 x8 x12) * x2 x8 x12 * x2 x8 x12 * x1 (-↑x8 * x12)) x11).re := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn he
  by_cases hle : n ≤ 10 ^ 19
  · exact hN₁ n (le_trans (le_max_left N₁ N₂) hn) he hle
  · exact hN₂ n (le_trans (le_max_right N₁ N₂) hn) he (Nat.lt_of_not_le hle)
