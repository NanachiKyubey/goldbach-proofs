import Mathlib

/-!
# Cut of `L-goldbach-cut-110f8ec1eedb468a4b32f7d1`

The frozen statement asks: for every `ε > 0`, for a threshold beyond which the real part of the
complementary coefficient on the complement of the major arcs, taken at the dyadic target `2^k`,
is at least `-ε * 2^k`.

The dyadic index is split by parity.  Every exponent is even or odd, so an estimate at every even
exponent together with an estimate at every odd exponent gives the frozen statement, and the two
thresholds combine by `max`.

* `h₁` (even exponents): for every `ε > 0` there is a threshold beyond which the one-sided bound
  holds at every even dyadic exponent.
* `h₂` (odd exponents): the same one-sided bound at every odd dyadic exponent.

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is a case split on the parity of the dyadic index.
-/

-- child 1 zh: 对每个 ε > 0，存在阈值，使得在所有偶数 dyadic 指数上，主弧补集上的补系数实部满足单侧下界 -ε·2^k。
-- child 1 en: For every ε > 0 there is a threshold beyond which the real part of the complementary coefficient on the major-arc complement obeys the one-sided bound -ε·2^k at every even dyadic exponent.
-- child 2 zh: 同一下界在所有奇数 dyadic 指数上成立。
-- child 2 en: The same one-sided bound -ε·2^k holds at every odd dyadic exponent.

theorem Conjectures.Cuts.Cut10bd00d944f291101d6781a9
    (h₁ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); ∀ (x6 : ℝ),   (0 : ℝ) < x6 →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8, Even x9 →         have x11 : ℕ := (2 : ℕ) ^ x9;         -(x6 * ↑x11) ≤ (intervalIntegral ((x4 x11)ᶜ.indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re)
    (h₂ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); ∀ (x6 : ℝ),   (0 : ℝ) < x6 →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8, Odd x9 →         have x11 : ℕ := (2 : ℕ) ^ x9;         -(x6 * ↑x11) ≤ (intervalIntegral ((x4 x11)ᶜ.indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); ∀ (x6 : ℝ),   (0 : ℝ) < x6 →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8,         have x11 : ℕ := (2 : ℕ) ^ x9;         -(x6 * ↑x11) ≤ (intervalIntegral ((x4 x11)ᶜ.indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re) := by
  intro x1 x2 x3 x4 x5
  intro x6 hε
  obtain ⟨N₁, hN₁⟩ := h₁ x6 hε
  obtain ⟨N₂, hN₂⟩ := h₂ x6 hε
  refine ⟨max N₁ N₂, ?_⟩
  intro x9 hx9
  rcases Nat.even_or_odd x9 with hev | hodd
  · exact hN₁ x9 (le_trans (le_max_left _ _) hx9) hev
  · exact hN₂ x9 (le_trans (le_max_right _ _) hx9) hodd
