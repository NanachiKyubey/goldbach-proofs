import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

open scoped DirichletCharacter

-- child 1 zh: 狄利克雷 L 函数在实部大于 7/8 的区域无零点，主特征在 1 的极点除外。
-- child 1 en: Dirichlet L-functions have no zeros to the right of 7/8 away from the principal pole.
-- child 2 zh: 证明本题固定截断函数在对数坐标中的二阶 Gevrey 导数界。
-- child 2 en: Prove the order-two Gevrey derivative bound in logarithmic coordinates for the frozen cutoff.
-- child 3 zh: 在 7/8 无零点条件下，证明任意满足论文光滑截断假设的冯·曼戈尔特次弧四阶矩估计。
-- child 3 en: Under the 7/8 zero-free condition, prove the minor-arc von Mangoldt fourth moment for every admissible smooth weight.

theorem Conjectures.Cuts.Cut3a673901d7adf3f74794b320
    (zeroFree : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0)
    (cutoffGevrey :
      let w : ℝ → ℝ := fun y => (16 * y - 1).smoothTransition * (15 - 16 * y).smoothTransition
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (j : ℕ) (t : ℝ),
        |iteratedDeriv j (fun v => w (Real.exp v)) t| ≤ A * B ^ j * (j.factorial : ℝ) ^ (2 : ℕ))
    (fourthMoment :
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ w : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ (j : WithTop ℕ∞) w) → HasCompactSupport w → tsupport w ⊆ Set.Ioo 0 1 →
        (∀ y : ℝ, w y ∈ Set.Icc 0 1) →
        (∀ y ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), w y = 1) →
        (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (j : ℕ) (t : ℝ),
          |iteratedDeriv j (fun v => w (Real.exp v)) t| ≤
            A * B ^ j * (j.factorial : ℝ) ^ (2 : ℕ)) →
        let wave : ℕ → ℝ → ℂ := fun X α =>
          ∑ n ∈ Finset.range (X + 1),
            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n * w ((n : ℝ) / (X : ℝ))) : ℂ) *
              (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ)
                (α : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))
        let arcs : ℝ → ℕ → Set ℝ := fun κ X =>
          ⋃ (q : ℕ), ⋃ (a : ℤ),
            if 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ κ ∧ a.natAbs.Coprime q then
              Set.Icc ((a : ℝ) / (q : ℝ) - (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ)))
                ((a : ℝ) / (q : ℝ) + (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ)))
            else ∅
        ∃ κ : ℝ, (4 / 9 : ℝ) < κ ∧ κ < 9 / 20 ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ,
          ∀ X ≥ X₀, (∫ α in (0 : ℝ)..1, (arcs κ X)ᶜ.indicator
            (fun β => ‖wave X β‖ ^ (4 : ℕ)) α) ≤
              C * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ (100 : ℕ)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x3 : ℝ), (4 / 9 : ℝ) < x3 ∧ x3 < (9 / 20 : ℝ) ∧ ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x2 x3 x6)ᶜ.indicator (fun (x9 : ℝ) => ‖x1 x6 x9‖ ^ (2 : ℕ) * ‖x1 x6 x9‖ ^ (2 : ℕ)) x8 ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ)) := by
  let w : ℝ → ℝ := fun y => (16 * y - 1).smoothTransition * (15 - 16 * y).smoothTransition
  have hleft : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : ℝ => 16 * y - 1) := by fun_prop
  have hright : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : ℝ => 15 - 16 * y) := by fun_prop
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) w :=
    (Real.smoothTransition.contDiff.comp hleft).mul
      (Real.smoothTransition.contDiff.comp hright)
  have hsupp : tsupport w ⊆ Set.Icc (1 / 16 : ℝ) (15 / 16) := by
    apply closure_minimal _ isClosed_Icc
    intro y hy
    change w y ≠ 0 at hy
    constructor
    · by_contra! h
      exact hy (show w y = 0 by
        dsimp [w]
        rw [Real.smoothTransition.zero_of_nonpos (show 16 * y - 1 ≤ 0 by linarith), zero_mul])
    · by_contra! h
      exact hy (show w y = 0 by
        dsimp [w]
        rw [Real.smoothTransition.zero_of_nonpos (show 15 - 16 * y ≤ 0 by linarith), mul_zero])
  have hcompact : HasCompactSupport w := isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  have hinterior : tsupport w ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro y hy
    have bounds := hsupp hy
    exact ⟨by linarith [bounds.1], by linarith [bounds.2]⟩
  have hrange (y : ℝ) : w y ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [w]
    refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
    calc
      _ ≤ 1 * (15 - 16 * y).smoothTransition :=
        mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using Real.smoothTransition.le_one (15 - 16 * y)
  have hplateau (y : ℝ) (hy : y ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) : w y = 1 := by
    dsimp [w]
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 16 * y - 1 by linarith [hy.1]),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 15 - 16 * y by linarith [hy.2]), one_mul]
  have hfinite (j : ℕ) : ContDiff ℝ (j : WithTop ℕ∞) w := by
    exact hsmooth.of_le (by exact_mod_cast le_top)
  simpa only [← pow_add] using
    (fourthMoment zeroFree w hfinite hcompact hinterior hrange hplateau cutoffGevrey)
