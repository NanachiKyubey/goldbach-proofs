import Mathlib

/-!
# 拆题：L-goldbach-gm-dirichlet-zero-count

父题把「零点集 Z 的存在与成员判定」和「该零点集上的显式计数误差」捆在同一个 ∃ 里。
拆法把二者分开：

* `child 1`：存在有限零点集 Z，其成员恰好是临界带内 |Im| ≤ T 的非平凡零点；
* `child 2`：给定任何满足上述成员判定的 Z，重数加权计数的显式误差界成立。

父题 ⇐ child 1 ∧ child 2：先取 Z，再把同一个 Z 交给 child 2 的误差界。
-/

-- child 1 zh: 本原狄利克雷特征 L 函数在临界带内 |Im| ≤ T 的非平凡零点构成有限集，且成员判定精确。
-- child 1 en: The nontrivial zeros of a primitive Dirichlet L-function with |Im| <= T form a finite set with an exact membership test.
-- child 2 zh: 对任何满足该成员判定的零点集，重数加权的零点计数满足显式误差界。
-- child 2 en: For any zero set satisfying that membership test the multiplicity-weighted zero count obeys the explicit error bound.

theorem Conjectures.Cuts.Cutb3f49e550f3f0257df64c98a
    (hSet : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      ∃ Z : Finset ℂ, ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0)
    (hCount : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      ∀ Z : Finset ℂ, (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0) →
      |((∑ ρ ∈ Z, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) - (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤ 0.35 * Real.log ((q : ℝ) * T) + 6.5) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ, (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0) ∧ |((∑ ρ ∈ Z, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) - (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤ 0.35 * Real.log ((q : ℝ) * T) + 6.5) := by
  intro q inst χ hχ T hT
  obtain ⟨Z, hZ⟩ := hSet q χ hχ T hT
  exact ⟨Z, hZ, hCount q χ hχ T hT Z hZ⟩
