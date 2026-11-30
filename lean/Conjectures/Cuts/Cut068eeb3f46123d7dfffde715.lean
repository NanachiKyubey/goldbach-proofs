import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

-- child 1 zh: 二进网格尺寸恒等式：当 k ≥ 12 时，B * H = n / 8，且区间 [n/2, n/2 + B * H) 上的哥德巴赫加权和等于 [n/2, n/2 + n/8) 上的和。
-- child 1 en: Dyadic grid size identity: for k >= 12, B * H = n / 8 and the Goldbach sum over Ico (n/2) (n/2 + B * H) equals the sum over Ico (n/2) (n/2 + n/8).
-- child 2 zh: 化简区间 [n/2, n/2 + n/8) 上的哥德巴赫加权和减去块均值乘积之和，在 k ≥ 12 时满足单侧下界 -n/64。
-- child 2 en: Simplified scale-by-scale one-sided lower bound -n/64 for the Ico (n/2) (n/2 + n/8) Goldbach sum minus the sum of cell-mean products for k >= 12.

theorem Conjectures.Cuts.Cut068eeb3f46123d7dfffde715
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ);
      ∀ x3 : ℕ, (12 : ℕ) ≤ x3 →
      have x5 : ℕ := (2 : ℕ) ^ x3;
      have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));
      have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));
      x7 * x6 = x5 / (8 : ℕ) ∧
      (∑ x11 ∈ Finset.Ico (x5 / (2 : ℕ)) (x5 / (2 : ℕ) + x7 * x6), x1 x11 * x1 (x5 - x11)) =
      ∑ x11 ∈ Finset.Ico (x5 / (2 : ℕ)) (x5 / (2 : ℕ) + x5 / (8 : ℕ)), x1 x11 * x1 (x5 - x11))
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ);
      ∃ (x2 : ℕ),
      ∀ x3 ≥ x2, (12 : ℕ) ≤ x3 →
      have x5 : ℕ := (2 : ℕ) ^ x3;
      have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));
      have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));
      have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;
      have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);
      have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);
      -↑x5 / (64 : ℝ) ≤ ∑ x11 ∈ Finset.Ico (x5 / (2 : ℕ)) (x5 / (2 : ℕ) + x5 / (8 : ℕ)), x1 x11 * x1 (x5 - x11) - ∑ x11 ∈ Finset.range x7, ((∑ x12 ∈ Finset.range x6, x9 x11 x12) * ∑ x12 ∈ Finset.range x6, x10 x11 x12) / ↑x6)
    : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     -↑x5 / (64 : ℝ) ≤ ∑ x11 ∈ Finset.Ico (x5 / (2 : ℕ)) (x5 / (2 : ℕ) + x7 * x6), x1 x11 * x1 (x5 - x11) - ∑ x11 ∈ Finset.range x7, ((∑ x12 ∈ Finset.range x6, x9 x11 x12) * ∑ x12 ∈ Finset.range x6, x10 x11 x12) / ↑x6) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨K, hK⟩ := h₂
  refine ⟨max K 12, fun x3 hx3 => ?_⟩
  have hkK : K ≤ x3 := (le_max_left K 12).trans hx3
  have hk12 : 12 ≤ x3 := (le_max_right K 12).trans hx3
  rw [(h₁ x3 hk12).2]
  exact hK x3 hkK hk12
