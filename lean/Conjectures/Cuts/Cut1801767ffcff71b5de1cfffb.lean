import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

-- child 1 zh: 在原布尔性、稀疏性与尺寸条件下，同时保留矩形面积并使限制矩阵降秩，不要求颜色或误差率。
-- child 1 en: On the original Boolean, dimension and density domain, retain rectangle area while reducing the rank of the restricted matrix, without a color assumption.
-- child 2 zh: 在任意非空限制中，基列决定行模式；相同行配以多数颜色的列，给出费用仅依赖限制秩的单色矩形。
-- child 2 en: On any nonempty restriction, group equal row patterns on basis columns and take majority-color columns to obtain a monochromatic subrectangle at cost two to its rank plus one.

theorem Conjectures.Cuts.Cut1801767ffcff71b5de1cfffb
    (compress :
      let scale (R : ℕ) : ℝ := (R : ℝ) ^ (49999 / 100000 : ℝ)
      ∃ c : ℝ, 0 < c ∧ ∀ R m n : ℕ, 1000 ≤ R → 0 < m → 0 < n → m ≤ 2 ^ R → n ≤ 2 ^ R →
        ∀ M : Matrix (Fin m) (Fin n) ℝ, (∀ i j, M i j = 0 ∨ M i j = 1) →
          M.rank ≤ R + 1 → 2 * Nat.card {z : Fin m × Fin n // M z.1 z.2 = 1} ≤ m * n →
          ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), A.Nonempty ∧ B.Nonempty ∧
            (m : ℝ) * n ≤ (A.card : ℝ) * B.card * (2 : ℝ) ^ (c * scale R) ∧
            ((M.submatrix (fun i : A => i.val) (fun j : B => j.val)).rank : ℝ) ≤ scale R)
    (patterns : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), (∀ i j, M i j = 0 ∨ M i j = 1) →
      ∀ (A : Finset (Fin m)) (B : Finset (Fin n)), A.Nonempty → B.Nonempty →
        ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (b : ℝ), I ⊆ A ∧ J ⊆ B ∧
          (b = 0 ∨ b = 1) ∧ (∀ i ∈ I, ∀ j ∈ J, M i j = b) ∧
          (A.card : ℝ) * B.card ≤ (I.card : ℝ) * J.card * (2 : ℝ) ^ ((M.submatrix (fun i : A => i.val) (fun j : B => j.val)).rank + 1)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 + (1 : ℕ) → (2 : ℕ) * Nat.card { x13 : Fin x3 × Fin x4 // x10 x13.1 x13.2 = (1 : ℝ) } ≤ x3 * x4 → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (x16 = (0 : ℝ) ∨ x16 = (1 : ℝ)) ∧ (4 : ℕ) * (x2 + (3 : ℕ)) * Nat.card { x17 : Fin x3 × Fin x4 // x17 ∈ x14.product x15 ∧ x10 x17.1 x17.2 ≠ x16 } ≤ x14.card * x15.card ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨c, hc, shrink⟩ := compress
  refine ⟨c + 2, add_pos hc (by norm_num), ?_⟩
  intro R m n hR hm hn hmR hnR M hBool hRank hDensity
  let t : ℝ := (R : ℝ) ^ (49999 / 100000 : ℝ)
  obtain ⟨A, B, hA, hB, hArea, hLow⟩ := shrink R m n hR hm hn hmR hnR M hBool hRank hDensity
  obtain ⟨I, J, b, _hI, _hJ, hb, hMono, hPattern⟩ := patterns m n M hBool A B hA hB
  let d : ℕ := (M.submatrix (fun i : A => i.val) (fun j : B => j.val)).rank
  refine ⟨I, J, b, hb, ?_, ?_⟩
  · letI : IsEmpty {z : Fin m × Fin n // z ∈ I.product J ∧ M z.1 z.2 ≠ b} :=
      ⟨fun z => z.property.2 (hMono z.val.1 (Finset.mem_product.mp z.property.1).1
        z.val.2 (Finset.mem_product.mp z.property.1).2)⟩
    simp only [Nat.card_of_isEmpty, Nat.mul_zero, Nat.zero_le]
  · have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast (show 1 ≤ R from (by decide : 1 ≤ 1000).trans hR)
    have ht : 1 ≤ t := Real.one_le_rpow hR1 (by norm_num)
    have hd : (d : ℝ) ≤ t := hLow
    have hd1 : (d : ℝ) + 1 ≤ 2 * t := (add_le_add hd ht).trans_eq (two_mul t).symm
    have hFactor : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (2 * t) := by
      rw [← Real.rpow_natCast (2 : ℝ) (d + 1), Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1
    have hSize : 0 ≤ (I.card : ℝ) * J.card := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hCost : 0 ≤ (2 : ℝ) ^ (c * t) := Real.rpow_nonneg (by norm_num) _
    calc
      (m : ℝ) * n ≤ (A.card : ℝ) * B.card * (2 : ℝ) ^ (c * t) := hArea
      _ ≤ ((I.card : ℝ) * J.card * (2 : ℝ) ^ (d + 1)) * (2 : ℝ) ^ (c * t) :=
        mul_le_mul_of_nonneg_right hPattern hCost
      _ ≤ ((I.card : ℝ) * J.card * (2 : ℝ) ^ (2 * t)) * (2 : ℝ) ^ (c * t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor hSize) hCost
      _ = (I.card : ℝ) * J.card * (2 : ℝ) ^ ((c + 2) * t) := by
        have exponent : 2 * t + c * t = (c + 2) * t := by ring
        rw [mul_assoc ((I.card : ℝ) * J.card), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          exponent]
