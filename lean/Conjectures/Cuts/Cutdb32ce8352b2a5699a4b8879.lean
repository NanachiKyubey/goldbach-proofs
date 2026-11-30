import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Reduce the aspect-normalized unweighted Boolean matrix core
-- (L-log-rank-cut-54b479e95a2de86fb82f8a75) to signed (-1, +1) matrices via
-- the affine transform F = 2 M - J. Passing to signed matrices exposes
-- the constant Frobenius norm squared m n while shifting rank by at most 1.
-- child 1 zh: 仿射符号化变换 F = 2M - J 至多使实矩阵的秩增加一。
-- child 1 en: Passing from a real matrix M to its signed transform 2 M - J increases rank by at most one.
-- child 2 zh: 在维数满足 m ≤ n 且均不超过 2^R、实秩不超过 R + 1 的正负一矩阵核心情形下建立单色矩形下界。
-- child 2 en: Establish the monochromatic rectangle lower bound for signed (-1, +1) matrices of dimensions m ≤ n ≤ 2^R and real rank at most R + 1.

theorem Conjectures.Cuts.Cutdb32ce8352b2a5699a4b8879
    (hSignRank : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (Matrix.of (fun (i : Fin m) (j : Fin n) => (2 : ℝ) * M i j - (1 : ℝ))).rank ≤ M.rank + 1)
    (hSignCore : ∃ (C : ℝ), (0 : ℝ) < C ∧
      ∀ (R m n : ℕ), (1000 : ℕ) ≤ R → (0 : ℕ) < m → (0 : ℕ) < n →
        m ≤ (2 : ℕ) ^ R → n ≤ (2 : ℕ) ^ R → m ≤ n →
        ∀ (F : Matrix (Fin m) (Fin n) ℝ),
          (∀ i j, F i j = -(1 : ℝ) ∨ F i j = (1 : ℝ)) →
          F.rank ≤ R + 1 →
          ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (s : ℝ),
            (∀ i ∈ A, ∀ j ∈ B, F i j = s) ∧
            (m : ℝ) * (n : ℝ) ≤
              (A.card : ℝ) * (B.card : ℝ) *
                Real.rpow (2 : ℝ) (C * (R : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → x3 ≤ x4 → ∀ (x11 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x12 : Fin x3) (x13 : Fin x4), x11 x12 x13 = (0 : ℝ) ∨ x11 x12 x13 = (1 : ℝ)) → x11.rank ≤ x2 → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x11 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases hSignCore with ⟨C, hC, hrect⟩
  refine ⟨C, hC, fun R m n hR hm hn hm2 hn2 hmn M hbool hrank => ?_⟩
  let F : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of (fun (i : Fin m) (j : Fin n) => (2 : ℝ) * M i j - (1 : ℝ))
  have hFsign : ∀ i j, F i j = -(1 : ℝ) ∨ F i j = (1 : ℝ) := by
    intro i j
    rcases hbool i j with h0 | h1
    · left
      simp only [F, Matrix.of_apply, h0]
      norm_num
    · right
      simp only [F, Matrix.of_apply, h1]
      norm_num
  have hFrank : F.rank ≤ R + 1 :=
    (hSignRank m n M).trans (Nat.add_le_add_right hrank 1)
  obtain ⟨A, B, s, hmono, harea⟩ := hrect R m n hR hm hn hm2 hn2 hmn F hFsign hFrank
  refine ⟨A, B, (s + (1 : ℝ)) / (2 : ℝ), ?_, harea⟩
  intro i hi j hj
  have hEq : F i j = s := hmono i hi j hj
  simp only [F, Matrix.of_apply] at hEq
  linarith
