import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- child 1 zh: 对 1 密度不超过 1/2、维数不超过 2 的 R 次方且秩不超过 R + 1 的布尔矩阵，存在目标指数尺度的近单色矩形，误差比例至多为 1/(4(R+3))。
-- child 1 en: Every Boolean matrix of dimensions at most 2^R, rank at most R + 1, and 1-density at most 1/2 admits a rectangle at the target exponent scale with error fraction at most 1/(4(R+3)).
-- child 2 zh: 在秩不超过 R + 1 的布尔矩阵中，误差比例至多为 1/(4(R+3)) 的近单色矩形总包含面积至少为其四分之一的纯单色子矩形。
-- child 2 en: Inside a Boolean matrix of rank at most R + 1, any near-monochromatic rectangle with error fraction at most 1/(4(R+3)) contains a monochromatic subrectangle of at least one quarter of its area.

theorem Conjectures.Cuts.Cut40e19a95a15d2310db817b49
    (hApprox : ∃ (C : ℝ), (0 : ℝ) < C ∧
      ∀ (R m n : ℕ), 1000 ≤ R → 0 < m → 0 < n → m ≤ 2 ^ R → n ≤ 2 ^ R →
        ∀ (M : Matrix (Fin m) (Fin n) ℝ),
          (∀ (i : Fin m) (j : Fin n), M i j = 0 ∨ M i j = 1) →
          M.rank ≤ R + 1 →
          2 * (Nat.card {ij : Fin m × Fin n // M ij.1 ij.2 = 1}) ≤ m * n →
          ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
            (v = 0 ∨ v = 1) ∧
            4 * (R + 3) * (Nat.card {ij : Fin m × Fin n // ij ∈ A.product B ∧ M ij.1 ij.2 ≠ v}) ≤ A.card * B.card ∧
            (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) *
              Real.rpow (2 : ℝ) (C * (R : ℝ).rpow (49999 / 100000 : ℝ)))
    (hExtract : ∀ (R m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
      (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
      (∀ (i : Fin m) (j : Fin n), M i j = 0 ∨ M i j = 1) →
      (v = 0 ∨ v = 1) →
      M.rank ≤ R + 1 →
      4 * (R + 3) * (Nat.card {ij : Fin m × Fin n // ij ∈ A.product B ∧ M ij.1 ij.2 ≠ v}) ≤ A.card * B.card →
      ∃ (A' : Finset (Fin m)) (B' : Finset (Fin n)),
        A' ⊆ A ∧ B' ⊆ B ∧
        (∀ i ∈ A', ∀ j ∈ B', M i j = v) ∧
        A.card * B.card ≤ 4 * (A'.card * B'.card)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 → ∃ (x13 : Finset (Fin x3)) (x14 : Finset (Fin x4)) (x15 : ℝ), (∀ x16 ∈ x13, ∀ x18 ∈ x14, x10 x16 x18 = x15) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x13.card : ℝ) * (↑x14.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  classical
  have hComplement : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (Matrix.of (fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) - M).rank ≤ M.rank + 1 := by
    intro m n M
    let J : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun _ _ => 1)
    have hJ : J.rank ≤ 1 := by
      simpa [J, Matrix.vecMulVec] using
        Matrix.rank_vecMulVec_le (fun (_ : Fin m) => (1 : ℝ)) (fun (_ : Fin n) => (1 : ℝ))
    have hr : LinearMap.range (J - M).mulVecLin ≤
        LinearMap.range J.mulVecLin ⊔ LinearMap.range M.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      change (J - M).mulVec x ∈ _
      rw [Matrix.sub_mulVec]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_left ⟨x, rfl⟩)
        (Submodule.mem_sup_right ⟨x, rfl⟩)
    have hb := (Submodule.finrank_mono hr).trans
      (Submodule.finrank_add_le_finrank_add_finrank
        (LinearMap.range J.mulVecLin) (LinearMap.range M.mulVecLin))
    change (J - M).rank ≤ M.rank + 1
    change (J - M).rank ≤ J.rank + M.rank at hb
    omega
  obtain ⟨C, hC, hCore⟩ := hApprox
  refine ⟨C + 2, by linarith, ?_⟩
  intro R m n hR hm hn hm2 hn2 M hBool hRank
  let t : ℝ := (R : ℝ).rpow (49999 / 100000 : ℝ)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (show 1 ≤ R by omega)
  have ht : (1 : ℝ) ≤ t := Real.one_le_rpow hR1 (by norm_num)
  have hGrow : (4 : ℝ) * Real.rpow (2 : ℝ) (C * t) ≤ Real.rpow (2 : ℝ) ((C + 2) * t) := by
    calc
      (4 : ℝ) * Real.rpow (2 : ℝ) (C * t) = Real.rpow (2 : ℝ) (2 + C * t) := by
        change (4 : ℝ) * (2 : ℝ) ^ (C * t) = (2 : ℝ) ^ ((2 : ℝ) + C * t)
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      _ ≤ Real.rpow (2 : ℝ) ((C + 2) * t) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hFinish : ∀ (A A' : Finset (Fin m)) (B B' : Finset (Fin n)),
      (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) * Real.rpow (2 : ℝ) (C * t) →
      A.card * B.card ≤ 4 * (A'.card * B'.card) →
      (m : ℝ) * (n : ℝ) ≤ (A'.card : ℝ) * (B'.card : ℝ) * Real.rpow (2 : ℝ) ((C + 2) * t) := by
    intro A A' B B' hArea hKeep
    have hKeepR : (A.card : ℝ) * (B.card : ℝ) ≤ 4 * ((A'.card : ℝ) * (B'.card : ℝ)) := by
      exact_mod_cast hKeep
    calc
      (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) * Real.rpow (2 : ℝ) (C * t) := hArea
      _ ≤ (4 * ((A'.card : ℝ) * (B'.card : ℝ))) * Real.rpow (2 : ℝ) (C * t) :=
        mul_le_mul_of_nonneg_right hKeepR (Real.rpow_nonneg (by norm_num) _)
      _ = ((A'.card : ℝ) * (B'.card : ℝ)) * (4 * Real.rpow (2 : ℝ) (C * t)) := by ring
      _ ≤ ((A'.card : ℝ) * (B'.card : ℝ)) * Real.rpow (2 : ℝ) ((C + 2) * t) :=
        mul_le_mul_of_nonneg_left hGrow (by positivity)
  by_cases hSparse : 2 * (Nat.card {ij : Fin m × Fin n // M ij.1 ij.2 = 1}) ≤ m * n
  · have hRank1 : M.rank ≤ R + 1 := Nat.le_succ_of_le hRank
    obtain ⟨A, B, v, hv, hErr, hArea⟩ := hCore R m n hR hm hn hm2 hn2 M hBool hRank1 hSparse
    obtain ⟨A', B', _, _, hMono, hKeep⟩ := hExtract R m n M A B v hBool hv hRank1 hErr
    exact ⟨A', B', v, hMono, hFinish A A' B B' hArea hKeep⟩
  · let M' : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of (fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) - M
    have hBool' : ∀ (i : Fin m) (j : Fin n), M' i j = 0 ∨ M' i j = 1 := by
      intro i j
      rcases hBool i j with h0 | h1
      · right; simp [M', h0]
      · left; simp [M', h1]
    have hRank' : M'.rank ≤ R + 1 :=
      (hComplement m n M).trans (Nat.add_le_add_right hRank 1)
    have hCompCard :
        (Nat.card {ij : Fin m × Fin n // M' ij.1 ij.2 = 1}) +
        (Nat.card {ij : Fin m × Fin n // M ij.1 ij.2 = 1}) = m * n := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hFilterEq :
          (Finset.univ : Finset (Fin m × Fin n)).filter (fun ij => M' ij.1 ij.2 = 1) =
          (Finset.univ : Finset (Fin m × Fin n)).filter (fun ij => ¬ (M ij.1 ij.2 = 1)) := by
        ext ij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, M', Matrix.sub_apply, Matrix.of_apply]
        rcases hBool ij.1 ij.2 with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hFilterEq, add_comm]
      have hSum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m × Fin n))) (p := fun ij => M ij.1 ij.2 = 1)
      simpa [Fintype.card_prod, Fintype.card_fin] using hSum
    have hSparse' :
        2 * (Nat.card {ij : Fin m × Fin n // M' ij.1 ij.2 = 1}) ≤ m * n := by
      omega
    obtain ⟨A, B, v, hv, hErr, hArea⟩ := hCore R m n hR hm hn hm2 hn2 M' hBool' hRank' hSparse'
    obtain ⟨A', B', _, _, hMono', hKeep⟩ := hExtract R m n M' A B v hBool' hv hRank' hErr
    refine ⟨A', B', 1 - v, ?_, hFinish A A' B B' hArea hKeep⟩
    intro i hi j hj
    have hEq := hMono' i hi j hj
    simp only [M', Matrix.sub_apply, Matrix.of_apply] at hEq
    linarith
