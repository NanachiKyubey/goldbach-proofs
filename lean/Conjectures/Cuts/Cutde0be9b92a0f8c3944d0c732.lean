import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank

-- child 1 zh: 对每个布尔矩阵和固定颜色，按行集或按列计同一批关联对；各个 k 元行集的共同色列数之和等于各列颜色度数的二项式和。
-- child 1 en: Count the same pairs of a k-row set and a common color column by row sets and by columns, giving the exact sum of binomial coefficients of the color degrees.
-- child 2 zh: 在原秩、维数和全阵稀疏条件下，某个颜色及正行数的列度二项式和达到指定下界，不预设一个矩形。
-- child 2 en: Under the original rank, dimension and global density conditions, one color and a positive row count satisfy the stated degree moment bound.

theorem Conjectures.Cuts.Cutde0be9b92a0f8c3944d0c732
    (incidence : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (∀ i j, M i j = 0 ∨ M i j = 1) → ∀ (b : ℝ), (b = 0 ∨ b = 1) → ∀ k : ℕ,
      let J (I : Finset (Fin m)) : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => ∀ i ∈ I, M i j = b)
      let rowsOf (j : Fin n) : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => M i j = b)
      (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (J I).card) = ∑ j : Fin n, (rowsOf j).card.choose k)
    (moment : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < m → 1000 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) → 999 ≤ M.rank →
      (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * n / 2 →
      let rowsOf (b : ℝ) (j : Fin n) : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => M i j = b)
      ∃ (b : ℝ) (k : ℕ), (b = 0 ∨ b = 1) ∧ 1 ≤ k ∧ k ≤ m ∧
        (m : ℝ) * n * (m.choose k : ℝ) ≤
          (k : ℝ) * ((∑ j : Fin n, (rowsOf b j).card.choose k : ℕ) : ℝ) * (2 : ℝ) ^ (C * (M.rank : ℝ) ^ (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (999 : ℕ) ≤ x4.rank → ∑ x10 : Fin x2, ∑ x11 : Fin x3, x4 x10 x11 ≤ (↑x2 : ℝ) * (↑x3 : ℝ) / (2 : ℝ) → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  classical
  obtain ⟨C, hC, lower⟩ := moment
  refine ⟨C, hC, ?_⟩
  intro m n M hm hmLarge hn hBool hRank hSparse
  obtain ⟨b, k, hb, hk, hkm, hMoment⟩ := lower m n M hm hmLarge hn hBool hRank hSparse
  let F : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard k
  let J (I : Finset (Fin m)) : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => ∀ i ∈ I, M i j = b)
  let degree (j : Fin n) : ℕ := ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => M i j = b)).card
  let count : ℕ := ∑ j : Fin n, (degree j).choose k
  let loss : ℝ := (2 : ℝ) ^ (C * (M.rank : ℝ) ^ (49999 / 100000 : ℝ))
  have hF : F.Nonempty := by
    simpa only [F, Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin] using hkm
  have hCard : F.card = m.choose k := by
    simp only [F, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  obtain ⟨A, hA, maximal⟩ := F.exists_max_image (fun I => (J I).card) hF
  have hAk : A.card = k := (Finset.mem_powersetCard.mp hA).2
  have bound : count ≤ m.choose k * (J A).card := by
    calc
      count = ∑ I ∈ F, (J I).card := (incidence m n M hBool b hb k).symm
      _ ≤ F.card • (J A).card := Finset.sum_le_card_nsmul F (fun I => (J I).card) (J A).card maximal
      _ = _ := by simp [hCard]
  have realBound : (count : ℝ) ≤ (m.choose k : ℝ) * ((J A).card : ℝ) := by exact_mod_cast bound
  have hChoose : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hLoss : 0 ≤ loss := Real.rpow_nonneg zero_le_two _
  have area : (m : ℝ) * n ≤ (A.card : ℝ) * (J A).card * loss := by
    rw [hAk]
    refine le_of_mul_le_mul_right ?_ hChoose
    calc
      (m : ℝ) * n * (m.choose k : ℝ) ≤ (k : ℝ) * (count : ℝ) * loss := hMoment
      _ ≤ (k : ℝ) * ((m.choose k : ℝ) * ((J A).card : ℝ)) * loss :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left realBound (Nat.cast_nonneg k)) hLoss
      _ = _ := by ac_rfl
  have common : ∀ i ∈ A, ∀ j ∈ J A, M i j = b := fun i hi j hj => (Finset.mem_filter.mp hj).2 i hi
  have hRowPos : 0 < A.card := hAk.symm ▸ hk
  have hColPos : 0 < (J A).card := by
    by_contra h
    have hz : (J A).card = 0 := Nat.eq_zero_of_not_pos h
    have impossible : (m : ℝ) * n ≤ 0 := by simpa only [hz, Nat.cast_zero, mul_zero, zero_mul] using area
    exact (not_le_of_gt (mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn))) impossible
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hRowPos
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hColPos
  exact ⟨A, J A, M i₀ j₀, fun i hi j hj => (common i hi j hj).trans (common i₀ hi₀ j₀ hj₀).symm, area⟩
