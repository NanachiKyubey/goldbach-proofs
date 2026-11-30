import Mathlib

-- child 1 zh: 在目标指数面积尺度上找一个近单色矩形，其中每个保留行的误差列数都不超过列数除以 2(R+2)。
-- child 1 en: Find a rectangle at the target exponent scale in which each retained row has at most a 1/(2(R+2)) fraction of errors.
-- child 2 zh: 对这种逐行低误差的低秩矩形，只删去至多一半的列，就能保留全部行并得到纯单色矩形。
-- child 2 en: In a low-rank rectangle with this rowwise error bound, keep all rows and at least half of the columns to obtain a monochromatic rectangle.
theorem Conjectures.Cuts.Cutddfe2aede55a351c677d4535
    (hRows : ∃ C : ℝ, 0 < C ∧ ∀ R m n : ℕ,
      1000 ≤ R → 0 < m → 0 < n → m ≤ 2 ^ R → n ≤ 2 ^ R →
      ∀ M : Matrix (Fin m) (Fin n) ℝ,
      (∀ i j, M i j = 0 ∨ M i j = 1) → M.rank ≤ R + 1 →
      (2 : ℝ) * (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * (n : ℝ) →
      ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (v : ℝ),
        (v = 0 ∨ v = 1) ∧
        (∀ i ∈ I, 2 * (R + 2) * (J.filter (fun j => M i j ≠ v)).card ≤ J.card) ∧
        (m : ℝ) * (n : ℝ) ≤ (I.card : ℝ) * (J.card : ℝ) *
          Real.rpow 2 (C * (R : ℝ).rpow (49999 / 100000 : ℝ)))
    (hColumns : ∀ (R m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
      (I : Finset (Fin m)) (J : Finset (Fin n)) (v : ℝ),
      (∀ i j, M i j = 0 ∨ M i j = 1) → M.rank ≤ R + 1 → (v = 0 ∨ v = 1) →
      (∀ i ∈ I, 2 * (R + 2) * (J.filter (fun j => M i j ≠ v)).card ≤ J.card) →
      ∃ J' : Finset (Fin n), J' ⊆ J ∧ J.card ≤ 2 * J'.card ∧
        ∀ i ∈ I, ∀ j ∈ J', M i j = v) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 + (1 : ℕ) → (2 : ℝ) * ∑ x13 : Fin x3, ∑ x14 : Fin x4, x10 x13 x14 ≤ (↑x3 : ℝ) * (↑x4 : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨C, hC, hfind⟩ := hRows
  refine ⟨C + 1, by linarith, ?_⟩
  intro R m n hR hm hn hmDim hnDim M hBool hRank hSparse
  obtain ⟨I, J, v, hv, hLight, hArea⟩ := hfind R m n hR hm hn hmDim hnDim M hBool hRank hSparse
  obtain ⟨J', _, hHalf, hMono⟩ := hColumns R m n M I J v hBool hRank hv hLight
  refine ⟨I, J', v, hMono, ?_⟩
  let t : ℝ := (R : ℝ).rpow (49999 / 100000 : ℝ)
  have hRpositive : (1 : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (show 1 ≤ R by omega)
  have ht : 1 ≤ t := Real.one_le_rpow hRpositive (by norm_num)
  have hAbsorb : (2 : ℝ) * (2 : ℝ) ^ (C * t) ≤ (2 : ℝ) ^ ((C + 1) * t) := by
    calc
      (2 : ℝ) * (2 : ℝ) ^ (C * t) = (2 : ℝ) ^ ((1 : ℝ) + C * t) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      _ ≤ (2 : ℝ) ^ ((C + 1) * t) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hHalfR : (J.card : ℝ) ≤ 2 * (J'.card : ℝ) := by exact_mod_cast hHalf
  change (m : ℝ) * (n : ℝ) ≤ (I.card : ℝ) * (J'.card : ℝ) * (2 : ℝ) ^ ((C + 1) * t)
  calc
    _ ≤ (I.card : ℝ) * (J.card : ℝ) * (2 : ℝ) ^ (C * t) := hArea
    _ ≤ (I.card : ℝ) * (2 * (J'.card : ℝ)) * (2 : ℝ) ^ (C * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHalfR (by positivity)) (by positivity)
    _ = ((I.card : ℝ) * (J'.card : ℝ)) * (2 * (2 : ℝ) ^ (C * t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hAbsorb (by positivity)
