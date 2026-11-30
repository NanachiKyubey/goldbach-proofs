import Mathlib

-- child 1 zh: 当常数 C ≥ 101 时，任意满足 rank(M) ≤ 100 的实布尔矩阵均可由至多 2^(C*rank(M)^(49999/100000)) 个单色矩形覆盖。
-- child 1 en: For every constant C ≥ 101, every Boolean real matrix with rank(M) ≤ 100 admits a monochromatic cover of size at most 2^(C*rank(M)^(49999/100000)).
-- child 2 zh: 存在统一正常数 C，使每个秩大于 100 的实布尔矩阵可由至多 2^(C*rank(M)^(49999/100000)) 个单色矩形覆盖。
-- child 2 en: There is a uniform C > 0 such that every Boolean real matrix with rank(M) > 100 admits a monochromatic cover of size at most 2^(C*rank(M)^(49999/100000)).

theorem Conjectures.Cuts.Cuta12b2216ab335b449b003492
  (h₁ : ∀ (C : ℝ), (101 : ℝ) ≤ C → ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
    M.rank ≤ (100 : ℕ) →
    ∃ (k : ℕ), (0 : ℕ) < k ∧
      ∃ (A : Fin k → Finset (Fin m)) (B : Fin k → Finset (Fin n)) (v : Fin k → ℝ),
        (∀ (t : Fin k), v t = (0 : ℝ) ∨ v t = (1 : ℝ)) ∧
        (∀ (t : Fin k), ∀ i ∈ A t, ∀ j ∈ B t, M i j = v t) ∧
        (∀ (i : Fin m) (j : Fin n), ∃ (t : Fin k), i ∈ A t ∧ j ∈ B t) ∧
        (k : ℝ) ≤ Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)))
  (h₂ : ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
    (100 : ℕ) < M.rank →
    ∃ (k : ℕ), (0 : ℕ) < k ∧
      ∃ (A : Fin k → Finset (Fin m)) (B : Fin k → Finset (Fin n)) (v : Fin k → ℝ),
        (∀ (t : Fin k), v t = (0 : ℝ) ∨ v t = (1 : ℝ)) ∧
        (∀ (t : Fin k), ∀ i ∈ A t, ∀ j ∈ B t, M i j = v t) ∧
        (∀ (i : Fin m) (j : Fin n), ∃ (t : Fin k), i ∈ A t ∧ j ∈ B t) ∧
        (k : ℝ) ≤ Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (∀ (x5 : Fin x2) (x6 : Fin x3), x4 x5 x6 = (0 : ℝ) ∨ x4 x5 x6 = (1 : ℝ)) → ∃ (x6 : ℕ), (0 : ℕ) < x6 ∧ ∃ (x7 : Fin x6 → Finset (Fin x2)) (x8 : Fin x6 → Finset (Fin x3)) (x9 : Fin x6 → ℝ), (∀ (x10 : Fin x6), x9 x10 = (0 : ℝ) ∨ x9 x10 = (1 : ℝ)) ∧ (∀ (x10 : Fin x6), ∀ x11 ∈ x7 x10, ∀ x13 ∈ x8 x10, x4 x11 x13 = x9 x10) ∧ (∀ (x10 : Fin x2) (x11 : Fin x3), ∃ (x12 : Fin x6), x10 ∈ x7 x12 ∧ x11 ∈ x8 x12) ∧ (↑x6 : ℝ) ≤ Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₂ with ⟨C, hC, hhi⟩
  refine ⟨max C 101, lt_of_lt_of_le hC (le_max_left C 101), ?_⟩
  intro m n M hbool
  by_cases hlow : M.rank ≤ 100
  · exact h₁ (max C 101) (le_max_right C 101) m n M hbool hlow
  · have hgt : 100 < M.rank := Nat.lt_of_not_ge hlow
    obtain ⟨k, hk, A, B, v, hv, hmono, hcov, hbound⟩ := hhi m n M hbool hgt
    refine ⟨k, hk, A, B, v, hv, hmono, hcov, le_trans hbound ?_⟩
    have hexp : C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max C 101 * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 101) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
