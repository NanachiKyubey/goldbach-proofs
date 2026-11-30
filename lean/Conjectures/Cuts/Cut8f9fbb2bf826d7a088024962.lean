import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- child 1 zh: 若布尔矩阵的全一矩形以总权重至多 T 的非负权重覆盖每个一元素至少一次，则存在相对面积至少 1/(16T²) 的单色矩形，T≥1。
-- child 1 en: A fractional cover of all one entries by all-one rectangles of total weight at most T, with T at least one, yields a monochromatic rectangle of relative area at least 1/(16 T²).
-- child 2 zh: 在原有布尔矩阵的秩、维数及密度条件下，构造只使用全一矩形的分数覆盖，总权重至多 T，满足 T≥1 且 16T²≤2^(C·R^0.49999)。
-- child 2 en: Under the given rank, dimension and density hypotheses, cover the one entries by nonnegative weights on all-one rectangles with total weight at most T, where T≥1 and 16T²≤2^(C·R^0.49999).

theorem Conjectures.Cuts.Cut8f9fbb2bf826d7a088024962
    (hextract : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (∀ i j, M i j = 0 ∨ M i j = 1) → ∀ (T : ℝ), 1 ≤ T →
      ∀ (k : ℕ) (I : Fin k → Finset (Fin m)) (J : Fin k → Finset (Fin n)) (w : Fin k → ℝ), (∀ h, 0 ≤ w h) → (∑ h, w h) ≤ T →
      (∀ h, ∀ i ∈ I h, ∀ j ∈ J h, M i j = 1) → (∀ i j, M i j = 1 → 1 ≤ ∑ h : Fin k, if i ∈ I h ∧ j ∈ J h then w h else 0) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
        (m:ℝ)*n ≤ (A.card:ℝ)*B.card*(16*T^2))
    (hcover : ∃ C : ℝ, 0 < C ∧ ∀ R m n : ℕ, 1000 ≤ R → 0 < m → 0 < n →
      m ≤ 2^R → n ≤ 2^R → ∀ M : Matrix (Fin m) (Fin n) ℝ,
      (∀ i j, M i j = 0 ∨ M i j = 1) → M.rank ≤ R+1 →
      2*(∑ i, ∑ j, M i j) ≤ (m:ℝ)*n →
      ∃ (T : ℝ) (k : ℕ) (I : Fin k → Finset (Fin m)) (J : Fin k → Finset (Fin n)) (w : Fin k → ℝ),
        1 ≤ T ∧ 16*T^2 ≤ Real.rpow 2 (C*Real.rpow (R:ℝ) (49999/100000:ℝ)) ∧
        (∀ h, 0 ≤ w h) ∧ (∑ h, w h) ≤ T ∧
        (∀ h, ∀ i ∈ I h, ∀ j ∈ J h, M i j = 1) ∧ (∀ i j, M i j = 1 → 1 ≤ ∑ h : Fin k, if i ∈ I h ∧ j ∈ J h then w h else 0)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 + (1 : ℕ) → (2 : ℝ) * ∑ x13 : Fin x3, ∑ x14 : Fin x4, x10 x13 x14 ≤ (↑x3 : ℝ) * (↑x4 : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨C,hC,hbasis⟩ := hcover
  refine ⟨C,hC,?_⟩
  intro R m n hR hm hn hmr hnr M hbool hrank hdensity
  obtain ⟨T,k,I,J,w,hT,hscale,hw,hsum,hmono,hload⟩ :=
    hbasis R m n hR hm hn hmr hnr M hbool hrank hdensity
  obtain ⟨A,B,v,hAB,ha⟩ := hextract m n M hbool T hT k I J w hw hsum hmono hload
  exact ⟨A,B,v,hAB,ha.trans (mul_le_mul_of_nonneg_left hscale
    (mul_nonneg (Nat.cast_nonneg A.card) (Nat.cast_nonneg B.card)))⟩
