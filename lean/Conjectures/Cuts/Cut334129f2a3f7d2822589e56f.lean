import Mathlib

-- Circle-method and von Mangoldt decomposition for L-goldbach-cut-e22c4f20618cd15feed93ada
-- (route parent: L-goldbach-linnik-five-unconditional; see Discussion 5705).
-- Splits the ordered five-power Linnik target into:
-- (1) the core circle-method analytic lower bound,
-- (2) the exact Fourier orthogonality identity equating the integral to the von Mangoldt count,
-- (3) the elementary prime-power error bound removing non-prime pairs.
-- child 1 zh: 圆法解析核心下界：对充分大的偶数 N，令 L = ⌊log₂ N⌋，冯·曼戈尔特指数和平方与五个二幂指数和乘积的圆法积分实部至少为 c·N·L⁵。
-- child 1 en: Circle-method analytic lower bound: for all sufficiently large even N with L = Nat.log 2 N, the real part of the circle-method integral of S_N(t)^2 * D_L(t)^5 * e(-N t) is at least c * N * L^5.
-- child 2 zh: 圆法正交恒等式：对任意自然数 N，上述圆法积分的实部精确等于二幂指数在 [0, L)⁵ 且总和不超过 N 时的冯·曼戈尔特双权重五幂表示和。
-- child 2 en: Circle-method orthogonality identity: for every natural number N, the real part of the circle-method integral equals the discrete von Mangoldt weighted five-power Goldbach representation sum over exponents in [0, L)^5.
-- child 3 zh: 素数幂误差估计：对任意 ε > 0，当 N 充分大时，上述五幂表示和中至少一端非素数的项总贡献不超过 ε·N·L⁵。
-- child 3 en: Prime-power error bound: for every ε > 0 and all sufficiently large N, the contribution of non-prime pairs to the von Mangoldt weighted five-power sum is at most ε * N * L^5.

theorem Conjectures.Cuts.Cut334129f2a3f7d2822589e56f
    (hCircleAnalytic :
      ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N →
        let L := Nat.log 2 N
        let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
        let S := fun t : ℝ =>
          ∑ m ∈ Finset.range (N + 1),
            (ArithmeticFunction.vonMangoldt m : ℂ) * E ((m : ℝ) * t)
        let D := fun t : ℝ =>
          ∑ k ∈ Finset.range L, E (((2 ^ (k + 1) : ℕ) : ℝ) * t)
        c * (N : ℝ) * (L : ℝ) ^ 5 ≤
          (intervalIntegral
            (fun t => S t ^ 2 * D t ^ 5 * E (-(N : ℝ) * t))
            (0 : ℝ) 1 MeasureTheory.volume).re)
    (hOrthogonality :
      ∀ N : ℕ,
        let L := Nat.log 2 N
        let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
        let S := fun t : ℝ =>
          ∑ m ∈ Finset.range (N + 1),
            (ArithmeticFunction.vonMangoldt m : ℂ) * E ((m : ℝ) * t)
        let D := fun t : ℝ =>
          ∑ k ∈ Finset.range L, E (((2 ^ (k + 1) : ℕ) : ℝ) * t)
        (intervalIntegral
          (fun t => S t ^ 2 * D t ^ 5 * E (-(N : ℝ) * t))
          (0 : ℝ) 1 MeasureTheory.volume).re =
          ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range L),
            if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
              ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
                ArithmeticFunction.vonMangoldt m *
                  ArithmeticFunction.vonMangoldt
                    (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
            else 0)
    (hPrimePower :
      ∀ ε : ℝ, 0 < ε → ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
        let L := Nat.log 2 N
        (∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range L),
          if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
            ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
              if Nat.Prime m ∧
                  Nat.Prime (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m) then 0
              else
                ArithmeticFunction.vonMangoldt m *
                  ArithmeticFunction.vonMangoldt
                    (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
          else 0) ≤ ε * (N : ℝ) * (L : ℝ) ^ 5) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x5 ≤ x6) := by
  rcases hCircleAnalytic with ⟨c, hc, N₁, h₁⟩
  rcases hPrimePower (c / 2) (by linarith) with ⟨N₂, h₂⟩
  refine ⟨max (max N₁ N₂) 4, ?_⟩
  intro N hN hEven
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 4)) hN
  have hN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 4)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ 4) hN
  have hLpos : 0 < Nat.log 2 N := by
    have h2 : 2 ^ 1 ≤ N := by omega
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2
    omega
  have hMainInt := h₁ N hN₁ hEven
  have hOrtho := hOrthogonality N
  dsimp only at hMainInt hOrtho
  have hMain :
      c * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 5 ≤
        ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (Nat.log 2 N)),
          if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
            ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
              ArithmeticFunction.vonMangoldt m *
                ArithmeticFunction.vonMangoldt
                  (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
          else 0 := by
    rw [← hOrtho]
    exact hMainInt
  have hErr := h₂ N hN₂
  dsimp only at hErr
  have hSplit :
      (∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (Nat.log 2 N)),
        if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
          ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
            ArithmeticFunction.vonMangoldt m *
              ArithmeticFunction.vonMangoldt
                (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
        else 0) =
      (∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (Nat.log 2 N)),
        if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
          ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
            if Nat.Prime m ∧
                Nat.Prime (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m) then
              ArithmeticFunction.vonMangoldt m *
                ArithmeticFunction.vonMangoldt
                  (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
            else 0
        else 0) +
      (∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (Nat.log 2 N)),
        if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
          ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
            if Nat.Prime m ∧
                Nat.Prime (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m) then 0
            else
              ArithmeticFunction.vonMangoldt m *
                ArithmeticFunction.vonMangoldt
                  (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _
    by_cases hs : ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N
    · simp only [hs, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro m _
      by_cases hp :
          Nat.Prime m ∧ Nat.Prime (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
      · simp [hp]
      · simp [hp]
    · simp [hs]
  have hScalePos : 0 < (c / 2) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 5 := by
    have hNr : (0 : ℝ) < (N : ℝ) := by positivity
    have hLr : (0 : ℝ) < (Nat.log 2 N : ℝ) := by exact_mod_cast hLpos
    positivity
  have hPrimeSumPos :
      0 < ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (Nat.log 2 N)),
        if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
          ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
            if Nat.Prime m ∧
                Nat.Prime (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m) then
              ArithmeticFunction.vonMangoldt m *
                ArithmeticFunction.vonMangoldt
                  (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
            else 0
        else 0 := by
    linarith
  have hOuterNe :
      (∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (Nat.log 2 N)),
        if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
          ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
            if Nat.Prime m ∧
                Nat.Prime (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m) then
              ArithmeticFunction.vonMangoldt m *
                ArithmeticFunction.vonMangoldt
                  (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
            else 0
        else 0) ≠ 0 := ne_of_gt hPrimeSumPos
  obtain ⟨a, _, haNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hOuterNe
  have hs : ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N := by
    by_contra hns
    simp [hns] at haNe
  simp only [hs, ↓reduceIte] at haNe
  obtain ⟨m, hmMem, hmNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero haNe
  have hmLe : m ≤ N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) := by
    have hlt := Finset.mem_range.mp hmMem
    omega
  have hp :
      Nat.Prime m ∧ Nat.Prime (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m) := by
    by_contra hnp
    simp [hnp] at hmNe
  rcases hp with ⟨hmPrime, hqPrime⟩
  set q := N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m
  have hEq : N = m + q + ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) := by omega
  by_cases hle : m ≤ q
  · exact ⟨m, q, hmPrime, hqPrime, a, hEq, hle⟩
  · refine ⟨q, m, hqPrime, hmPrime, a, ?_, by omega⟩
    omega
