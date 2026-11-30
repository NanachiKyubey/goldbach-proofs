import Mathlib

-- child 1 zh: 对 (0,1] 上任意复值平方可积函数和任意以偶数 n 起步的步长 2 有限窗口，若 0 < X ≤ n，则按频率归一化的 Fourier 系数平方和至多为全局平方积分除以 X²。
-- child 1 en: For a complex L² function on (0,1] and any finite step-two window starting at an even n ≥ X > 0, bound the frequency-normalized Fourier square sum by the global square integral divided by X².
-- child 2 zh: 在偶数 n 冻结两条 B13 因子带与宽弧，证明次弧上的乘积平方可积，且在 X ≤ n ≤ 3X 时其平方积分一致地为 O(X^(1267/512))。
-- child 2 en: Freeze both B13 bands and the wide arcs at even n. Show that their minor-arc product is in L² and its square integral is uniformly O(X^(1267/512)) for X ≤ n ≤ 3X.

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut7ee0168a54595aa581348f2d
    (h₁ :
      ∀ (F : ℝ → ℂ) (X n H : ℕ), 0 < X → X ≤ n → Even n →
        MeasureTheory.MemLp F 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) →
        (∑ j ∈ Finset.range H,
          let m := n + 2 * j
          (‖∫ t in (0 : ℝ)..1, F t *
              Complex.exp ((↑(2 * Real.pi * (-(m : ℝ) * t)) : ℂ) * Complex.I)‖ /
            (m : ℝ)) ^ 2) ≤ (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) / (X : ℝ) ^ 2)
    (h₂ :
      let P (n : ℕ) (a : ℝ) := ⌊(n : ℝ) ^ a⌋₊
      let U (n : ℕ) := P n (1 / 16)
      let e (t : ℝ) := Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)
      let c (n l u k : ℕ) :=
        ∑ d ∈ k.divisors with l < d ∧ d ≤ u ∧ U n < k / d,
          (∑ r ∈ d.divisors with U n < r,
            (↑((ArithmeticFunction.moebius : ℕ → ℤ) r) : ℝ)) *
          (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (k / d)
      let S (n l u : ℕ) (t : ℝ) :=
        ∑ k ∈ Finset.range (n + 1), (c n l u k : ℂ) * e ((k : ℝ) * t)
      let A (n : ℕ) := {t : ℝ | ∃ q a : ℕ,
        1 ≤ q ∧ q ≤ P n (1 / 3) ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤
          (↑((256 : ℕ) * P n (1 / 3) * Nat.log 2 (n + 2) ^ (2 : ℕ)) : ℝ) /
            ((q : ℝ) * (n : ℝ))}
      let F (n : ℕ) := (A n)ᶜ.indicator fun t =>
        S n (U n) (P n (1 / 4)) t * S n (P n (1 / 3)) (P n (2 / 3)) t
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X n : ℕ, T ≤ X → X ≤ n → n ≤ 3 * X → Even n →
        MeasureTheory.MemLp (F n) 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
        (∫ t in (0 : ℝ)..1, ‖F n t‖ ^ 2) ≤
          C * (X : ℝ) ^ (-(13 / 512 : ℝ)) * (↑(X.sqrt + 1) : ℝ) * (X : ℝ) ^ 2) : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℕ → ℂ := fun (x7 x8 : ℕ) => ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x10 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x10 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x10 * x3 (-(↑x8 : ℝ) * x10)) x9; ∃ (x8 : ℝ),   (0 : ℝ) < x8 ∧     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 →           x10 ≤ x11 →             x11 ≤ (3 : ℕ) * x10 →               Even x11 →                 (∑ x16 ∈ Finset.range (x10.sqrt + (1 : ℕ)),                     have x17 : ℕ := x11 + (2 : ℕ) * x16;                     (‖x7 x11 x17‖ / (↑x17 : ℝ)) ^ (2 : ℕ)) ≤                   x8 * (↑x10 : ℝ) ^ (-(13 / 512 : ℝ)) * (↑(x10.sqrt + (1 : ℕ)) : ℝ)) := by
  obtain ⟨C, hC, T, hT⟩ := h₂
  refine ⟨C, hC, max T 1, ?_⟩
  intro X n hTX hXn hn hnEven
  have hX : 0 < X := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right T 1).trans hTX)
  have hXreal : 0 < (X : ℝ) := by exact_mod_cast hX
  obtain ⟨hF, hEnergy⟩ := hT X n ((le_max_left T 1).trans hTX) hXn hn hnEven
  have hBessel := h₁ _ X n (X.sqrt + 1) hX hXn hnEven hF
  refine le_trans ?_ ((div_le_iff₀ (pow_pos hXreal 2)).2 hEnergy)
  simpa only [Set.indicator_mul_left] using hBessel
