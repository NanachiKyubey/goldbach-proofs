import Mathlib

-- child 1 zh: 对两个连续复函数及一个可测集，证明单位区间上的指示乘积平方可积，且其平方积分以第一因子的点态平方界与第二因子的平方积分界之积为上界。
-- child 1 en: For two continuous complex functions and a measurable set, show that the indicator of their product lies in L² on the unit interval and bound its square integral by the product of the pointwise and integral square bounds.
-- child 2 zh: 对满足 X ≤ n ≤ 3X 的偶数 n，证明短 B13 因子带在冻结次弧上的模平方一致为 O(X^(751/512))。
-- child 2 en: Uniformly for even n with X ≤ n ≤ 3X, bound the squared modulus of the short B13 band on the frozen minor arcs by O(X^(751/512)).
-- child 3 zh: 对满足 X ≤ n ≤ 3X 的偶数 n，证明长 B13 因子带在全单位区间的平方积分一致为 O(X^(260/512) · (√X + 1))。
-- child 3 en: Uniformly for even n with X ≤ n ≤ 3X, bound the full unit-interval square integral of the long B13 band by O(X^(260/512) · (√X + 1)).

theorem Conjectures.Cuts.Cut7311e06dc8503ff8c2eb99b7
    (hTransfer :
      ∀ (E : Set ℝ) (f g : ℝ → ℂ) (B₁ B₂ : ℝ),
        MeasurableSet E → Continuous f → Continuous g → 0 ≤ B₁ → 0 ≤ B₂ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1 ∩ E, ‖f t‖ ^ 2 ≤ B₁) →
        (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) ≤ B₂ →
        let F := E.indicator fun t => f t * g t
        MeasureTheory.MemLp F 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
          (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) ≤ B₁ * B₂)
    (hShort :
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
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X n : ℕ, T ≤ X → X ≤ n → n ≤ 3 * X → Even n →
        ∀ t ∈ Set.Icc (0 : ℝ) 1 ∩ (A n)ᶜ,
          ‖S n (U n) (P n (1 / 4)) t‖ ^ 2 ≤ C * (X : ℝ) ^ (751 / 512 : ℝ))
    (hLong :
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
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X n : ℕ, T ≤ X → X ≤ n → n ≤ 3 * X → Even n →
        (∫ t in (0 : ℝ)..1, ‖S n (P n (1 / 3)) (P n (2 / 3)) t‖ ^ 2) ≤
          C * (X : ℝ) ^ (260 / 512 : ℝ) * (↑(X.sqrt + 1) : ℝ)) : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) => (x6 x7)ᶜ.indicator fun (x8 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x8 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x8; ∃ (x8 : ℝ), (0 : ℝ) < x8 ∧ ∃ (x9 : ℕ), ∀ (x10 x11 : ℕ), x9 ≤ x10 → x10 ≤ x11 → x11 ≤ (3 : ℕ) * x10 → Even x11 → MeasureTheory.MemLp (x7 x11) (2 : ENNReal) (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))) ∧ ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x7 x11 x16‖ ^ (2 : ℕ) ≤ x8 * (↑x10 : ℝ) ^ (-(13 / 512 : ℝ)) * (↑(x10.sqrt + (1 : ℕ)) : ℝ) * (↑x10 : ℝ) ^ (2 : ℕ)) := by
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
  change ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X n : ℕ, T ≤ X → X ≤ n →
    n ≤ 3 * X → Even n →
    MeasureTheory.MemLp (F n) 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      (∫ t in (0 : ℝ)..1, ‖F n t‖ ^ 2) ≤
        C * (X : ℝ) ^ (-(13 / 512 : ℝ)) * (↑(X.sqrt + 1) : ℝ) * (X : ℝ) ^ 2
  obtain ⟨C₁, hC₁, T₁, shortBound⟩ := hShort
  obtain ⟨C₂, hC₂, T₂, longBound⟩ := hLong
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, max 1 (max T₁ T₂), ?_⟩
  intro X n hThreshold hXn hn hEven
  have hX : 0 < (X : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le ((le_max_left 1 (max T₁ T₂)).trans hThreshold))
  have hT : max T₁ T₂ ≤ X := (le_max_right 1 (max T₁ T₂)).trans hThreshold
  have hT₁ : T₁ ≤ X := (le_max_left T₁ T₂).trans hT
  have hT₂ : T₂ ≤ X := (le_max_right T₁ T₂).trans hT
  have hContinuous (l u : ℕ) : Continuous (S n l u) := by
    unfold S
    refine continuous_finsetSum _ fun k _ => ?_
    unfold e
    fun_prop
  have hArcs : MeasurableSet (A n) := by
    let valid (q a : ℕ) := 1 ≤ q ∧ q ≤ P n (1 / 3) ∧ a ≤ q ∧ a.Coprime q
    let interval (q a : ℕ) := {t : ℝ |
      |t - (a : ℝ) / (q : ℝ)| ≤
        (↑((256 : ℕ) * P n (1 / 3) * Nat.log 2 (n + 2) ^ (2 : ℕ)) : ℝ) /
          ((q : ℝ) * (n : ℝ))}
    let arc (q a : ℕ) := {t : ℝ | valid q a ∧ t ∈ interval q a}
    have hUnion : A n = ⋃ q : ℕ, ⋃ a : ℕ, arc q a := by
      ext t
      simp only [A, arc, valid, interval, Set.mem_ofPred_eq, Set.mem_iUnion, and_assoc]
    rw [hUnion]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    by_cases hValid : valid q a
    · have hClosed : IsClosed (interval q a) :=
        isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      simpa only [arc, hValid, true_and, Set.ofPred_mem_eq] using hClosed.measurableSet
    · simp [arc, hValid]
  have hFirst : 0 ≤ C₁ * (X : ℝ) ^ (751 / 512 : ℝ) :=
    mul_nonneg hC₁.le (Real.rpow_nonneg hX.le _)
  have hSecond : 0 ≤ C₂ * (X : ℝ) ^ (260 / 512 : ℝ) * (↑(X.sqrt + 1) : ℝ) :=
    mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg hX.le _)) (Nat.cast_nonneg _)
  obtain ⟨hLp, hBound⟩ := hTransfer (A n)ᶜ _ _ _ _ hArcs.compl
    (hContinuous (U n) (P n (1 / 4))) (hContinuous (P n (1 / 3)) (P n (2 / 3)))
    hFirst hSecond (shortBound X n hT₁ hXn hn hEven) (longBound X n hT₂ hXn hn hEven)
  refine ⟨hLp, hBound.trans ?_⟩
  have hPowers :
      (X : ℝ) ^ (751 / 512 : ℝ) * (X : ℝ) ^ (260 / 512 : ℝ) =
        (X : ℝ) ^ (-(13 / 512 : ℝ)) * (X : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_add hX, ← Real.rpow_natCast, ← Real.rpow_add hX]
    norm_num
  apply le_of_eq
  calc
    _ = C₁ * C₂ * ((X : ℝ) ^ (751 / 512 : ℝ) * (X : ℝ) ^ (260 / 512 : ℝ)) *
        (↑(X.sqrt + 1) : ℝ) := by ring
    _ = C₁ * C₂ * (X : ℝ) ^ (-(13 / 512 : ℝ)) * (↑(X.sqrt + 1) : ℝ) * (X : ℝ) ^ 2 := by
      rw [hPowers]
      ring
