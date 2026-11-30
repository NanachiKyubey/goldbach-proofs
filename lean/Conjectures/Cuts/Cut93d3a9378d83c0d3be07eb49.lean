import Mathlib

open Finset MeasureTheory
open scoped Topology BigOperators

-- child 1 zh: 保留原长素数频带、高度范围和全部掩膜，限制到混合宽度弧并取得一半预算。弧分母至 n 的 829/2000 次幂，半径的整数分子取 n 的 499/1000 次幂与 n 的 829/1000 次幂除以 q 两者的较小值的下取整。
-- child 1 en: Bound half the budget for the exact masked long-prime band inside the mixed-width arcs up to denominator n to the power 829/2000, with the stated denominator-dependent integer numerator in the radius.
-- child 2 zh: 保留相同的频带、高度范围和原掩膜，限制到混合宽度弧外并取得另一半预算。
-- child 2 en: Bound the other half of the budget for the same masked long-prime band outside those mixed-width arcs.

theorem Conjectures.Cuts.Cut93d3a9378d83c0d3be07eb49
  (inside :
    let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let Q (n : ℕ) := Nat.log 2 (n + 2) ^ 2
    let arcSet (n b : ℕ) (width : ℕ → ℕ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (width q : ℝ) / ((q : ℝ) * n)}
    let C (n b : ℕ) := arcSet n b (fun _ => b)
    let R (n : ℕ) :=
      {t : ℝ | t ∉ C n (Q n) ∧
        (1 / 2 : ℝ) < (∑ r ∈ Finset.range (L n),
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L n : ℝ) ∧
        t ∉ C n (Q n ^ 2)} \ C n ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
    let w (n m : ℕ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)) *
          if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0
    let T (n : ℕ) (t : ℝ) :=
      ∑ k ∈ Finset.range (n + 1), (w n k : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      y * (∫ t in (0 : ℝ)..1,
        (((R n ∩ {s : ℝ | y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y}) \
          C n ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊) ∩
          arcSet n ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            ⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊
          )).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2))
  (outside :
    let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let Q (n : ℕ) := Nat.log 2 (n + 2) ^ 2
    let arcSet (n b : ℕ) (width : ℕ → ℕ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (width q : ℝ) / ((q : ℝ) * n)}
    let C (n b : ℕ) := arcSet n b (fun _ => b)
    let R (n : ℕ) :=
      {t : ℝ | t ∉ C n (Q n) ∧
        (1 / 2 : ℝ) < (∑ r ∈ Finset.range (L n),
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L n : ℝ) ∧
        t ∉ C n (Q n ^ 2)} \ C n ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
    let w (n m : ℕ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)) *
          if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0
    let T (n : ℕ) (t : ℝ) :=
      ∑ k ∈ Finset.range (n + 1), (w n k : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      y * (∫ t in (0 : ℝ)..1,
        (((R n ∩ {s : ℝ | y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y}) \
          C n ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊) \
          arcSet n ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            ⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊
          )).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2)) :
  (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑x4 : ℝ) / ((↑x6 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℝ → Prop := fun (x4 : ℕ) (x5 : ℝ) => (1 / 2 : ℝ) < (∑ x6 ∈ Finset.range (x1 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / (↑(x1 x4) : ℝ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | x7 ∉ x3 x6 (x2 x6) ∧ x4 x6 x7 ∧ x7 ∉ x3 x6 (x2 x6 ^ (2 : ℕ))} \ x3 x6 (x5 x6); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) =>   have x9 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x10 ∈ x8.divisors with x9 < x10 ∧ x9 < x8 / x10, (∑ x11 ∈ x10.divisors with x9 < x11, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℝ)) * if Nat.Prime (x8 / x10) ∧ x7.sqrt < x8 / x10 then Real.log (↑(x8 / x10) : ℝ) else (0 : ℝ); have x8 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℕ → ℝ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x9 x11) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x11 : ℝ) * x10)) : ℂ) * Complex.I); ∃ (x9 : ℕ),   ∀ x10 ≥ x9,     Even x10 →       ∀ (x13 : ℕ),         (2601 : ℕ) * x1 x10 < (10000 : ℕ) * x13 →           have x15 : ℝ := (2 : ℝ) ^ x13 * ((↑x10 : ℝ) * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (4 : ℕ));           x15 < (↑x10 : ℝ) ^ (1601 / 1000 : ℝ) → x15 * ∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), ((x6 x10 ∩ {x18 : ℝ | x15 / (2 : ℝ) < ‖x8 x10 (x7 x10) x18‖ ^ (2 : ℕ) ∧ ‖x8 x10 (x7 x10) x18‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x15}) \ x3 x10 ⌊(↑x10 : ℝ) ^ (2 / 5 : ℝ)⌋₊).indicator (fun (x18 : ℝ) => (1 : ℝ)) x17 ≤ (↑x10 : ℝ) / ((800000 : ℝ) * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (2 : ℕ))) := by
  let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
  let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
  let arcSet (n b : ℕ) (width : ℕ → ℕ) : Set ℝ :=
    {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ (width q : ℝ) / ((q : ℝ) * n)}
  let C (n b : ℕ) := arcSet n b (fun _ => b)
  let c := fun n t => (1 / 2 : ℝ) < (∑ r ∈ Finset.range (L n),
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L n : ℝ)
  let P := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  let R := fun n : ℕ =>
    {t : ℝ | t ∉ C n (Q n) ∧ c n t ∧ t ∉ C n (Q n ^ 2)} \ C n (P n)
  let w := fun n m : ℕ =>
    let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
      (∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)) *
        if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0
  let S := fun (n : ℕ) (b : ℕ → ℝ) (t : ℝ) =>
    ∑ k ∈ Finset.range (n + 1), (b k : ℂ) *
      Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
  have measurable_arcSet (n b : ℕ) (width : ℕ → ℕ) : MeasurableSet (arcSet n b width) := by
    let Index := {i : ℕ × ℕ // 1 ≤ i.1 ∧ i.1 ≤ b ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1}
    have heq : arcSet n b width = ⋃ i : Index,
        {t : ℝ | |t - (i.val.2 : ℝ) / (i.val.1 : ℝ)| ≤ (width i.val.1 : ℝ) / ((i.val.1 : ℝ) * n)} := by
      ext t
      constructor
      · rintro ⟨q, a, hq, hb, ha, hc, ht⟩
        exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hb, ha, hc⟩, ht⟩
      · intro ht
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
        exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1, i.property.2.2.1,
          i.property.2.2.2, hi⟩
    rw [heq]
    exact MeasurableSet.iUnion fun _ =>
      (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  have measurable_C (n b : ℕ) : MeasurableSet (C n b) :=
    measurable_arcSet n b (fun _ => b)
  have measurable_R (n : ℕ) : MeasurableSet (R n) := by
    have hCos : Continuous (fun t : ℝ =>
        (∑ r ∈ Finset.range (L n), Real.cos
          (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L n : ℝ)) := by
      fun_prop
    have hCosRegion : MeasurableSet {t : ℝ | c n t} :=
      (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))) hCos).measurableSet
    exact ((measurable_C n (Q n)).compl.inter
      (hCosRegion.inter (measurable_C n (Q n ^ 2)).compl)).diff (measurable_C n (P n))
  obtain ⟨Ninside, hInside⟩ := inside
  obtain ⟨Noutside, hOutside⟩ := outside
  refine ⟨max Ninside Noutside, ?_⟩
  intro n hn heven j hlow
  dsimp only
  intro hhigh
  let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
  let F := S n (w n)
  let B := R n ∩ {t : ℝ | y / 2 < ‖F t‖ ^ 2 ∧ ‖F t‖ ^ 2 ≤ 4 * y}
  let D := B \ C n ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
  let A := arcSet n ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun q =>
    ⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊
  let measureIndicator := fun E : Set ℝ =>
    ∫ t in (0 : ℝ)..1, E.indicator (fun _ => (1 : ℝ)) t
  have hF : Continuous F := by
    dsimp only [F, S]
    fun_prop
  have hB : MeasurableSet B :=
    (measurable_R n).inter ((isOpen_lt continuous_const (hF.norm.pow 2)).measurableSet.inter
      (isClosed_le (hF.norm.pow 2) continuous_const).measurableSet)
  have hD : MeasurableSet D := hB.diff (measurable_C n _)
  have hA : MeasurableSet A := measurable_arcSet n _ _
  have indicator_integrable (E : Set ℝ) (hE : MeasurableSet E) :
      IntervalIntegrable (E.indicator (fun _ => (1 : ℝ))) volume (0 : ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hE, intervalIntegrable_const.2.indicator hE⟩
  have hsum : D.indicator (fun _ => (1 : ℝ)) =
      fun t => (D ∩ A).indicator (fun _ => (1 : ℝ)) t +
        (D \ A).indicator (fun _ => (1 : ℝ)) t := by
    funext t
    by_cases hd : t ∈ D
    · rw [Set.indicator_of_mem hd]
      by_cases ha : t ∈ A
      · rw [Set.indicator_of_mem (show t ∈ D ∩ A from ⟨hd, ha⟩),
          Set.indicator_of_notMem (fun ht : t ∈ D \ A => ht.2 ha), add_zero]
      · rw [Set.indicator_of_notMem (fun ht : t ∈ D ∩ A => ha ht.2),
          Set.indicator_of_mem (show t ∈ D \ A from ⟨hd, ha⟩), zero_add]
    · rw [Set.indicator_of_notMem hd,
        Set.indicator_of_notMem (fun ht : t ∈ D ∩ A => hd ht.1),
        Set.indicator_of_notMem (fun ht : t ∈ D \ A => hd ht.1), zero_add]
  have hsplit : measureIndicator D = measureIndicator (D ∩ A) + measureIndicator (D \ A) := by
    dsimp only [measureIndicator]
    rw [hsum, intervalIntegral.integral_add (indicator_integrable _ (hD.inter hA))
      (indicator_integrable _ (hD.diff hA))]
  have hin : y * measureIndicator (D ∩ A) ≤ (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2) :=
    hInside n ((le_max_left Ninside Noutside).trans hn) heven j hlow hhigh
  have hout : y * measureIndicator (D \ A) ≤ (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2) :=
    hOutside n ((le_max_right Ninside Noutside).trans hn) heven j hlow hhigh
  change y * measureIndicator D ≤ (n : ℝ) / (800000 * (1 + Real.log (n : ℝ)) ^ 2)
  rw [hsplit, mul_add]
  refine (add_le_add hin hout).trans_eq ?_
  have hscale : (2 : ℝ) * 800000 = 1600000 := by norm_num
  rw [← add_div, ← two_mul, ← hscale, mul_assoc]
  exact mul_div_mul_left _ _ two_ne_zero
