import Mathlib

open Finset MeasureTheory
open scoped Topology BigOperators

-- child 1 zh: 混合宽度弧内的已验证长素数频带估计。
-- child 1 en: Use the accepted long-prime band bound inside the mixed-width arcs.
-- child 2 zh: 对混合弧外的原长素数频带，限制到分母不超过 n 的 3/10 次幂的短窗口弧，证明其高度加权测度界。
-- child 2 en: Bound the height-weighted measure of the frozen long-prime band outside the mixed arcs on the short-window arcs of denominator at most n to the power 3/10.
-- child 3 zh: 对宽窗外且高度低于 n 的 3201/2000 次幂的部分，证明原余项预算。
-- child 3 en: Prove the same residual budget below height n to the power 3201/2000.
-- child 4 zh: 对宽窗外且高度达到 n 的 3201/2000 次幂的部分，证明原余项预算。
-- child 4 en: Prove the same residual budget at and above height n to the power 3201/2000.

set_option maxHeartbeats 1500000 in
theorem Conjectures.Cuts.Cutfaf74397742ae50275d2731c
  (insideAccepted : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → (ℕ → ℕ) → Set ℝ := fun (x3 x4 : ℕ) (x5 : ℕ → ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x5 x7) : ℝ) / ((↑x7 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => x3 x4 x5 fun (x6 : ℕ) => x5; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x4 x5 (x2 x5) ∧ (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑(x1 x5) : ℝ) ∧ x6 ∉ x4 x5 (x2 x5 ^ (2 : ℕ))} \ x4 x5 ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>   have x8 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x9 ∈ x7.divisors with x8 < x9 ∧ x8 < x7 / x9, (∑ x10 ∈ x9.divisors with x8 < x10, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℝ)) * if Nat.Prime (x7 / x9) ∧ x6.sqrt < x7 / x9 then Real.log (↑(x7 / x9) : ℝ) else (0 : ℝ); have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x7 + (1 : ℕ)), (↑(x6 x7 x9) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * x8)) : ℂ) * Complex.I); ∃ (x8 : ℕ),   ∀ x9 ≥ x8,     Even x9 →       ∀ (x12 : ℕ),         (2601 : ℕ) * x1 x9 < (10000 : ℕ) * x12 →           have x14 : ℝ := (2 : ℝ) ^ x12 * ((↑x9 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (4 : ℕ));           x14 < (↑x9 : ℝ) ^ (1601 / 1000 : ℝ) → x14 * ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), ((x5 x9 ∩ {x17 : ℝ | x14 / (2 : ℝ) < ‖x7 x9 x17‖ ^ (2 : ℕ) ∧ ‖x7 x9 x17‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x14}) \ x4 x9 ⌊(↑x9 : ℝ) ^ (2 / 5 : ℝ)⌋₊ ∩ x3 x9 ⌊(↑x9 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x17 : ℕ) => ⌊Min.min ((↑x9 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x9 : ℝ) ^ (829 / 1000 : ℝ) / (↑x17 : ℝ))⌋₊).indicator (fun (x17 : ℝ) => (1 : ℝ)) x16 ≤ (↑x9 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (2 : ℕ))))
  (shortPart :
    let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let A (b : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ radius q}
    let T (n : ℕ) (t : ℝ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ m ∈ Finset.range (n + 1),
        ((∑ a ∈ m.divisors with U < a ∧ U < m / a,
          (∑ d ∈ a.divisors with U < d, (ArithmeticFunction.moebius d : ℝ)) *
            if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      let b := max ((Nat.log 2 (n + 2)) ^ 4) ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      y * (∫ t in (0 : ℝ)..1,
        ((({s : ℝ | (1 / 2 : ℝ) <
            (∑ r ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * s)) / (L n : ℝ) ∧
            y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y} \
          A b (fun q => (b : ℝ) / ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊ : ℝ) /
              ((q : ℝ) * n))) ∩
          A ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊ (fun q =>
            1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ))
              ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ) ^ 2)))).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2))
  (remainderLow :
    let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let A (b : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ radius q}
    let T (n : ℕ) (t : ℝ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ m ∈ Finset.range (n + 1),
        ((∑ a ∈ m.divisors with U < a ∧ U < m / a,
          (∑ d ∈ a.divisors with U < d, (ArithmeticFunction.moebius d : ℝ)) *
            if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      y < (n : ℝ) ^ (3201 / 2000 : ℝ) →
      let b := max ((Nat.log 2 (n + 2)) ^ 4) ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      y * (∫ t in (0 : ℝ)..1,
        ((({s : ℝ | (1 / 2 : ℝ) <
            (∑ r ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * s)) / (L n : ℝ) ∧
            y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y} \
          A b (fun q => (b : ℝ) / ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊ : ℝ) /
              ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊ (fun q =>
            1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ))
              ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ) ^ 2)))).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2))
  (remainderHigh :
    let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let A (b : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ radius q}
    let T (n : ℕ) (t : ℝ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ m ∈ Finset.range (n + 1),
        ((∑ a ∈ m.divisors with U < a ∧ U < m / a,
          (∑ d ∈ a.divisors with U < d, (ArithmeticFunction.moebius d : ℝ)) *
            if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      (n : ℝ) ^ (3201 / 2000 : ℝ) ≤ y →
      let b := max ((Nat.log 2 (n + 2)) ^ 4) ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      y * (∫ t in (0 : ℝ)..1,
        ((({s : ℝ | (1 / 2 : ℝ) <
            (∑ r ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * s)) / (L n : ℝ) ∧
            y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y} \
          A b (fun q => (b : ℝ) / ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊ : ℝ) /
              ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊ (fun q =>
            1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ))
              ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ) ^ 2)))).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2)) :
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
  obtain ⟨Ninside, hInside⟩ := insideAccepted
  obtain ⟨Nshort, hShort⟩ := shortPart
  obtain ⟨NotherLow, hOtherLow⟩ := remainderLow
  obtain ⟨NotherHigh, hOtherHigh⟩ := remainderHigh
  refine ⟨max Ninside (max Nshort (max NotherLow (max NotherHigh 1))), ?_⟩
  intro n hn heven j hlow
  dsimp only
  intro hhigh
  have hn₁ : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
  let F := S n (w n)
  let B := R n ∩ {t : ℝ | y / 2 < ‖F t‖ ^ 2 ∧ ‖F t‖ ^ 2 ≤ 4 * y}
  let oldCap := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
  let D := B \ C n oldCap
  let A := arcSet n ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun q =>
    ⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊
  let cap := max ((Nat.log 2 (n + 2)) ^ 4) oldCap
  let J := ({t : ℝ | c n t ∧ y / 2 < ‖F t‖ ^ 2 ∧ ‖F t‖ ^ 2 ≤ 4 * y} \ C n cap) \ A
  let width (q : ℕ) : ℝ :=
    1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ)) ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ) ^ 2))
  let W := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊ ∧
    a ≤ q ∧ a.Coprime q ∧ |t - (a : ℝ) / q| ≤ width q}
  let I (E : Set ℝ) := ∫ t in (0 : ℝ)..1, E.indicator (fun _ => (1 : ℝ)) t
  have hF : Continuous F := by
    dsimp only [F, S]
    fun_prop
  have hB : MeasurableSet B :=
    (measurable_R n).inter ((isOpen_lt continuous_const (hF.norm.pow 2)).measurableSet.inter
      (isClosed_le (hF.norm.pow 2) continuous_const).measurableSet)
  have hD : MeasurableSet D := hB.diff (measurable_C n _)
  have hA : MeasurableSet A := measurable_arcSet n _ _
  have hW : MeasurableSet W := by
    let Index := {i : ℕ × ℕ // 1 ≤ i.1 ∧ i.1 ≤ ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊ ∧
      i.2 ≤ i.1 ∧ i.2.Coprime i.1}
    have hEq : W = ⋃ i : Index,
        {t : ℝ | |t - (i.val.2 : ℝ) / (i.val.1 : ℝ)| ≤ width i.val.1} := by
      ext t
      constructor
      · rintro ⟨q, a, hq, hb, ha, hc, ht⟩
        exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hb, ha, hc⟩, ht⟩
      · intro ht
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
        exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1, i.property.2.2.1,
          i.property.2.2.2, hi⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun _ =>
      (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  have hMono {p q : ℕ} (hpq : p ≤ q) : C n p ⊆ C n q := by
    intro t ht
    obtain ⟨d, a, hd, hb, ha, hc, hr⟩ := ht
    have hPQ : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    exact ⟨d, a, hd, hb.trans hpq, ha, hc,
      hr.trans (div_le_div_of_nonneg_right hPQ (by positivity))⟩
  have hQpos : 1 ≤ Q n := by
    have h : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
    simpa only [Q, one_pow] using pow_le_pow_left' h 2
  have hQle : Q n ≤ (Q n)^2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left (Q n) hQpos
  have hPle : P n ≤ oldCap :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hGrid : (Nat.log 2 (n + 2))^4 = (Q n)^2 := by
    dsimp only [Q]
    ring
  have hOrd : C n cap = C n ((Q n)^2) ∪ C n oldCap := by
    dsimp only [cap]
    rw [hGrid]
    rcases le_total ((Q n)^2) oldCap with h | h
    · rw [max_eq_right h, Set.union_eq_right.mpr (hMono h)]
    · rw [max_eq_left h, Set.union_eq_left.mpr (hMono h)]
  have hCompressed : D \ A = J := by
    ext t
    have h₁ : t ∈ C n (Q n) → t ∈ C n ((Q n)^2) := fun ht => hMono hQle ht
    have h₂ : t ∈ C n (P n) → t ∈ C n oldCap := fun ht => hMono hPle ht
    change (((((t ∉ C n (Q n) ∧ c n t ∧ t ∉ C n ((Q n)^2)) ∧
      t ∉ C n (P n)) ∧ (y / 2 < ‖F t‖^2 ∧ ‖F t‖^2 ≤ 4 * y)) ∧
      t ∉ C n oldCap) ∧ t ∉ A) ↔
        ((c n t ∧ y / 2 < ‖F t‖^2 ∧ ‖F t‖^2 ≤ 4 * y) ∧ t ∉ C n cap) ∧ t ∉ A
    rw [hOrd]
    constructor
    · rintro ⟨⟨⟨⟨⟨_, hCos, hGrid⟩, _⟩, hLower, hUpper⟩, hOld⟩, hMixed⟩
      refine ⟨⟨⟨hCos, hLower, hUpper⟩, ?_⟩, hMixed⟩
      intro ht
      change t ∈ C n ((Q n)^2) ∨ t ∈ C n oldCap at ht
      exact ht.elim hGrid hOld
    · rintro ⟨⟨⟨hCos, hLower, hUpper⟩, hUnion⟩, hMixed⟩
      have hGrid : t ∉ C n ((Q n)^2) := fun ht => hUnion (Set.mem_union_left _ ht)
      have hOld : t ∉ C n oldCap := fun ht => hUnion (Set.mem_union_right _ ht)
      exact ⟨⟨⟨⟨⟨fun ht => hGrid (h₁ ht), hCos, hGrid⟩, fun ht => hOld (h₂ ht)⟩,
        hLower, hUpper⟩, hOld⟩, hMixed⟩
  have hSplit (X Y : Set ℝ) (hX : MeasurableSet X) (hY : MeasurableSet Y) :
      I X = I (X ∩ Y) + I (X \ Y) := by
    have hInt (E : Set ℝ) (hE : MeasurableSet E) :
        IntervalIntegrable (E.indicator (fun _ => (1 : ℝ))) volume (0 : ℝ) 1 :=
      ⟨intervalIntegrable_const.1.indicator hE, intervalIntegrable_const.2.indicator hE⟩
    have hEq : X.indicator (fun _ => (1 : ℝ)) =
        fun t => (X ∩ Y).indicator (fun _ => (1 : ℝ)) t +
          (X \ Y).indicator (fun _ => (1 : ℝ)) t := by
      funext t
      by_cases hx : t ∈ X <;> by_cases hy : t ∈ Y <;> simp [hx, hy]
    dsimp only [I]
    rw [hEq, intervalIntegral.integral_add (hInt _ (hX.inter hY)) (hInt _ (hX.diff hY))]
  have hShort' : y * I (J ∩ W) ≤ (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2) :=
    hShort n (by omega) heven j hlow hhigh
  have hb : y < (n : ℝ) ^ (1601 / 1000 : ℝ) := hhigh
  have hOther' : y * I (J \ W) ≤ (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2) := by
    rcases lt_or_ge y ((n : ℝ) ^ (3201 / 2000 : ℝ)) with hyLow | hyHigh
    · exact hOtherLow n (by omega) heven j hlow hb hyLow
    · exact hOtherHigh n (by omega) heven j hlow hb hyHigh
  have hOut : y * I (D \ A) ≤ (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2) := by
    rw [hSplit (D \ A) W (hD.diff hA) hW, hCompressed, mul_add]
    refine (add_le_add hShort' hOther').trans_eq ?_
    simp only [div_mul_eq_div_div]
    ring
  have hIn : y * I (D ∩ A) ≤ (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2) :=
    hInside n (by omega) heven j hlow hhigh
  change y * I D ≤ (n : ℝ) / (800000 * (1 + Real.log (n : ℝ)) ^ 2)
  rw [hSplit D A hD hA, mul_add]
  refine (add_le_add hIn hOut).trans_eq ?_
  simp only [div_mul_eq_div_div]
  ring
