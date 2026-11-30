import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Finset MeasureTheory

-- The full rational-grid count supplies a log saving when the odd part of the
-- arc denominator is large. In the other range all primitive conductors
-- dividing the arc denominator also have small odd part.
-- The zero expansion is discussed in Pintz, Part I, Section 8.
-- https://arxiv.org/pdf/1804.05561

-- child 1 zh: 选取一个固定的对数幂阈值，在分母奇数部分大于该阈值的共振窄弧上控制余项平方能量。
-- child 1 en: Choose a fixed logarithmic power threshold and bound the residual energy on resonant narrow arcs whose denominator has odd part above it.
-- child 2 zh: 对每个固定的对数幂阈值，在分母奇数部分不超过该阈值的共振窄弧上控制余项平方能量。
-- child 2 en: For each fixed logarithmic power threshold, bound the residual energy on resonant narrow arcs whose denominator has odd part at most it.

theorem Conjectures.Cuts.Cutd661f549579a17a4e9bb142b
  (largeOddPart :
    ∃ B N : ℕ, ∀ n ≥ N,
      let L := max 1 (Nat.log 2 n / 2)
      let P := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
      let resonant := {t : ℝ | (1 / 2 : ℝ) < (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)}
      let series := fun (w : ℕ → ℂ) (t : ℝ) => ∑ k ∈ Finset.range (n + 1),
        w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      (∫ t in (0 : ℝ)..1, ∑ q ∈ (Finset.Icc 1 P).filter
          (fun q => (Nat.log 2 (n + 2)) ^ B < q / 2 ^ (q.factorization 2)),
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ({s : ℝ | |s - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)} ∩ resonant).indicator
            (fun s => ‖series (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s -
              (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              series (fun _ => (1 : ℂ)) (s - (a : ℝ) / q)‖ ^ 2) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2))
  (smallOddPart :
    ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let L := max 1 (Nat.log 2 n / 2)
      let P := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
      let resonant := {t : ℝ | (1 / 2 : ℝ) < (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)}
      let series := fun (w : ℕ → ℂ) (t : ℝ) => ∑ k ∈ Finset.range (n + 1),
        w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      (∫ t in (0 : ℝ)..1, ∑ q ∈ (Finset.Icc 1 P).filter
          (fun q => q / 2 ^ (q.factorization 2) ≤ (Nat.log 2 (n + 2)) ^ B),
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ({s : ℝ | |s - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)} ∩ resonant).indicator
            (fun s => ‖series (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s -
              (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              series (fun _ => (1 : ℂ)) (s - (a : ℝ) / q)‖ ^ 2) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2)) :
  (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));     have x5 : ℕ := ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊;     have x6 : Set ℝ := {x6 : ℝ | (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range x4, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑x4 : ℝ)};     have x7 : (ℕ → ℂ) → ℝ → ℂ := fun (x7 : ℕ → ℂ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x2 + (1 : ℕ)), x7 x9 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * x8)) : ℂ) * Complex.I);     ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x9 ∈ Finset.Icc (1 : ℕ) x5, ∑ x10 ∈ Finset.range (x9 + (1 : ℕ)) with x10.Coprime x9, ({x11 : ℝ | |x11 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x5 : ℝ) / ((↑x9 : ℝ) * (↑x2 : ℝ))} ∩ x6).indicator (fun (x11 : ℝ) => ‖x7 (fun (x12 : ℕ) => (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) : ℂ)) x11 - (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℂ) / (↑x9.totient : ℂ) * x7 (fun (x12 : ℕ) => (1 : ℂ)) (x11 - (↑x10 : ℝ) / (↑x9 : ℝ))‖ ^ (2 : ℕ)) x8 ≤ (↑x2 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x2 : ℝ)) ^ (2 : ℕ))) := by
  obtain ⟨B, Nl, hl⟩ := largeOddPart
  obtain ⟨Ns, hs⟩ := smallOddPart B
  refine ⟨max Nl Ns, ?_⟩
  intro n hn
  let L := max 1 (Nat.log 2 n / 2)
  let P := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  let response (t : ℝ) := (∑ j ∈ Finset.range L,
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)
  let resonant := {t : ℝ | (1 / 2 : ℝ) < response t}
  let series (w : ℕ → ℂ) (t : ℝ) := ∑ k ∈ Finset.range (n + 1),
    w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
  let window (q a : ℕ) :=
    {t : ℝ | |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)} ∩ resonant
  let energy (q a : ℕ) (t : ℝ) :=
    ‖series (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
      series (fun _ => (1 : ℂ)) (t - (a : ℝ) / q)‖ ^ 2
  let numerators (q : ℕ) := (Finset.range (q + 1)).filter (fun a => a.Coprime q)
  let sumForDenominator (q : ℕ) (t : ℝ) :=
    ∑ a ∈ numerators q, (window q a).indicator (energy q a) t
  let denominators : Finset ℕ := Finset.Icc 1 P
  let threshold := (Nat.log 2 (n + 2)) ^ B
  let large := denominators.filter (fun q => threshold < q / 2 ^ (q.factorization 2))
  let small := denominators.filter (fun q => q / 2 ^ (q.factorization 2) ≤ threshold)
  have hResponse : Continuous response := by
    unfold response
    fun_prop
  have hResonant : MeasurableSet resonant :=
    (isOpen_lt continuous_const hResponse).measurableSet
  have hTerm (q a : ℕ) :
      IntervalIntegrable ((window q a).indicator (energy q a)) volume 0 1 := by
    have hWindow : MeasurableSet (window q a) :=
      (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet.inter hResonant
    have hEnergy : Continuous (energy q a) := by
      unfold energy series
      fun_prop
    exact ⟨(hEnergy.intervalIntegrable 0 1).1.indicator hWindow,
      (hEnergy.intervalIntegrable 0 1).2.indicator hWindow⟩
  have hDenominator (q : ℕ) : IntervalIntegrable (sumForDenominator q) volume 0 1 := by
    unfold sumForDenominator
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum (numerators q) (fun a _ => hTerm q a)
  have hIntegrable (s : Finset ℕ) :
      IntervalIntegrable (fun t => ∑ q ∈ s, sumForDenominator q t) volume 0 1 := by
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum s (fun q _ => hDenominator q)
  have hPartition (t : ℝ) :
      (∑ q ∈ denominators, sumForDenominator q t) =
        (∑ q ∈ large, sumForDenominator q t) + (∑ q ∈ small, sumForDenominator q t) := by
    have hComplement : denominators.filter
        (fun q => ¬ threshold < q / 2 ^ (q.factorization 2)) = small := by
      ext q
      simp [small, not_lt]
    rw [← hComplement]
    exact (Finset.sum_filter_add_sum_filter_not denominators
      (fun q => threshold < q / 2 ^ (q.factorization 2))
      (fun q => sumForDenominator q t)).symm
  have hLarge :
      (∫ t in (0 : ℝ)..1, ∑ q ∈ large, sumForDenominator q t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2) :=
    hl n ((Nat.le_max_left Nl Ns).trans hn)
  have hSmall :
      (∫ t in (0 : ℝ)..1, ∑ q ∈ small, sumForDenominator q t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2) :=
    hs n ((Nat.le_max_right Nl Ns).trans hn)
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ denominators, sumForDenominator q t) ≤ _
  have hPartitionFn :
      (fun t => ∑ q ∈ denominators, sumForDenominator q t) =
        (fun t => (∑ q ∈ large, sumForDenominator q t) +
          (∑ q ∈ small, sumForDenominator q t)) :=
    funext hPartition
  rw [hPartitionFn, intervalIntegral.integral_add (hIntegrable large) (hIntegrable small)]
  exact (add_le_add hLarge hSmall).trans_eq (by
    have hScale : (3200000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 =
        2 * (1600000 * (1 + Real.log (n : ℝ)) ^ 2) := by ring
    rw [← add_div, ← two_mul, hScale, mul_div_mul_left _ _ two_ne_zero])
