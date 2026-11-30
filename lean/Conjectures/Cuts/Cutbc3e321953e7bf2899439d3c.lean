import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

-- child 1 zh: 冻结两条 Vaughan 权重及宽弧遮罩后，根号长偶频率块的归一化能量均值趋于零。
-- child 1 en: Freeze both Vaughan weights and the wide-arc mask; the normalized energy mean on the square-root-length even frequency block tends to zero.
-- child 2 zh: 在同一根号频率块上，将冻结数据换回各目标自身的数据，归一化幅值差的平方均值趋于零。
-- child 2 en: On the same square-root frequency block, the mean squared error between moving-data and frozen-data normalized amplitudes tends to zero.

theorem Conjectures.Cuts.Cutbc3e321953e7bf2899439d3c
  (frozen : (
    let B := fun (n : ℕ) (p : ℝ) => ⌊(n : ℝ)^p⌋₊
    let U := fun n => B n (1/16)
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
    let w := fun (n l h m : ℕ) =>
      ∑ a ∈ m.divisors with l < a ∧ a ≤ h ∧ U n < m/a,
        (∑ d ∈ a.divisors with U n < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
          ArithmeticFunction.vonMangoldt (m/a)
    let S := fun (n l h : ℕ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n+1), (w n l h k : ℂ)*E ((k : ℝ)*t)
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B n (1/3) ∧ a ≤ q ∧
      a.Coprime q ∧ |t-(a : ℝ)/(q : ℝ)| ≤
        ((256*B n (1/3)*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*(n : ℝ))}
    let T := fun n m : ℕ =>
      ‖intervalIntegral (fun t => (W n)ᶜ.indicator
        (fun x => S n (U n) (B n (1/4)) x*S n (B n (1/3)) (B n (2/3)) x*
          E (-(m : ℝ)*x)) t) (0 : ℝ) 1 MeasureTheory.volume‖/(m : ℝ)
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (∑ j ∈ Finset.range (n.sqrt+1), (T n (n+2*j))^2)/((n.sqrt+1 : ℕ) : ℝ) ≤ e))
  (moving : (
    let B := fun (n : ℕ) (p : ℝ) => ⌊(n : ℝ)^p⌋₊
    let U := fun n => B n (1/16)
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
    let w := fun (n l h m : ℕ) =>
      ∑ a ∈ m.divisors with l < a ∧ a ≤ h ∧ U n < m/a,
        (∑ d ∈ a.divisors with U n < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
          ArithmeticFunction.vonMangoldt (m/a)
    let S := fun (n l h : ℕ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n+1), (w n l h k : ℂ)*E ((k : ℝ)*t)
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B n (1/3) ∧ a ≤ q ∧
      a.Coprime q ∧ |t-(a : ℝ)/(q : ℝ)| ≤
        ((256*B n (1/3)*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*(n : ℝ))}
    let T := fun n m : ℕ =>
      ‖intervalIntegral (fun t => (W n)ᶜ.indicator
        (fun x => S n (U n) (B n (1/4)) x*S n (B n (1/3)) (B n (2/3)) x*
          E (-(m : ℝ)*x)) t) (0 : ℝ) 1 MeasureTheory.volume‖/(m : ℝ)
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (∑ j ∈ Finset.range (n.sqrt+1),
        (T (n+2*j) (n+2*j)-T n (n+2*j))^2)/((n.sqrt+1 : ℕ) : ℝ) ≤ e)) :
  (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (‖x7 x8‖ / (↑x8 : ℝ)) ^ (2 : ℕ); have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => (∑ x11 ∈ Finset.range (x10 + (1 : ℕ)), x8 (x9 + (2 : ℕ) * x11)) / (↑(x10 + (1 : ℕ)) : ℝ); ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → x9 x13 x13.sqrt ≤ x9 x13 x13 + x10) := by
  let T : ℕ → ℕ → ℝ :=
    let B := fun (n : ℕ) (p : ℝ) => ⌊(n : ℝ)^p⌋₊
    let U := fun n => B n (1/16)
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
    let w := fun (n l h m : ℕ) =>
      ∑ a ∈ m.divisors with l < a ∧ a ≤ h ∧ U n < m/a,
        (∑ d ∈ a.divisors with U n < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
          ArithmeticFunction.vonMangoldt (m/a)
    let S := fun (n l h : ℕ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n+1), (w n l h k : ℂ)*E ((k : ℝ)*t)
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B n (1/3) ∧ a ≤ q ∧
      a.Coprime q ∧ |t-(a : ℝ)/(q : ℝ)| ≤
        ((256*B n (1/3)*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*(n : ℝ))}
    let T := fun n m : ℕ =>
      ‖intervalIntegral (fun t => (W n)ᶜ.indicator
        (fun x => S n (U n) (B n (1/4)) x*S n (B n (1/3)) (B n (2/3)) x*
          E (-(m : ℝ)*x)) t) (0 : ℝ) 1 MeasureTheory.volume‖/(m : ℝ)
    T
  change (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    (∑ j ∈ range (n.sqrt+1), (T n (n+2*j))^2)/((n.sqrt+1 : ℕ) : ℝ) ≤ e) at frozen
  change (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    (∑ j ∈ range (n.sqrt+1), (T (n+2*j) (n+2*j)-T n (n+2*j))^2)/
      ((n.sqrt+1 : ℕ) : ℝ) ≤ e) at moving
  change ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    (∑ j ∈ range (n.sqrt+1), (T (n+2*j) (n+2*j))^2)/((n.sqrt+1 : ℕ) : ℝ) ≤
      (∑ j ∈ range (n+1), (T (n+2*j) (n+2*j))^2)/((n+1 : ℕ) : ℝ) + e
  intro e he
  obtain ⟨N₁,h₁⟩ := frozen (e/4) (by positivity)
  obtain ⟨N₂,h₂⟩ := moving (e/4) (by positivity)
  refine ⟨max N₁ N₂,fun n hn even => ?_⟩
  have hf := h₁ n (by omega) even
  have hm := h₂ n (by omega) even
  have hsum :
      (∑ j ∈ range (n.sqrt+1), (T (n+2*j) (n+2*j))^2) ≤
        2*(∑ j ∈ range (n.sqrt+1), (T n (n+2*j))^2) +
        2*(∑ j ∈ range (n.sqrt+1), (T (n+2*j) (n+2*j)-T n (n+2*j))^2) := by
    calc
      _ ≤ ∑ j ∈ range (n.sqrt+1),
          (2*(T n (n+2*j))^2+2*(T (n+2*j) (n+2*j)-T n (n+2*j))^2) := by
        apply sum_le_sum
        intro j _
        nlinarith only [sq_nonneg (T (n+2*j) (n+2*j)-2*T n (n+2*j))]
      _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hdiv := div_le_div_of_nonneg_right hsum
    (show (0 : ℝ) ≤ ((n.sqrt+1 : ℕ) : ℝ) by positivity)
  have hsmall :
      (∑ j ∈ range (n.sqrt+1), (T (n+2*j) (n+2*j))^2)/((n.sqrt+1 : ℕ) : ℝ) ≤ e := by
    have hscaled :
        (2*(∑ j ∈ range (n.sqrt+1), (T n (n+2*j))^2) +
         2*(∑ j ∈ range (n.sqrt+1), (T (n+2*j) (n+2*j)-T n (n+2*j))^2))/
          ((n.sqrt+1 : ℕ) : ℝ) ≤ e := by
      rw [add_div,mul_div_assoc,mul_div_assoc]
      linarith only [hf,hm]
    exact hdiv.trans hscaled
  have hlong : (0 : ℝ) ≤
      (∑ j ∈ range (n+1), (T (n+2*j) (n+2*j))^2)/((n+1 : ℕ) : ℝ) :=
    div_nonneg (sum_nonneg fun j _ => sq_nonneg _) (by positivity)
  linarith only [hsmall,hlong]
