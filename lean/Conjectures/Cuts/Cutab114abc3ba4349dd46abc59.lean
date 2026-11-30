import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

-- child 1 en: Bound the real part of the cross integral above by epsilon times half the target.
-- child 1 zh: 交叉积分的实部至多为任意给定正数与靶点一半的乘积。
-- child 2 en: Bound the real part of the cross integral below by minus epsilon times half the target.
-- child 2 zh: 交叉积分的实部至少为任意给定正数与靶点一半的负乘积。

theorem Conjectures.Cuts.Cutab114abc3ba4349dd46abc59
    (upper : let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let H := fun n : ℕ => 256 * Q₁ n * Q n
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
      let Λ := ArithmeticFunction.vonMangoldt
      let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
      let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊
      let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊
      let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
      let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
      let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → (Jdeep n (τ₁ n) (τ₂ n)).re ≤ e * (n : ℝ) / 2)
    (lower : let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let H := fun n : ℕ => 256 * Q₁ n * Q n
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
      let Λ := ArithmeticFunction.vonMangoldt
      let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
      let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊
      let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊
      let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
      let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
      let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ) / 2) ≤ (Jdeep n (τ₁ n) (τ₂ n)).re) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x3 x5) : ℂ) * x1 ((↑x5 : ℝ) * x4); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ); have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊(↑x9 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x10 : ℕ → ℕ := fun (x10 : ℕ) => ⌊(↑x10 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x11 : ℕ → ℕ := fun (x11 : ℕ) => ⌊(↑x11 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x12 : ℕ → ℕ → ℝ := fun (x12 x13 : ℕ) => ∑ x14 ∈ x13.divisors with x9 x12 < x14 ∧ x14 ≤ x10 x12 ∧ x9 x12 < x13 / x14, (∑ x15 ∈ x14.divisors with x9 x12 < x15, x8 x15) * (x7 : ℕ → ℝ) (x13 / x14); have x13 : ℕ → ℕ → ℝ := fun (x13 x14 : ℕ) => ∑ x15 ∈ x14.divisors with x10 x13 < x15 ∧ x15 ≤ x11 x13 ∧ x9 x13 < x14 / x15, (∑ x16 ∈ x15.divisors with x9 x13 < x16, x8 x16) * (x7 : ℕ → ℝ) (x14 / x15); have x14 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x14 : ℕ) (x15 x16 : ℕ → ℝ) => ∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x14)ᶜ.indicator (fun (x18 : ℝ) => x2 x14 x15 x18 * x2 x14 x16 x18 * x1 (-(↑x14 : ℝ) * x18)) x17; ∀ (x15 : ℝ), (0 : ℝ) < x15 → ∃ (x17 : ℕ), ∀ (x18 : ℕ), x17 ≤ x18 → Even x18 → |(x14 x18 (x12 x18) (x13 x18)).re| ≤ x15 * (↑x18 : ℝ) / (2 : ℝ)) := by
  intro E S Q Q₁ H arcs Λ μ U B₀ B₁ τ₁ τ₂ J
  intro e he
  obtain ⟨Tu, hu⟩ := upper e he
  obtain ⟨Tl, hl⟩ := lower e he
  refine ⟨max Tu Tl, ?_⟩
  intro n hn hEven
  exact abs_le.mpr ⟨hl n ((le_max_right Tu Tl).trans hn) hEven,
    hu n ((le_max_left Tu Tl).trans hn) hEven⟩
