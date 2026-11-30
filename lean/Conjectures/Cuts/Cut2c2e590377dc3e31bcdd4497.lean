import Mathlib

-- child 1 zh: 增量参数不超过十的负十四次方时，Selberg 短区间平方均值差满足带一次对数的上界。
-- child 1 en: For increments at most ten to the minus fourteen, the squared short-interval theta variance obeys the single-log bound.
-- child 2 zh: 增量参数在十的负十四次方与负十三次方之间时满足同一边界。
-- child 2 en: For increments between ten to the minus fourteen and ten to the minus thirteen the same bound holds.

theorem Conjectures.Cuts.Cut2c2e590377dc3e31bcdd4497
    (h1 : let θ := fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ); RiemannHypothesis → ∀ x δ : ℝ, (10 : ℝ)^13 ≤ x → 0 < δ → δ ≤ 1/(10 : ℝ)^13 → δ ≤ 1/(10 : ℝ)^14 → (intervalIntegral (fun y : ℝ => (θ ((1+δ)*y) - θ y - δ*y)^2) (1 : ℝ) x MeasureTheory.volume) ≤ (25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ)*x^2)
    (h2 : let θ := fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ); RiemannHypothesis → ∀ x δ : ℝ, (10 : ℝ)^13 ≤ x → 0 < δ → δ ≤ 1/(10 : ℝ)^13 → 1/(10 : ℝ)^14 < δ → (intervalIntegral (fun y : ℝ => (θ ((1+δ)*y) - θ y - δ*y)^2) (1 : ℝ) x MeasureTheory.volume) ≤ (25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ)*x^2) :
    (let θ := fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ); RiemannHypothesis → ∀ x δ : ℝ, (10 : ℝ)^13 ≤ x → 0 < δ → δ ≤ 1/(10 : ℝ)^13 → (intervalIntegral (fun y : ℝ => (θ ((1+δ)*y) - θ y - δ*y)^2) (1 : ℝ) x MeasureTheory.volume) ≤ (25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ)*x^2) := by
  dsimp only
  intro hRH x δ hx hpos hsmall
  by_cases h : δ ≤ 1/(10 : ℝ)^14
  · exact h1 hRH x δ hx hpos hsmall h
  · exact h2 hRH x δ hx hpos hsmall (lt_of_not_ge h)
