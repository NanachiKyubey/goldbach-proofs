import Mathlib

/- L-goldbach-cut-45d648a90cb7e15a0716df28, module Conjectures.Cuts.Cut0fa22421de6333c539f19ff2.
   parent zh: L-goldbach-mertens-mid-range-bjv16 的拆题前提 3/4
   parent en: Premise 3/4 of a cut of L-goldbach-mertens-mid-range-bjv16
   h₁ zh: 解析核心：同一 Mertens 下界但以天花板自变量表述——log log ⌈x⌉₊ 较 log log x 更强，故此形式蕴含目标。
   h₁ en: Analytic core: the same explicit Mertens lower bound phrased at the ceiling argument — stronger since log log ceil(x) >= log log x.
   h₂ zh: 记账：log log 单调性 log log x ≤ log log ⌈x⌉₊。
   h₂ en: Bookkeeping: log log monotonicity under the ceiling.
   child 1 给出 log log ⌈x⌉₊ + B₁ − err ≤ S；child 2 给出 log log x ≤ log log ⌈x⌉₊；
   linarith 串联即得 log log x + B₁ − err ≤ S。与已核验的 10^12–e^100 区间任务
   (f8cbe73a, submission 64e868bc) 同一分解，仅区间不同。
-/
theorem Conjectures.Cuts.Cut0fa22421de6333c539f19ff2
    (h₁ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))
    (h₂ : ∀ (x2 : ℝ), (1 : ℝ) < x2 → Real.log (Real.log x2) ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)))
    :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)) := by
  refine fun x2 hlow hhigh => ?_
  have h1 := h₁ x2 hlow hhigh
  have h2 := h₂ x2 (by linarith)
  linarith
