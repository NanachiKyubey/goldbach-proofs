import Mathlib

/- L-goldbach-cut-4c0b2a791d8064029ecc35c2, module Conjectures.Cuts.Cut9ff1ca9d2ad303cd001d1551.
   child 1 zh: 解析核心：同样的最大剩余类误差和，放宽到全部乘积 q1*q2 不超过根号 N 的因子对上，仍有 C*N/log^ε1 上界。
   child 1 en: Analytic core: the same maximal residue-class error sum, widened to all factor pairs with q1*q2 at most the square root of N, still obeys a C*N/log^epsilon1 bound.
   child 2 zh: 记账：非负函数在有限集的子集上的和不超过全集上的和。
   child 2 en: Bookkeeping: the sum of a nonnegative function over a subset of a finite set is at most the sum over the whole set.
   The parent window (both factors at most the square root, second factor
   prime above the fourth root, first factor at most the fourth root, product
   between root/log^e2 and the root) is contained in the child window, and all
   summands are nonnegative as NNReal coercions, so child 2 bridges the sums. -/


theorem Conjectures.Cuts.Cut9ff1ca9d2ad303cd001d1551
    (h₁ : ∀ (x1 x2 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x2 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, have x9 : ℕ → NNReal := fun (x9 : ℕ) => (Finset.range x9).sup fun (x10 : ℕ) => if x10.Coprime x9 then NNReal.mk |∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ)| (abs_nonneg (∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ))) else (0 : NNReal); have x10 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊; ∑ x12 ∈ (Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10) with x12.1 * x12.2 ≤ x10, (↑(x9 (x12.1 * x12.2)) : ℝ) ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1)
    (h₂ : ∀ (g : ℕ × ℕ → ℝ), (∀ (k : ℕ × ℕ), 0 ≤ g k) → ∀ (s t : Finset (ℕ × ℕ)), s ⊆ t → ∑ k ∈ s, g k ≤ ∑ k ∈ t, g k) :
    (∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : ℕ → NNReal := fun (x9 : ℕ) => (Finset.range x9).sup fun (x10 : ℕ) => if x10.Coprime x9 then NNReal.mk |∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ)| (abs_nonneg (∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ))) else (0 : NNReal);               have x10 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊;               have x11 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊;               ∑ x12 ∈ (Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10) with Nat.Prime x12.2 ∧ x7 < x12.2 ^ (4 : ℕ) ∧ x12.1 ^ (4 : ℕ) ≤ x7 ∧ x11 < x12.1 * x12.2 ∧ x12.1 * x12.2 ≤ x10, (↑(x9 (x12.1 * x12.2)) : ℝ) ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro x1 x2 hx1 hx2
  obtain ⟨x5, hx5, x6, hx6⟩ := h₁ x1 x2 hx1 hx2
  refine ⟨x5, hx5, x6, fun x7 hx7 => ?_⟩
  let x9 : ℕ → NNReal := fun (x9 : ℕ) => (Finset.range x9).sup fun (x10 : ℕ) => if x10.Coprime x9 then NNReal.mk |∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ)| (abs_nonneg (∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ))) else (0 : NNReal)
  let x10 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊
  let x11 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊
  have hsub : ((Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10)).filter
      (fun p => Nat.Prime p.2 ∧ x7 < p.2 ^ (4 : ℕ) ∧ p.1 ^ (4 : ℕ) ≤ x7 ∧ x11 < p.1 * p.2 ∧ p.1 * p.2 ≤ x10) ⊆
      ((Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10)).filter
      (fun p => p.1 * p.2 ≤ x10) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hm, hcond⟩
    exact Finset.mem_filter.mpr ⟨hm, hcond.2.2.2.2⟩
  have hc := hx6 x7 hx7
  calc (∑ x12 ∈ ((Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10)).filter
          (fun p => Nat.Prime p.2 ∧ x7 < p.2 ^ (4 : ℕ) ∧ p.1 ^ (4 : ℕ) ≤ x7 ∧ x11 < p.1 * p.2 ∧ p.1 * p.2 ≤ x10),
          (↑(x9 (x12.1 * x12.2)) : ℝ))
      ≤ (∑ x12 ∈ ((Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10)).filter
          (fun p => p.1 * p.2 ≤ x10), (↑(x9 (x12.1 * x12.2)) : ℝ)) :=
      h₂ (fun p => (↑(x9 (p.1 * p.2)) : ℝ)) (fun k => NNReal.coe_nonneg _)
        (((Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10)).filter
          (fun p => Nat.Prime p.2 ∧ x7 < p.2 ^ (4 : ℕ) ∧ p.1 ^ (4 : ℕ) ≤ x7 ∧ x11 < p.1 * p.2 ∧ p.1 * p.2 ≤ x10))
        (((Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10)).filter
          (fun p => p.1 * p.2 ≤ x10)) hsub
    _ ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1 := hc
