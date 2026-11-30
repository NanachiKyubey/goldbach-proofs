import Mathlib

/- L-goldbach-cut-51398934dcf76242850edc32, module Conjectures.Cuts.Cutef0710888ac2f840eee5087a.
   parent zh: 四次及以上多项式的八阶矩上界：C M^ε |A|⁴。
   parent en: Eighth-moment bound for degree at least four: C M^ε |A|^4.
   h₁ zh: 计数核心：对次数至少 4 的整系数多项式与 A ⊆ [1, M]，左右各取 A 中四元组、四项和相等的碰撞对计数不超过 C·M^ε·|A|⁴。
   h₁ en: Counting core: for an integer polynomial of degree at least four and A subset [1, M], the number of quadruple pairs from A on both sides with equal polynomial-value sums is at most C·M^eps·|A|^4.
   h₂ zh: 矩-计数翻译：指数和的八次矩积分不超过等和碰撞对计数（|S|⁸ 展开后逐项用整数频率在 [0,1] 上的正交消去）。
   h₂ en: Moment-to-count translation: the integral of the eighth power of the exponential sum is at most the equal-sum collision-pair count (expand |S|^8 and use orthogonality of integer frequencies on [0,1] termwise).
   八阶矩积分由 child 2 控制在等和碰撞对计数之下（|S|^8 按 (S·conj S)^4 展开，四项和之差为整数，
   在 [0,1] 上积分为 0 除非相等，故积分恰为等和计数）；再由 child 1 该计数不超过 C·M^ε·|A|⁴，
   取同一常数 C 即得目标。两前提均被真实使用。
-/
theorem Conjectures.Cuts.Cutef0710888ac2f840eee5087a
    (h₁ : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ (x9 : Finset ℕ), x9 ⊆ Finset.Icc (1 : ℕ) x7 → (↑{x ∈ Fintype.piFinset (fun _ : Fin 4 => x9) ×ˢ Fintype.piFinset (fun _ : Fin 4 => x9) | ∑ i : Fin 4, Polynomial.eval (↑(x.1 i)) x1 = ∑ i : Fin 4, Polynomial.eval (↑(x.2 i)) x1}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (4 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ) (x9 : Finset ℕ), have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ x9, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x12) x1) * ↑x11); ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x11 x12‖ ^ (8 : ℕ) ≤ (↑{x ∈ Fintype.piFinset (fun _ : Fin 4 => x9) ×ˢ Fintype.piFinset (fun _ : Fin 4 => x9) | ∑ i : Fin 4, Polynomial.eval (↑(x.1 i)) x1 = ∑ i : Fin 4, Polynomial.eval (↑(x.2 i)) x1}.card : ℝ))
    :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ x9, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x12) x1) * ↑x11);                     ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x11 x12‖ ^ (8 : ℕ) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (4 : ℕ)) := by
  intro x1 hx1d1 hx1d2 x4 hx4
  obtain ⟨C, hC, hC'⟩ := h₁ x1 hx1d1 hx1d2 x4 hx4
  refine ⟨C, hC, fun x7 hx7 x9 hx9 => ?_⟩
  exact le_trans (h₂ x1 x9) (hC' x7 hx7 x9 hx9)
