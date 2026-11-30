import Mathlib

-- Cut of L-goldbach-cut-ade2510f1bc14ad0c890343c: halve the log-square window.
-- Sticking point: the parent needs a uniform positive lower first moment of the normalized
-- odd-prime-pair logarithmic weights on every window of length 123 (log x)^2. That window is
-- the disjoint union of two half windows of length 123/2 (log x)^2, so it is enough to know
-- the lower bound on each half separately. Shorter windows are the natural sub-problem, and
-- the two halves are independent of each other.
-- child 1 zh: 前半窗：起点 x、长度 123/2 (log x)^2 的短窗内，归一化奇素数对对数权之和至少为 c1 (log x)^2。
-- child 1 en: First half: on the window starting at x of length 123/2 (log x)^2 the normalized odd-prime-pair weight sum is at least c1 (log x)^2.
-- child 2 zh: 后半窗：起点 x + 123/2 (log x)^2、长度 123/2 (log x)^2 的短窗内，同一和至少为 c2 (log x)^2。
-- child 2 en: Second half: on the window starting at x + 123/2 (log x)^2 of length 123/2 (log x)^2 the same sum is at least c2 (log x)^2.
-- Combination: the two half windows are disjoint and their union is the parent window, so the
-- parent bound follows with c = c1 + c2. No earlier cut of this task exists.

theorem Conjectures.Cuts.Cut096831effef1169e51534c87
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 / 2 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7)
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3 + (123 / 2 : ℝ) * x5⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7) := by
  simp only [] at h₁ h₂ ⊢
  obtain ⟨c₁, hc₁, h₁'⟩ := h₁
  obtain ⟨c₂, hc₂, h₂'⟩ := h₂
  refine ⟨c₁ + c₂, by linarith, ?_⟩
  intro x hx
  have hb := h₁' x hx
  have hc := h₂' x hx
  have hL : (0 : ℝ) ≤ Real.log x ^ (2 : ℕ) := sq_nonneg _
  have h₁₂ : ⌊x⌋₊ ≤ ⌊x + (123 / 2 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ :=
    Nat.floor_mono (by linarith)
  have h₂₃ : ⌊x + (123 / 2 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ ≤ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ :=
    Nat.floor_mono (by linarith)
  have hU : Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ =
      Finset.Ioc ⌊x⌋₊ ⌊x + (123 / 2 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ ∪
        Finset.Ioc ⌊x + (123 / 2 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hD : Disjoint (Finset.Ioc ⌊x⌋₊ ⌊x + (123 / 2 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊)
      (Finset.Ioc ⌊x + (123 / 2 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_Ioc] at hn hn'
    omega
  rw [hU, Finset.sum_union hD, add_mul]
  linarith
