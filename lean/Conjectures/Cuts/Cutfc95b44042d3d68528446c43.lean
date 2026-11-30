import Mathlib

-- child 1 zh: 更强的一阶矩下界：在每个对数平方短窗内，按目标归一化的奇素数对对数权总质量至少为 2a(log x)²，其中 a>0 与起点无关。
-- child 1 en: A stronger uniform lower first moment: in every log-square window the normalized odd-prime-pair logarithmic weight mass is at least twice a(log x)² for some fixed a > 0.
-- child 2 zh: 尺度吸收：对任意 a>0 与 x≥2，a(log x)² 不超过 2a(log x)²。
-- child 2 en: Scaling absorption: for every a > 0 and x ≥ 2, a(log x)² is at most 2a(log x)².

theorem Conjectures.Cuts.Cutfc95b44042d3d68528446c43
    (hStrong : have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         (2 : ℝ) * x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7)
    (hScale : ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         x1 * x5 ≤ (2 : ℝ) * x1 * x5)
    : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7) := by
  obtain ⟨a, ha, hA⟩ := hStrong
  refine ⟨a, ha, ?_⟩
  intro x hx
  exact le_trans (hScale a ha x hx) (hA x hx)
