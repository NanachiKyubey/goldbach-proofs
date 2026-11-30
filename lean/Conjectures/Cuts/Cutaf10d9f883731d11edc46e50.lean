import Mathlib

-- child 1 zh: 对任意有限自然数集 A，满足 a < b < c < d 且 a + d = b + c 的 A 中四元组个数不超过按两数之和 s 统计的较小加数对有序对总数 ∑ g(s)(g(s)-1)。
-- child 1 en: For any finite set A of naturals, the number of quadruples a < b < c < d in A with a + d = b + c is at most the sum over s in A + A of g(s)(g(s) - 1), where g(s) counts representations s = a + d with a < d in A.
-- child 2 zh: 存在常数 C 大于 0，对每个 x 至少为 2，记 A 为半窗内的奇素数集合，当 A 的基数平方不超过 (log x)² 时，A + A 上无序素数和重复表示二阶项 ∑ g(s)(g(s)-1) 至多为 C 乘以 A 的基数平方。
-- child 2 en: There is a positive constant C such that for every x at least 2, with A the odd primes in the half-window, if the square of the size of A is at most (log x)², then the sum over s in A + A of g(s)(g(s) - 1) is at most C times the square of the size of A.

theorem Conjectures.Cuts.Cutaf10d9f883731d11edc46e50
    (hcomb : ∀ (A : Finset ℕ),
      let Q := (A ×ˢ (A ×ˢ A)).filter (fun t =>
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 + (t.2.1 - t.1) ∈ A)
      let S := (A ×ˢ A).image (fun p => p.1 + p.2)
      let g : ℕ → ℝ := fun s => ↑({a ∈ A | a < s - a ∧ s - a ∈ A}).card
      (Q.card : ℝ) ≤ ∑ s ∈ S, g s * (g s - (1 : ℝ)))
    (hsum : ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (x : ℝ), (2 : ℝ) ≤ x →
      let W : ℝ := Real.log x ^ (2 : ℕ)
      let lo : ℕ := ⌊x / (2 : ℝ)⌋₊
      let hi : ℕ := ⌊(x + (123 : ℝ) * W) / (2 : ℝ)⌋₊
      let A : Finset ℕ := {p ∈ Finset.Ioc lo hi | Nat.Prime p ∧ Odd p}
      let S := (A ×ˢ A).image (fun p => p.1 + p.2)
      let g : ℕ → ℝ := fun s => ↑({a ∈ A | a < s - a ∧ s - a ∈ A}).card
      (↑A.card : ℝ) ^ (2 : ℕ) ≤ W → ∑ s ∈ S, g s * (g s - (1 : ℝ)) ≤ C * (↑A.card : ℝ) ^ (2 : ℕ)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         let x4 : ℝ := Real.log x2 ^ (2 : ℕ);         let x5 : ℕ := ⌊x2 / (2 : ℝ)⌋₊;         let x6 : ℕ := ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊;         let x7 : Finset ℕ := {x7 ∈ Finset.Ioc x5 x6 | Nat.Prime x7 ∧ Odd x7};         have x8 : Finset (ℕ × ℕ × ℕ) := {x8 ∈ x7 ×ˢ x7 ×ˢ x7 | x8.1 < x8.2.1 ∧ x8.2.1 < x8.2.2 ∧ x8.2.2 + (x8.2.1 - x8.1) ∈ x7};         (↑x7.card : ℝ) ^ (2 : ℕ) ≤ x4 → (↑x8.card : ℝ) ≤ x1 * (↑x7.card : ℝ) ^ (2 : ℕ)) := by
  rcases hsum with ⟨C, hC, hsum⟩
  refine ⟨C, hC, ?_⟩
  intro x2 hx2
  let x4 : ℝ := Real.log x2 ^ (2 : ℕ)
  let x5 : ℕ := ⌊x2 / (2 : ℝ)⌋₊
  let x6 : ℕ := ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊
  let x7 : Finset ℕ := {x7 ∈ Finset.Ioc x5 x6 | Nat.Prime x7 ∧ Odd x7}
  have h1 := hcomb x7
  have h2 := hsum x2 hx2
  dsimp only at h1 h2 ⊢
  intro hsparse
  exact le_trans h1 (h2 hsparse)
