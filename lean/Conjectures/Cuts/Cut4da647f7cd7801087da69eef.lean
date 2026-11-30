import Mathlib

-- child 1 zh: 对任意有限自然数集 A 和正间距上限 m，同一间距的两个不同起点构成的有序对总数至多为 A 的基数平方加上四倍的 Q。Q 计数 A 内满足 a < b < c < d 和 a + d = b + c 的四元组。
-- child 1 en: For any finite set A of naturals and cutoff m, the total number of ordered pairs of distinct starts for the same positive gap at most m is at most the square of the size of A plus four times Q. Here Q counts a < b < c < d in A with a + d = b + c.
-- child 2 zh: 存在统一常数 C 大于零，对每个 x 至少为 2，令 A 是区间 (x/2, (x+123(log x)²)/2] 内的奇素数。当 A 的基数平方不超过 (log x)² 时，A 内满足 a < b < c < d 和 a + d = b + c 的四元组数至多为 C 乘以 A 的基数平方。
-- child 2 en: There is a positive constant C such that for every x at least 2, let A be the odd primes in (x/2, (x+123(log x)²)/2]. If the square of the size of A is at most (log x)², the number of a < b < c < d in A with a + d = b + c is at most C times the square of its size.

theorem Conjectures.Cuts.Cut4da647f7cd7801087da69eef
    (hcomb : ∀ (m : ℕ) (A : Finset ℕ),
      let Q := (A ×ˢ (A ×ˢ A)).filter (fun t =>
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 + (t.2.1 - t.1) ∈ A)
      let r : ℕ → ℝ := fun h => ↑({p ∈ A | p + h ∈ A}).card
      ∑ h ∈ Finset.Icc 1 m, r h * (r h - 1) ≤ (A.card : ℝ) ^ 2 + 4 * (Q.card : ℝ))
    (hprime : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      let W := Real.log x ^ (2 : ℕ)
      let lo : ℕ := ⌊x / 2⌋₊
      let hi : ℕ := ⌊(x + 123 * W) / 2⌋₊
      let A := {p ∈ Finset.Ioc lo hi | Nat.Prime p ∧ Odd p}
      let Q := (A ×ˢ (A ×ˢ A)).filter (fun t =>
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 + (t.2.1 - t.1) ∈ A)
      (A.card : ℝ) ^ 2 ≤ W → (Q.card : ℝ) ≤ C * (A.card : ℝ) ^ 2) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : ℕ := ⌊x2 / (2 : ℝ)⌋₊;         have x6 : ℕ := ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊;         have x7 : Finset ℕ := {x7 ∈ Finset.Ioc x5 x6 | Nat.Prime x7 ∧ Odd x7};         have x8 : ℝ := ↑x7.card ^ (2 : ℕ);         have x9 : ℕ → ℝ := fun (x9 : ℕ) => ↑{x10 ∈ x7 | x10 + x9 ∈ x7}.card;         x8 ≤ x4 → ∑ x11 ∈ Finset.Icc (1 : ℕ) (x6 - x5), x9 x11 * (x9 x11 - (1 : ℝ)) ≤ x1 * x8) := by
  obtain ⟨C, hC, hprime⟩ := hprime
  refine ⟨1 + 4 * C, by linarith, ?_⟩
  intro x hx W lo hi A n2 r hsparse
  let Q := (A ×ˢ (A ×ˢ A)).filter (fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 + (t.2.1 - t.1) ∈ A)
  have harith : (Q.card : ℝ) ≤ C * n2 := hprime x hx hsparse
  calc
    ∑ h ∈ Finset.Icc 1 (hi - lo), r h * (r h - 1)
        ≤ n2 + 4 * (Q.card : ℝ) := hcomb (hi - lo) A
    _ ≤ n2 + 4 * (C * n2) := by linarith only [harith]
    _ = (1 + 4 * C) * n2 := by ring
