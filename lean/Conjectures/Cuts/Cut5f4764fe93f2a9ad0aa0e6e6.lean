import Mathlib

/-!
# 拆题：L-goldbach-centered-triangle-log-saving

父题：在黎曼猜想下，中心三角形的 von Mangoldt 偏差双重和
`∑_{a,b ≤ N, a+b ≤ N} (Λ(a)-1)(Λ(b)-1)` 具有 `C·N·log²N` 量级的界，常数 C 存在但不显式。

拆法把「常数」与「对任意常数都成立的界」分开：

* `child 1`：RH 下，对**任意**正常数 C，都有 `|双重和| ≤ C·N·log²N`（比父题强：父题只需存在一个 C）；
* `child 2`：存在正实数 C。

父题 ⇐ child 1 ∧ child 2：先取出 child 2 的 C，再交给 child 1。
-/

-- child 1 zh: 黎曼猜想下，对任意正实数 C 与所有 N ≥ 2，中心三角形双重和的绝对值 ≤ C·N·log²N。
-- child 1 en: Under RH, for every positive real C and every N >= 2 the centred-triangle double sum is bounded by C·N·log^2 N.
-- child 2 zh: 存在正实数 C。
-- child 2 en: There exists a positive real constant C.

theorem Conjectures.Cuts.Cut5f4764fe93f2a9ad0aa0e6e6
    (hUniform : let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
      RiemannHypothesis → ∀ C : ℝ, 0 < C → ∀ N : ℕ, 2 ≤ N →
        |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), z a * z b| ≤
          C*(N : ℝ)*(Real.log (N : ℝ))^2)
    (hConst : ∃ C : ℝ, 0 < C) :
    (let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ); RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), z a * z b| ≤ C*(N : ℝ)*(Real.log (N : ℝ))^2) := by
  dsimp only
  intro hRH
  dsimp only at hUniform
  obtain ⟨C, hC⟩ := hConst
  exact ⟨C, hC, hUniform hRH C hC⟩
