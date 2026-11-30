import Mathlib

/-!
# 拆题：L-goldbach-linnik-triple-centered-energy

父题断言：某类例外集在 `[1, X]` 内的计数是 `X^(1−δ)` 级别。
拆法把「存在某个 admissible 的 δ」与「具体在 δ = 1/2 处的计数估计」分开：

* `child 1` 是硬核：δ = 1/2 这一具体指数下的例外集计数界；
* `child 2` 只是 `0 < 1/2 ∧ 1/2 < 1`，用于从 `child 1` 组装出父题的 `∃ δ ∧ 0<δ ∧ δ<1`。
-/

-- child 1 zh: δ = 1/2 时例外集的计数界：存在 X₀，使所有足够大的 X 有计数 ≤ X^(1/2)。
-- child 1 en: The counting bound at the explicit exponent delta = 1/2: for all large X the exceptional count is at most X^(1/2).
-- child 2 zh: 显式常数核对 0 < 1/2 ∧ 1/2 < 1。
-- child 2 en: The elementary constant check 0 < 1/2 and 1/2 < 1.

theorem Conjectures.Cuts.Cute775ab155fd2e474a9fb9eff
    (hMain : let L := fun N : ℕ => Nat.log 2 N; let r := fun N m : ℕ => ∑ a ∈ Finset.Icc 1 (L N), ∑ b ∈ Finset.Icc 1 (L N), ∑ c ∈ Finset.Icc 1 (L N), let p := m - (2^a + 2^b + 2^c); if Nat.Prime p then Real.log (p : ℝ) else 0; ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (∑ m ∈ (Finset.range (N+1)).filter (fun m => Odd m), (r N m - 2*(L N : ℝ)^3)^2) ≤ (1 - (1 / 2 : ℝ))*2*(N : ℝ)*(L N : ℝ)^6)
    (hConst : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) :
    (let L := fun N : ℕ => Nat.log 2 N; let r := fun N m : ℕ => ∑ a ∈ Finset.Icc 1 (L N), ∑ b ∈ Finset.Icc 1 (L N), ∑ c ∈ Finset.Icc 1 (L N), let p := m - (2^a + 2^b + 2^c); if Nat.Prime p then Real.log (p : ℝ) else 0; ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (∑ m ∈ (Finset.range (N+1)).filter (fun m => Odd m), (r N m - 2*(L N : ℝ)^3)^2) ≤ (1-δ)*2*(N : ℝ)*(L N : ℝ)^6) := by
  dsimp only at hMain
  obtain ⟨X₀, hX₀⟩ := hMain
  exact ⟨1 / 2, hConst.1, hConst.2, X₀, hX₀⟩
