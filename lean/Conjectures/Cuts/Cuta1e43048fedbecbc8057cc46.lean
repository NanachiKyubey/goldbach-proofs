import Mathlib

/-!
# 拆题：L-goldbach-farey-late-positive-excess

父题要求：存在阈值 `N₀ ≥ 64`，使所有偶数 `n ≥ N₀` 上，「晚段素数的超额」总和不超过 `(9/20)·V n (√n)`。
拆法把「阈值本身」与「对所有 admissible 阈值都成立的界」分开：

* `child 1`：对**任意** `N₀ ≥ 64`，从 `N₀` 起所有偶数都满足该不等式（比父题强：父题只需一个阈值）；
* `child 2`：`64 ≤ 64`，用来把 `child 1` 在 `N₀ = 64` 处实例化。

父题 ⇐ child 1 ∧ child 2：取 `N₀ = 64` 即可。
-/

-- child 1 zh: 对任意阈值 N₀ ≥ 64，从 N₀ 起的所有偶数都满足晚段超额 ≤ (9/20)·V n (√n)。
-- child 1 en: For every threshold N0 >= 64, all even n >= N0 satisfy the late-excess bound.
-- child 2 zh: 阈值核对 64 ≤ 64。
-- child 2 en: The elementary threshold check 64 <= 64.

theorem Conjectures.Cuts.Cuta1e43048fedbecbc8057cc46
    (hBound : let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3)
      let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime
      let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))
      let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let Z₂ := Nat.sqrt
      let hit := fun n p : ℕ => ((I n).filter (fun u => u.Coprime n ∧ (u*(n-u)).minFac = p)).card
      ∀ N₀ : ℕ, 64 ≤ N₀ → ∀ n : ℕ, N₀ ≤ n → Even n →
        (∑ p ∈ (P (Z₂ n)).filter (fun p => Z₁ n < p), max 0 ((hit n p : ℝ) - (V n (p-1) - V n p))) ≤
          (9/20 : ℝ)*V n (Z₂ n))
    (hThreshold : (64 : ℕ) ≤ 64) :
    (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; let hit := fun n p : ℕ => ((I n).filter (fun u => u.Coprime n ∧ (u*(n-u)).minFac = p)).card; ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n → (∑ p ∈ (P (Z₂ n)).filter (fun p => Z₁ n < p), max 0 ((hit n p : ℝ) - (V n (p-1) - V n p))) ≤ (9/20 : ℝ)*V n (Z₂ n)) := by
  dsimp only at hBound ⊢
  exact ⟨64, hThreshold, hBound 64 hThreshold⟩
