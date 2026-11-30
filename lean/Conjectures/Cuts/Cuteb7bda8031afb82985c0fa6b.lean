import Mathlib

-- child 1 zh: 主筛：存在阈值，使每个足够大的偶数 x3 的中央五次粗糙候选集中，能写成三个素因子严格递增之积的点至多占二十分之一。
-- child 1 en: Main sieve: beyond a threshold, the central fifth-rough candidates that factor as a product of three primes with the two smaller primes strictly increasing occupy at most one twentieth.
-- child 2 zh: 多出的幂次条件确为更强的要求：同时满足七个条件的点，必满足删去最后一条幂次条件后剩下的六条条件。
-- child 2 en: The extra power condition is a genuine strengthening: every point meeting all seven conditions meets the six conditions that remain after the last power condition is deleted.

theorem Conjectures.Cuts.Cuteb7bda8031afb82985c0fa6b
    (h₁ : ∃ (N : ℕ), ∀ (x3 : ℕ), N ≤ x3 → Even x3 →
      (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)};
        ↑{x6 ∈ x1 x3 | have x7 : ℕ := x3 - x6; have x8 : ℕ := x7.minFac; have x9 : ℕ := (x7 / x8).minFac; have x10 : ℕ := x7 / x8 / x9; Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x8 < x9 ∧ x9 < x10 ∧ x8 * x9 * x10 = x7}.card ≤ (1 / 20 : ℝ) * ↑(x1 x3).card))
    (h₂ : ∀ (x3 x6 : ℕ),
      (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)};
        x6 ∈ x1 x3) →
      (have x7 : ℕ := x3 - x6; have x8 : ℕ := x7.minFac; have x9 : ℕ := (x7 / x8).minFac; have x10 : ℕ := x7 / x8 / x9; Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x8 < x9 ∧ x9 < x10 ∧ x8 * x9 * x10 = x7 ∧ (x8 * x9) ^ (12 : ℕ) ≤ x3 ^ (5 : ℕ)) →
      (have x7 : ℕ := x3 - x6; have x8 : ℕ := x7.minFac; have x9 : ℕ := (x7 / x8).minFac; have x10 : ℕ := x7 / x8 / x9; Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x8 < x9 ∧ x9 < x10 ∧ x8 * x9 * x10 = x7)) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; ∃ (x2 : ℕ),   ∀ (x3 : ℕ),     x2 ≤ x3 →       Even x3 →         ↑{x6 ∈ x1 x3 |                 have x7 : ℕ := x3 - x6;                 have x8 : ℕ := x7.minFac;                 have x9 : ℕ := (x7 / x8).minFac;                 have x10 : ℕ := x7 / x8 / x9;                 Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x8 < x9 ∧ x9 < x10 ∧ x8 * x9 * x10 = x7 ∧ (x8 * x9) ^ (12 : ℕ) ≤ x3 ^ (5 : ℕ)}.card ≤           (1 / 20 : ℝ) * ↑(x1 x3).card) := by
  obtain ⟨N, hN⟩ := h₁
  refine ⟨N, ?_⟩
  intro x3 hx3 hEven
  let S : ℕ → Finset ℕ := fun (n : ℕ) => {x2 ∈ Finset.range n | Nat.Prime x2 ∧ n < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * n ∧ (1 : ℕ) < n - x2 ∧ n < (n - x2).minFac ^ (5 : ℕ)}
  let T7 : Finset ℕ := {x6 ∈ S x3 | have x7 : ℕ := x3 - x6; have x8 : ℕ := x7.minFac; have x9 : ℕ := (x7 / x8).minFac; have x10 : ℕ := x7 / x8 / x9; Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x8 < x9 ∧ x9 < x10 ∧ x8 * x9 * x10 = x7 ∧ (x8 * x9) ^ (12 : ℕ) ≤ x3 ^ (5 : ℕ)}
  let T6 : Finset ℕ := {x6 ∈ S x3 | have x7 : ℕ := x3 - x6; have x8 : ℕ := x7.minFac; have x9 : ℕ := (x7 / x8).minFac; have x10 : ℕ := x7 / x8 / x9; Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x8 < x9 ∧ x9 < x10 ∧ x8 * x9 * x10 = x7}
  change (T7.card : ℝ) ≤ (1 / 20 : ℝ) * ((S x3).card : ℝ)
  have hsub : T7 ⊆ T6 := by
    intro x6 hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, h₂ x3 x6 hx.1 hx.2⟩
  have hstep : (T7.card : ℝ) ≤ (T6.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmain : (T6.card : ℝ) ≤ (1 / 20 : ℝ) * ((S x3).card : ℝ) := hN x3 hx3 hEven
  exact hstep.trans hmain
