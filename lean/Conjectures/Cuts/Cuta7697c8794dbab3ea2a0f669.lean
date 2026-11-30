import Mathlib
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.FareyLatePrimeSquareLoss

-- child 1 zh: 左侧最小素因子不超过右侧时，主体计数至多占终筛体积的 157/4000。
-- child 1 en: In the orientation where the left least prime factor is at most the right one, the bulk count is at most 157/4000 of the terminal sieve volume.
-- child 2 zh: 右侧最小素因子严格小于左侧时，主体计数至多占终筛体积的 157/4000。
-- child 2 en: In the opposite orientation where the right least prime factor is strictly smaller, the bulk count is at most 157/4000 of the terminal sieve volume.

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cuta7697c8794dbab3ea2a0f669
    (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ¬(x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac) ∧ x17.minFac ≤ (x14 - x17).minFac}.card : ℝ) ≤ (157 / 4000 : ℝ) * x4 x14)
    (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ¬(x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac) ∧ ¬x17.minFac ≤ (x14 - x17).minFac}.card : ℝ) ≤ (157 / 4000 : ℝ) * x4 x14) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ¬(x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac)}.card : ℝ) ≤ (157 / 2000 : ℝ) * x4 x14) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 hx8 hx8lt hx9
  obtain ⟨N₁, hN₁⟩ := h₁ x8 x9 hx8 hx8lt hx9
  obtain ⟨N₂, hN₂⟩ := h₂ x8 x9 hx8 hx8lt hx9
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hEven
  have hleft := hN₁ n (le_trans (le_max_left N₁ N₂) hn) hEven
  have hright := hN₂ n (le_trans (le_max_right N₁ N₂) hn) hEven
  let S : Finset ℕ := {u ∈ x7 n x8 x9 |
    x6 n < (n - u).minFac ∧
      ¬(u.minFac = u / u.minFac ∨
        (n - u).minFac = (n - u) / (n - u).minFac)}
  let L : Finset ℕ := S.filter (fun u => u.minFac ≤ (n - u).minFac)
  let R : Finset ℕ := S.filter (fun u => ¬u.minFac ≤ (n - u).minFac)
  have hleft' : (L.card : ℝ) ≤ (157 / 4000 : ℝ) * x4 n := by
    dsimp only [L]
    dsimp only [S]
    rw [Finset.filter_filter]
    simpa only [x1, x2, x3, x4, x5, x6, x7, and_assoc] using hleft
  have hright' : (R.card : ℝ) ≤ (157 / 4000 : ℝ) * x4 n := by
    dsimp only [R]
    dsimp only [S]
    rw [Finset.filter_filter]
    simpa only [x1, x2, x3, x4, x5, x6, x7, and_assoc] using hright
  have hpart : S = L ∪ R := by
    exact (Finset.filter_union_filter_not_eq
      (p := fun u => u.minFac ≤ (n - u).minFac) S).symm
  have hdisj : Disjoint L R := by
    exact Finset.disjoint_filter_filter_not S _ _
  change (S.card : ℝ) ≤ (157 / 2000 : ℝ) * x4 n
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  push_cast
  linarith
