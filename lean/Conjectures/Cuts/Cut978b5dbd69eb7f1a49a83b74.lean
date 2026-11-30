import Mathlib
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.FareyLatePrimeSquareLoss

-- child 1 zh: 小最小素因子段：最小素因子不超过 100 的混合半素数计数不超过终筛体积的 1/25。
-- child 1 en: Small least-prime-factor range: the mixed semiprime count with least factor at most 100 is at most one twenty-fifth of the terminal sieve volume.
-- child 2 zh: 大最小素因子段：最小素因子大于 100 的混合半素数计数不超过终筛体积的 15/25。
-- child 2 en: Large least-prime-factor range: the mixed semiprime count with least factor above 100 is at most fifteen twenty-fifths of the terminal sieve volume.

theorem Conjectures.Cuts.Cut978b5dbd69eb7f1a49a83b74 : (h₁ : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9) ∧ x9.minFac ≤ 100}.card : ℝ) ≤ (1 / 25 : ℝ) * x4 x6)) → (h₂ : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9) ∧ 100 < x9.minFac}.card : ℝ) ≤ (15 / 25 : ℝ) * x4 x6)) → (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9)}.card : ℝ) ≤ (16 / 25 : ℝ) * x4 x6) := by
  intro h1 h2 x1 x2 x3 x4
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  refine ⟨max N1 N2, ?_⟩
  intro n hn he
  have h1n := h1 n (le_trans (le_max_left N1 N2) hn) he
  have h2n := h2 n (le_trans (le_max_right N1 N2) hn) he
  have hdisj : Disjoint {u ∈ x3 n | Nat.Prime (n - u) ∧ u.minFac ≤ 100}
      {u ∈ x3 n | Nat.Prime (n - u) ∧ 100 < u.minFac} := by
    rw [Finset.disjoint_left]
    intro u hu hv
    simp only [Finset.mem_filter] at hu hv
    omega
  have hpart : {u ∈ x3 n | Nat.Prime (n - u)}
      = {u ∈ x3 n | Nat.Prime (n - u) ∧ u.minFac ≤ 100}
        ∪ {u ∈ x3 n | Nat.Prime (n - u) ∧ 100 < u.minFac} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hp⟩
      by_cases h : u.minFac ≤ 100
      · exact Or.inl ⟨hx, hp, h⟩
      · exact Or.inr ⟨hx, hp, by omega⟩
    · rintro (⟨hx, hp, h⟩ | ⟨hx, hp, h⟩)
      · exact ⟨hx, hp⟩
      · exact ⟨hx, hp⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  push_cast
  linarith
