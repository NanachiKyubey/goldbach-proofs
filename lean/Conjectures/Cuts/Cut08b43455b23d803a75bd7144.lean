import Mathlib

-- child 1 zh: 在中央窗内，若两侧不互素且至少一侧的最小素因子超过五分之二次幂截点，这类整数最终至多有 n 的三分之二次幂个。
-- child 1 en: In the central window at most n to the two-thirds eventually have a common prime factor with their reflection and a least prime factor above the two-fifths cutoff on either side.
-- child 2 zh: 在原筛选范围内，只计互素的双半素数对，终筛体积的 189/500 预算还可留出 n 的三分之二次幂。
-- child 2 en: For coprime semiprime pairs satisfying the original cutoffs the count plus n to the two-thirds eventually fits within 189/500 of the terminal sieve volume.

theorem Conjectures.Cuts.Cut08b43455b23d803a75bd7144
    (hExceptional :
      let window (n : ℕ) := Finset.Icc ((n + 2) / 3) (2 * n / 3)
      let high (n : ℕ) := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        (((window n).filter (fun m => ¬ Nat.Coprime m (n - m) ∧
          (high n < m.minFac ∨ high n < (n - m).minFac))).card : ℝ) ≤
            (n : ℝ) ^ (2 / 3 : ℝ))
    (hPrimitive :
      let window (n : ℕ) := Finset.Icc ((n + 2) / 3) (2 * n / 3)
      let side (n : ℕ) := (window n).filter fun m =>
        ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < m.minFac ∧
        Nat.Prime m.minFac ∧ Nat.Prime (m / m.minFac)
      let volume (n : ℕ) := ((window n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
        ∏ p ∈ ((Finset.Icc 2 n.sqrt).filter Nat.Prime).filter (fun p => ¬ p ∣ n),
          (1 - 2 / (p : ℝ))
      let cap (n : ℕ) :=
        ⌊Real.exp (Real.log (n : ℝ) / 2 - 2 * Real.log (n : ℝ) ^ (2 / 3 : ℝ))⌋₊
      let high (n : ℕ) := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      let pairs (n : ℕ) := (side n).filter fun m => n - m ∈ side n
      let target (n : ℕ) := (pairs n).filter fun m =>
        m.minFac ≤ cap n ∧ (n - m).minFac ≤ cap n ∧
        (high n < m.minFac ∨ high n < (n - m).minFac)
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        (((target n).filter (fun m => Nat.Coprime m (n - m))).card : ℝ) +
            (n : ℝ) ^ (2 / 3 : ℝ) ≤ (189 / 500 : ℝ) * volume n) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ x2 x4.sqrt with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ x3 x5 | x5 - x6 ∈ x3 x5}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊Real.exp (Real.log (↑x6 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x6 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (2 / 5 : ℝ)⌋₊; ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → Even x9 → (↑{x12 ∈ x5 x9 | x12.minFac ≤ x6 x9 ∧ (x9 - x12).minFac ≤ x6 x9 ∧ (x7 x9 < x12.minFac ∨ x7 x9 < (x9 - x12).minFac)}.card : ℝ) ≤ (189 / 500 : ℝ) * x4 x9) := by
  obtain ⟨N₁, h₁⟩ := hExceptional
  obtain ⟨N₂, h₂⟩ := hPrimitive
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn heven
  let window := Finset.Icc ((n + 2) / 3) (2 * n / 3)
  let cap := ⌊Real.exp (Real.log (n : ℝ) / 2 - 2 * Real.log (n : ℝ) ^ (2 / 3 : ℝ))⌋₊
  let high := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
  let side := window.filter fun m =>
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < m.minFac ∧ Nat.Prime m.minFac ∧ Nat.Prime (m / m.minFac)
  let pairs := side.filter fun m => n - m ∈ side
  let target := pairs.filter fun m =>
    m.minFac ≤ cap ∧ (n - m).minFac ≤ cap ∧ (high < m.minFac ∨ high < (n - m).minFac)
  let cop := fun m : ℕ => Nat.Coprime m (n - m)
  let exceptional := window.filter fun m =>
    ¬ cop m ∧ (high < m.minFac ∨ high < (n - m).minFac)
  have cover : target.filter (fun m => ¬ cop m) ⊆ exceptional := by
    intro m hm
    obtain ⟨htarget, hcommon⟩ := Finset.mem_filter.mp hm
    obtain ⟨hpair, _, _, hhigh⟩ := Finset.mem_filter.mp htarget
    have hside : m ∈ side := (Finset.mem_filter.mp hpair).1
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hside).1, hcommon, hhigh⟩
  have hbad : ((target.filter (fun m => ¬ cop m)).card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card cover)).trans
      (h₁ n ((le_max_left N₁ N₂).trans hn) heven)
  have hsplit : ((target.filter cop).card : ℝ) +
      ((target.filter (fun m => ¬ cop m)).card : ℝ) = (target.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := target) cop
  calc
    (target.card : ℝ) = _ := hsplit.symm
    _ ≤ ((target.filter cop).card : ℝ) + (n : ℝ) ^ (2 / 3 : ℝ) := by
      linarith only [hbad]
    _ ≤ _ := h₂ n ((le_max_right N₁ N₂).trans hn) heven
