import Mathlib
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.FareyLatePrimeSquareLoss

-- child 1 zh: 对充分大偶数，左素因子较大的双半素数对称配对至多占终筛体积的千分之一百八十九。
-- child 1 en: For large even n, symmetric semiprime pairs whose left least prime factor exceeds the n^(2/5) cutoff use at most 189/1000 of the terminal sieve volume.
-- child 2 zh: 对充分大偶数，右素因子较大的双半素数对称配对至多占终筛体积的千分之一百八十九。
-- child 2 en: For large even n, symmetric semiprime pairs whose right least prime factor exceeds the n^(2/5) cutoff use at most 189/1000 of the terminal sieve volume.

theorem Conjectures.Cuts.Cutfe28c3b67989b5cb2b40c991 (h1 : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ x2 x4.sqrt with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ x3 x5 | x5 - x6 ∈ x3 x5}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊Real.exp (Real.log (↑x6 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x6 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (2 / 5 : ℝ)⌋₊; ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → Even x9 → (↑{x12 ∈ x5 x9 | x12.minFac ≤ x6 x9 ∧ (x9 - x12).minFac ≤ x6 x9 ∧ x7 x9 < x12.minFac}.card : ℝ) ≤ (189 / 1000 : ℝ) * x4 x9) (h2 : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ x2 x4.sqrt with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ x3 x5 | x5 - x6 ∈ x3 x5}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊Real.exp (Real.log (↑x6 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x6 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (2 / 5 : ℝ)⌋₊; ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → Even x9 → (↑{x12 ∈ x5 x9 | x12.minFac ≤ x6 x9 ∧ (x9 - x12).minFac ≤ x6 x9 ∧ x7 x9 < (x9 - x12).minFac}.card : ℝ) ≤ (189 / 1000 : ℝ) * x4 x9) : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ x2 x4.sqrt with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ x3 x5 | x5 - x6 ∈ x3 x5}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊Real.exp (Real.log (↑x6 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x6 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (2 / 5 : ℝ)⌋₊; ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → Even x9 → (↑{x12 ∈ x5 x9 | x12.minFac ≤ x6 x9 ∧ (x9 - x12).minFac ≤ x6 x9 ∧ (x7 x9 < x12.minFac ∨ x7 x9 < (x9 - x12).minFac)}.card : ℝ) ≤ (189 / 500 : ℝ) * x4 x9) := by
  classical
  rcases h1 with ⟨N1, hN1⟩
  rcases h2 with ⟨N2, hN2⟩
  refine ⟨max N1 N2, ?_⟩
  intro n hn heven
  have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) hn
  have hL := hN1 n hn1 heven
  have hR := hN2 n hn2 heven
  -- Bring both premise conclusions to use the same local names as the goal.
  let U : Finset ℕ :=
    ((Finset.Icc ((n + 2) / 3) (2 * n / 3)).filter (fun u =>
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < u.minFac ∧ Nat.Prime u.minFac ∧ Nat.Prime (u / u.minFac))).filter
      (fun u => n - u ∈ ((Finset.Icc ((n + 2) / 3) (2 * n / 3)).filter (fun v =>
        ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < v.minFac ∧ Nat.Prime v.minFac ∧ Nat.Prime (v / v.minFac))))
  let c : ℝ := ((Finset.Icc ((n + 2) / 3) (2 * n / 3)).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
    ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime |>.filter (fun p => ¬ p ∣ n), ((1 : ℝ) - (2 : ℝ) / (p : ℝ))
  let b : ℕ := ⌊Real.exp (Real.log (n : ℝ) / 2 - 2 * Real.log (n : ℝ) ^ (2 / 3 : ℝ))⌋₊
  let a : ℕ := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
  let Lset : Finset ℕ := U.filter (fun u => u.minFac ≤ b ∧ (n - u).minFac ≤ b ∧ a < u.minFac)
  let Rset : Finset ℕ := U.filter (fun u => u.minFac ≤ b ∧ (n - u).minFac ≤ b ∧ a < (n - u).minFac)
  let Gset : Finset ℕ := U.filter (fun u => u.minFac ≤ b ∧ (n - u).minFac ≤ b ∧ (a < u.minFac ∨ a < (n - u).minFac))
  have hL' : (Lset.card : ℝ) ≤ (189 / 1000 : ℝ) * c := by
    simpa [Lset, U, c, b, a] using hL
  have hR' : (Rset.card : ℝ) ≤ (189 / 1000 : ℝ) * c := by
    simpa [Rset, U, c, b, a] using hR
  have hG : Gset = Lset ∪ Rset := by
    ext u
    simp only [Gset, Lset, Rset, Finset.mem_filter, Finset.mem_union]
    tauto
  have hcard : Gset.card ≤ Lset.card + Rset.card := by
    rw [hG]
    exact Finset.card_union_le Lset Rset
  have hsum : (Gset.card : ℝ) ≤ (Lset.card : ℝ) + (Rset.card : ℝ) := by
    exact_mod_cast hcard
  have hGoal : (Gset.card : ℝ) ≤ (189 / 500 : ℝ) * c := by
    calc
      (Gset.card : ℝ) ≤ (Lset.card : ℝ) + (Rset.card : ℝ) := hsum
      _ ≤ (189 / 1000 : ℝ) * c + (189 / 1000 : ℝ) * c := add_le_add hL' hR'
      _ = (189 / 500 : ℝ) * c := by ring
  simpa [Gset, U, c, b, a] using hGoal
