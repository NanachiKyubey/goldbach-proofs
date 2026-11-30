import Mathlib

-- child 1 zh: 对充分大的偶数 n，令 T = 2n⁶。在 2 到 T 内，满足 T-q 为素数且 10 minFac(q) > 9⌊√T⌋ 的 q 多于 ⌊T / ⌊log₂ T⌋²⌋ 个。
-- child 1 en: For every sufficiently large even n, set T = 2 n^6. More than T divided by the square of its integer binary logarithm, rounded down, integers q from 2 through T have prime complement and least prime factor above nine tenths of the integer square root of T.
-- child 2 zh: 对任意充分大的 T，2 到 T 内满足 10 minFac(q) > 9⌊√T⌋ 的合数 q 至多有 ⌊T / ⌊log₂ T⌋²⌋ 个。
-- child 2 en: For all sufficiently large T, the number of composite integers from 2 through T whose least prime factor exceeds nine tenths of the integer square root of T is at most T divided by the square of its integer binary logarithm, rounded down.

theorem Conjectures.Cuts.Cuta7d56a4586bf3bba4030b1ac
    (sifted : ∃ N : ℕ, ∀ n ≥ N, Even n →
      let T := 2 * n ^ 6
      T / (Nat.log 2 T) ^ 2 <
        ((Finset.Icc 2 T).filter (fun q =>
          9 * T.sqrt < 10 * q.minFac ∧ Nat.Prime (T - q))).card)
    (composites : ∃ M : ℕ, ∀ T ≥ M,
      ((Finset.Icc 2 T).filter (fun q =>
        9 * T.sqrt < 10 * q.minFac ∧ ¬ Nat.Prime q)).card ≤ T / (Nat.log 2 T) ^ 2) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → (8 : ℕ) < x2 → Even x2 → (0 : ℕ) < {x7 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x7)}.card) := by
  obtain ⟨N, hN⟩ := sifted
  obtain ⟨M, hM⟩ := composites
  refine ⟨max N M, ?_⟩
  intro n hn _ _ heven
  let T := 2 * n ^ 6
  have hlarge : M ≤ T := by
    have hMn := (le_max_right N M).trans hn
    have hpow := Nat.le_self_pow (by decide : 6 ≠ 0) n
    dsimp [T]
    omega
  change 0 < ((Finset.range (T + 1)).filter
    (fun q => Nat.Prime q ∧ Nat.Prime (T - q))).card
  by_contra hnone
  have incl : ((Finset.Icc 2 T).filter (fun q =>
      9 * T.sqrt < 10 * q.minFac ∧ Nat.Prime (T - q))) ⊆
      ((Finset.Icc 2 T).filter (fun q =>
      9 * T.sqrt < 10 * q.minFac ∧ ¬ Nat.Prime q)) := by
    intro q hq
    obtain ⟨hqI, hrough, hcomp⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hqI, hrough, ?_⟩
    intro hprime
    have hqR := Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hqI).2)
    exact hnone (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqR, hprime, hcomp⟩⟩)
  exact (not_lt_of_ge ((Finset.card_le_card incl).trans (hM T hlarge)))
    (hN n ((le_max_left N M).trans hn) heven)
