import Mathlib

/-!
Refutation of `L-goldbach-cut-100fbeef6c6d745f52be2f4a`.

The statement bounds the positive part of the late first-hit excess on the Farey middle
third by `9/20` of the terminal sieve volume, for every even `x7` in `[64, 10^6)`.  It
fails at `x7 = 86`:

* `I = Icc 29 57`, `|I| = 29`, `φ(86) = 42`, `⌊86^(1/3)⌋₊ = 4`, `Nat.sqrt 86 = 9`,
  so only the primes `5` and `7` enter the sum.
* `V(86, 4) = 203/43`, `V(86, 5) = V(86, 6) = 609/215`, `V(86, 7) = V(86, 9) = 609/301`.
* The first-hit counts are `hit(86, 5) = 2` (from `u = 31, 55`, since `31 * 55 = 1705`)
  and `hit(86, 7) = 2` (from `u = 37, 49`, since `37 * 49 = 1813`).

Hence the left-hand side is at least `(2 - 406/215) + (2 - 174/215) = 56/43`, while the
right-hand side is `9/20 * 609/301 = 783/860`, and `56/43 > 783/860`.
-/

open scoped BigOperators
open Finset

namespace Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux

/-- `1705 = 5 * 11 * 31` has least prime factor `5`. -/
private lemma minFac_1705 : Nat.minFac 1705 = 5 := by
  have hle : Nat.minFac 1705 ≤ 5 := Nat.minFac_le_of_dvd (by decide) (by decide)
  have key : ∀ q, 2 ≤ q → q ∣ 1705 → 5 ≤ q := by
    intro q hq hd
    by_contra hlt
    have hq5 : q < 5 := lt_of_not_ge hlt
    interval_cases q <;> exact absurd hd (by decide)
  have hge : 5 ≤ Nat.minFac 1705 := by
    rcases (Nat.le_minFac' (m := 5) (n := 1705)).mpr key with h | h
    · norm_num at h
    · exact h
  omega

/-- `1813 = 7 * 7 * 37` has least prime factor `7`. -/
private lemma minFac_1813 : Nat.minFac 1813 = 7 := by
  have hle : Nat.minFac 1813 ≤ 7 := Nat.minFac_le_of_dvd (by decide) (by decide)
  have key : ∀ q, 2 ≤ q → q ∣ 1813 → 7 ≤ q := by
    intro q hq hd
    by_contra hlt
    have hq7 : q < 7 := lt_of_not_ge hlt
    interval_cases q <;> exact absurd hd (by decide)
  have hge : 7 ≤ Nat.minFac 1813 := by
    rcases (Nat.le_minFac' (m := 7) (n := 1813)).mpr key with h | h
    · norm_num at h
    · exact h
  omega

/-- The two window elements with `minFac (u * (86 - u)) = 5`. -/
private lemma mem_hit5 (u : ℕ) (hu : u = 31 ∨ u = 55) :
    u ∈ ({x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 5} : Finset ℕ) := by
  rcases hu with rfl | rfl
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · decide
    · have h : 31 * (86 - 31) = 1705 := by norm_num
      rw [h, minFac_1705]
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · decide
    · have h : 55 * (86 - 55) = 1705 := by norm_num
      rw [h, minFac_1705]

/-- The two window elements with `minFac (u * (86 - u)) = 7`. -/
private lemma mem_hit7 (u : ℕ) (hu : u = 37 ∨ u = 49) :
    u ∈ ({x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 7} : Finset ℕ) := by
  rcases hu with rfl | rfl
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · decide
    · have h : 37 * (86 - 37) = 1813 := by norm_num
      rw [h, minFac_1813]
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · decide
    · have h : 49 * (86 - 49) = 1813 := by norm_num
      rw [h, minFac_1813]

private lemma two_le_card_hit5 :
    2 ≤ ({x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 5} : Finset ℕ).card := by
  have hsub : ({31, 55} : Finset ℕ) ⊆
      {x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 5} := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    exact mem_hit5 x hx
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_pair (by norm_num)] at hc

private lemma two_le_card_hit7 :
    2 ≤ ({x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 7} : Finset ℕ).card := by
  have hsub : ({37, 49} : Finset ℕ) ⊆
      {x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 7} := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    exact mem_hit7 x hx
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_pair (by norm_num)] at hc

/-- `(a^3)^(1/3) = a` for positive `a`. -/
private lemma rpow_cube (a : ℕ) (ha : 0 < a) :
    ((a : ℝ) ^ 3) ^ (1 / 3 : ℝ) = (a : ℝ) := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]
  norm_num

end Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux

theorem Conjectures.Cuts.Refute100fbeef6c6d745f52be2f4a : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := Nat.sqrt; have x6 : ℕ → ℕ → ℕ := fun (x6 x7 : ℕ) => {x8 ∈ x1 x6 | x8.Coprime x6 ∧ (x8 * (x6 - x8)).minFac = x7}.card; ∀ (x7 : ℕ), (64 : ℕ) ≤ x7 → x7 < (1000000 : ℕ) → Even x7 → ∑ x11 ∈ x2 (x5 x7) with x4 x7 < x11, Max.max (0 : ℝ) ((↑(x6 x7 x11) : ℝ) - (x3 x7 (x11 - (1 : ℕ)) - x3 x7 x11)) ≤ (9 / 20 : ℝ) * x3 x7 (x5 x7)) := by
  intro h
  have h86 := h 86 (by norm_num) (by norm_num) (by decide)
  dsimp only [] at h86
  -- the concrete window, totient and cutoffs
  have hI : Finset.Icc ((86 + 2) / 3) ((2 : ℕ) * 86 / 3) = Finset.Icc 29 57 := by decide
  have hcard : (Finset.Icc 29 57).card = 29 := by decide
  have htot : Nat.totient 86 = 42 := by decide
  have hsq : Nat.sqrt 86 = 9 := by
    have h1 : 9 ≤ Nat.sqrt 86 := Nat.le_sqrt.mpr (by norm_num)
    have h2 : Nat.sqrt 86 < 10 := Nat.sqrt_lt.mpr (by norm_num)
    omega
  have hfl : ⌊((86 : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    have h4 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      have h64 : (64 : ℝ) = ((4 : ℕ) : ℝ) ^ 3 := by norm_num
      rw [h64]
      exact Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.rpow_cube 4 (by norm_num)
    have h5 : (125 : ℝ) ^ (1 / 3 : ℝ) = 5 := by
      have h125 : (125 : ℝ) = ((5 : ℕ) : ℝ) ^ 3 := by norm_num
      rw [h125]
      exact Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.rpow_cube 5 (by norm_num)
    constructor
    · rw [← h4]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    · have hlt : ((86 : ℕ) : ℝ) ^ (1 / 3 : ℝ) < (125 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      linarith [h5]
  -- the primes entering the sum
  have hS : Finset.filter (fun p => 4 < p) (Finset.filter Nat.Prime (Finset.Icc 2 9)) = {5, 7} := by
    decide
  -- the four volumes
  have hP4 : (Finset.filter Nat.Prime (Finset.Icc 2 4)).filter (fun p => ¬ p ∣ 86) = {3} := by decide
  have hP5 : (Finset.filter Nat.Prime (Finset.Icc 2 5)).filter (fun p => ¬ p ∣ 86) = {3, 5} := by decide
  have hP6 : (Finset.filter Nat.Prime (Finset.Icc 2 6)).filter (fun p => ¬ p ∣ 86) = {3, 5} := by decide
  have hP7 : (Finset.filter Nat.Prime (Finset.Icc 2 7)).filter (fun p => ¬ p ∣ 86) = {3, 5, 7} := by decide
  have hP9 : (Finset.filter Nat.Prime (Finset.Icc 2 9)).filter (fun p => ¬ p ∣ 86) = {3, 5, 7} := by decide
  have hV4 : (↑(Finset.Icc 29 57).card : ℝ) * (↑(Nat.totient 86) : ℝ) / ((86 : ℕ) : ℝ) *
      ∏ p ∈ (Finset.filter Nat.Prime (Finset.Icc 2 4)).filter (fun p => ¬ p ∣ 86),
        ((1 : ℝ) - 2 / (p : ℝ)) = 203 / 43 := by
    rw [hcard, htot, hP4, Finset.prod_singleton]; norm_num
  have hV5 : (↑(Finset.Icc 29 57).card : ℝ) * (↑(Nat.totient 86) : ℝ) / ((86 : ℕ) : ℝ) *
      ∏ p ∈ (Finset.filter Nat.Prime (Finset.Icc 2 5)).filter (fun p => ¬ p ∣ 86),
        ((1 : ℝ) - 2 / (p : ℝ)) = 609 / 215 := by
    rw [hcard, htot, hP5, Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  have hV6 : (↑(Finset.Icc 29 57).card : ℝ) * (↑(Nat.totient 86) : ℝ) / ((86 : ℕ) : ℝ) *
      ∏ p ∈ (Finset.filter Nat.Prime (Finset.Icc 2 6)).filter (fun p => ¬ p ∣ 86),
        ((1 : ℝ) - 2 / (p : ℝ)) = 609 / 215 := by
    rw [hcard, htot, hP6, Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  have hV7 : (↑(Finset.Icc 29 57).card : ℝ) * (↑(Nat.totient 86) : ℝ) / ((86 : ℕ) : ℝ) *
      ∏ p ∈ (Finset.filter Nat.Prime (Finset.Icc 2 7)).filter (fun p => ¬ p ∣ 86),
        ((1 : ℝ) - 2 / (p : ℝ)) = 609 / 301 := by
    rw [hcard, htot, hP7, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]; norm_num
  have hV9 : (↑(Finset.Icc 29 57).card : ℝ) * (↑(Nat.totient 86) : ℝ) / ((86 : ℕ) : ℝ) *
      ∏ p ∈ (Finset.filter Nat.Prime (Finset.Icc 2 9)).filter (fun p => ¬ p ∣ 86),
        ((1 : ℝ) - 2 / (p : ℝ)) = 609 / 301 := by
    rw [hcard, htot, hP9, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]; norm_num
  -- the first-hit counts at 5 and 7 are at least 2
  have hhit5 : (2 : ℝ) ≤
      (↑({x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 5}.card) : ℝ) := by
    exact_mod_cast Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.two_le_card_hit5
  have hhit7 : (2 : ℝ) ≤
      (↑({x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 7}.card) : ℝ) := by
    exact_mod_cast Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.two_le_card_hit7
  -- rewrite everything in the instance
  simp only [hI, hsq, hfl, hS] at h86
  rw [Finset.sum_pair (by norm_num)] at h86
  have h51 : (5 : ℕ) - 1 = 4 := by norm_num
  have h71 : (7 : ℕ) - 1 = 6 := by norm_num
  rw [h51, h71] at h86
  rw [hV4, hV5, hV6, hV7, hV9] at h86
  have hm5 := le_max_right (0 : ℝ)
    ((↑({x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 5}.card) : ℝ) -
      (203 / 43 - 609 / 215))
  have hm7 := le_max_right (0 : ℝ)
    ((↑({x8 ∈ Finset.Icc 29 57 | x8.Coprime 86 ∧ (x8 * (86 - x8)).minFac = 7}.card) : ℝ) -
      (609 / 215 - 609 / 301))
  linarith

open Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux in
theorem Conjectures.Cuts.Refutee18460a27520cbbc996ff1c7 : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := Nat.sqrt; have x6 : ℕ → ℕ → ℕ := fun (x6 x7 : ℕ) => {x8 ∈ x1 x6 | x8.Coprime x6 ∧ (x8 * (x6 - x8)).minFac = x7}.card; ∀ (x7 : ℕ), (64 : ℕ) ≤ x7 → x7 < (1000000 : ℕ) → Even x7 → ∑ x11 ∈ x2 (x5 x7) with x4 x7 < x11, Max.max (0 : ℝ) ((↑(x6 x7 x11) : ℝ) - (x3 x7 (x11 - (1 : ℕ)) - x3 x7 x11)) ≤ (9 / 20 : ℝ) * x3 x7 (x5 x7)) := by
  first
  | exact Conjectures.Cuts.Refute100fbeef6c6d745f52be2f4a
  | exact Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.rpow_cube
  | exact Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.two_le_card_hit7
  | exact Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.two_le_card_hit5
  | exact Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.mem_hit7
  | exact Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.mem_hit5
  | exact Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.minFac_1813
  | exact Conjectures.Cuts.Task100fbeef6c6d745f52be2f4a_refute_aux.minFac_1705
