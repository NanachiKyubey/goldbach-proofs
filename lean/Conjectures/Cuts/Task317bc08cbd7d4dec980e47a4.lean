import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.FareyLatePrimeSquareLoss

/-!
# Cut `L-goldbach-cut-317bc08cbd7d4dec980e47a4`

Square diagonal terms of the late first-hit set on the route `farey-inverse-sieve`,
program `correlation`: for every admissible pair of exponents there is a size threshold
`x13` such that for every even `x14 >= x13` the number of hits `x17` of the late first-hit
set whose opposite side has least prime factor above `x14^(2/5)` and for which the hit side
or the opposite side is a prime square is at most `(1/1000) * V(x14)`.

Method.  Every counted `x17` is either of the form `p^2` or of the form `x14 - q^2` with
`2 <= p, q <= sqrt x14` (the equalities `m.minFac = m / m.minFac` say `m = m.minFac^2`,
because `m.minFac` divides `m` and both sides of the window are at least `2`).  Hence the
counted set injects into two images of `Icc 2 (sqrt x14)` and has at most `2 * sqrt x14`
elements.  On the other hand the terminal sieve volume `V(n)` has the polynomial floor
`c * n^(7/8)` for even `n >= 64` (`FareyBrun.terminal_floor_power` of the verified module
`Conjectures.Goldbach.FareyInitialSieveLower`), and `2 * n^(1/2) <= (1/1000) * c * n^(7/8)`
for all large `n`.  The exponent hypotheses `0 < x8 < 1/10` and `0 < x9` are not needed:
the bound holds for the whole late first-hit set.

Adapted from `Conjectures.Goldbach.FareyLatePrimeSquareLoss` (the square/complement
injection) and using the terminal floor of `Conjectures.Goldbach.FareyInitialSieveLower`.
-/

open scoped BigOperators
open Finset

namespace Conjectures.Cuts.Task317bc08cbd7d4dec980e47a4_aux

/-- Square and complement-of-square injection: an element of `S` whose least prime factor
equals its cofactor, or whose complement has that property, is a square `p^2` or a
complement `n - q^2` of a square with `2 <= p, q <= sqrt n`. -/
lemma subset_squares {n : ℕ} (hn : 6 ≤ n) (S : Finset ℕ)
    (hwin : ∀ u ∈ S, (n + 2) / 3 ≤ u ∧ u ≤ 2 * n / 3)
    (hsq : ∀ u ∈ S, u.minFac = u / u.minFac ∨
      (n - u).minFac = (n - u) / (n - u).minFac) :
    S ⊆ (Icc 2 n.sqrt).image (fun p => p ^ 2) ∪
      (Icc 2 n.sqrt).image (fun p => n - p ^ 2) := by
  intro u hu
  obtain ⟨hlo, hhi⟩ := hwin u hu
  have hu2 : 2 ≤ u := by omega
  have hnu2 : 2 ≤ n - u := by omega
  rcases hsq u hu with h | h
  · refine mem_union_left _ (mem_image.mpr ⟨u.minFac, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
    · have hd := Nat.div_mul_cancel (Nat.minFac_dvd u)
      rw [← h] at hd
      nlinarith
    · have hd := Nat.div_mul_cancel (Nat.minFac_dvd u)
      rw [← h] at hd
      have hun : u ≤ n := by omega
      have hle : u.minFac * u.minFac ≤ n := by omega
      exact Nat.le_sqrt.mpr hle
    · have hd := Nat.div_mul_cancel (Nat.minFac_dvd u)
      rw [← h] at hd
      rw [sq]
      omega
  · refine mem_union_right _ (mem_image.mpr ⟨(n - u).minFac, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
    · have hd := Nat.div_mul_cancel (Nat.minFac_dvd (n - u))
      rw [← h] at hd
      nlinarith
    · have hd := Nat.div_mul_cancel (Nat.minFac_dvd (n - u))
      rw [← h] at hd
      have hle : (n - u).minFac * (n - u).minFac ≤ n := by omega
      exact Nat.le_sqrt.mpr hle
    · have hd := Nat.div_mul_cancel (Nat.minFac_dvd (n - u))
      rw [← h] at hd
      have hq : (n - u).minFac * (n - u).minFac = n - u := hd
      have hsq' : (n - u).minFac ^ 2 = n - u := by rw [sq]; exact hq
      rw [hsq']
      omega

/-- The square diagonal set has at most `2 * sqrt n` elements. -/
lemma card_le_two_sqrt {n : ℕ} (hn : 6 ≤ n) (S : Finset ℕ)
    (hwin : ∀ u ∈ S, (n + 2) / 3 ≤ u ∧ u ≤ 2 * n / 3)
    (hsq : ∀ u ∈ S, u.minFac = u / u.minFac ∨
      (n - u).minFac = (n - u) / (n - u).minFac) :
    S.card ≤ 2 * n.sqrt := by
  have hsub := subset_squares hn S hwin hsq
  have hA : ((Icc 2 n.sqrt).image (fun p => p ^ 2)).card ≤ n.sqrt := by
    calc ((Icc 2 n.sqrt).image (fun p => p ^ 2)).card
        ≤ (Icc 2 n.sqrt).card := card_image_le
      _ = n.sqrt + 1 - 2 := by simp
      _ ≤ n.sqrt := by omega
  have hB : ((Icc 2 n.sqrt).image (fun p => n - p ^ 2)).card ≤ n.sqrt := by
    calc ((Icc 2 n.sqrt).image (fun p => n - p ^ 2)).card
        ≤ (Icc 2 n.sqrt).card := card_image_le
      _ = n.sqrt + 1 - 2 := by simp
      _ ≤ n.sqrt := by omega
  calc S.card ≤ ((Icc 2 n.sqrt).image (fun p => p ^ 2) ∪
        (Icc 2 n.sqrt).image (fun p => n - p ^ 2)).card := card_le_card hsub
    _ ≤ ((Icc 2 n.sqrt).image (fun p => p ^ 2)).card +
        ((Icc 2 n.sqrt).image (fun p => n - p ^ 2)).card := card_union_le _ _
    _ ≤ n.sqrt + n.sqrt := Nat.add_le_add hA hB
    _ = 2 * n.sqrt := by omega

/-- Real form of the square diagonal count. -/
lemma card_real_le {n : ℕ} (hn : 6 ≤ n) (S : Finset ℕ)
    (hwin : ∀ u ∈ S, (n + 2) / 3 ≤ u ∧ u ≤ 2 * n / 3)
    (hsq : ∀ u ∈ S, u.minFac = u / u.minFac ∨
      (n - u).minFac = (n - u) / (n - u).minFac) :
    (S.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h1 : (S.card : ℝ) ≤ 2 * (n.sqrt : ℝ) := by
    exact_mod_cast card_le_two_sqrt hn S hwin hsq
  have h2 : (n.sqrt : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.nat_sqrt_le_real_sqrt
  linarith

end Conjectures.Cuts.Task317bc08cbd7d4dec980e47a4_aux

theorem Conjectures.Cuts.Task317bc08cbd7d4dec980e47a4 :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ (x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac)}.card : ℝ) ≤ (1 / 1000 : ℝ) * x4 x14 := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 _ _ _
  obtain ⟨c, hc, hterm⟩ := FareyBrun.terminal_floor_power
  have hpow : (0 : ℝ) < 3 / 8 := by norm_num
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop hpow).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (2000 / c))
  refine ⟨max N 64, ?_⟩
  intro x14 hx13 hEven
  have hN14 : N ≤ x14 := le_trans (le_max_left _ _) hx13
  have h64 : 64 ≤ x14 := le_trans (le_max_right _ _) hx13
  have hn6 : 6 ≤ x14 := by omega
  have hxp : (0 : ℝ) < (x14 : ℝ) := by exact_mod_cast (by omega : 0 < x14)
  set S : Finset ℕ :=
    {x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧
      (x17.minFac = x17 / x17.minFac ∨
        (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac)}
  have hwin : ∀ u ∈ S, (x14 + 2) / 3 ≤ u ∧ u ≤ 2 * x14 / 3 := by
    intro u hu
    have hu7 : u ∈ x7 x14 x8 x9 := (mem_filter.mp hu).1
    have hu3 : u ∈ x3 x14 := (mem_filter.mp hu7).1
    have hu1 : u ∈ x1 x14 := (mem_filter.mp hu3).1
    exact mem_Icc.mp hu1
  have hsq : ∀ u ∈ S, u.minFac = u / u.minFac ∨
      (x14 - u).minFac = (x14 - u) / (x14 - u).minFac := by
    intro u hu
    exact ((mem_filter.mp hu).2).2
  have hcard := Conjectures.Cuts.Task317bc08cbd7d4dec980e47a4_aux.card_real_le
    hn6 S hwin hsq
  have hfloor := hterm x14 h64 hEven
  change c * (x14 : ℝ) ^ (7 / 8 : ℝ) ≤ x4 x14 at hfloor
  have hN' : 2000 / c ≤ (x14 : ℝ) ^ (3 / 8 : ℝ) := hN x14 hN14
  have hmul : 2000 ≤ (x14 : ℝ) ^ (3 / 8 : ℝ) * c := (div_le_iff₀ hc).mp hN'
  have hhalf : (0 : ℝ) ≤ (x14 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxp.le _
  have hsplit : (x14 : ℝ) ^ (3 / 8 : ℝ) * (x14 : ℝ) ^ (1 / 2 : ℝ) = (x14 : ℝ) ^ (7 / 8 : ℝ) := by
    rw [← Real.rpow_add hxp]
    norm_num
  have hkey : 2000 * (x14 : ℝ) ^ (1 / 2 : ℝ) ≤ c * (x14 : ℝ) ^ (7 / 8 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hmul hhalf
    have h2 : (x14 : ℝ) ^ (3 / 8 : ℝ) * c * (x14 : ℝ) ^ (1 / 2 : ℝ)
        = c * (x14 : ℝ) ^ (7 / 8 : ℝ) := by
      calc _ = c * ((x14 : ℝ) ^ (3 / 8 : ℝ) * (x14 : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hsplit]
    linarith
  have hgoal : (S.card : ℝ) ≤ (1 / 1000 : ℝ) * x4 x14 := by
    linarith
  exact hgoal
