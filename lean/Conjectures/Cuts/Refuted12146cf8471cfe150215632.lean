import Mathlib

/-!
Refutation of L-quadratic-primes-cut-a020ae13034ef07420d1b6a5.

Take x1 = 1, x4 = 0, x5 = 1000001, x6 = 15875 (the hypotheses pin
x6 = ceil((4 x5^2 + 1)^(1/3)) = 15875), and x12 = Nat.nthRoot 5 (x5^2) = 251.

With x1 = 1 the claimed inequality
    card {n in Ioc (x5/2) x5 | 251 < minFac (4n^2+1)}
      <= card {n in Ioc (x5/2) x5 | 251 < minFac (4n^2+1) and 15875 < minFac (4n^2+1)}
forces the two sets to be equal (the second is a subset of the first), i.e. it claims
that every n in (x5/2, x5] whose 4n^2+1 has no prime factor <= 251 already has no
prime factor <= 15875.  This is false: n = 505768 has

    4 * 505768^2 + 1 = 1023205079297 = 257 * 3981342721,

and 257 is prime with 251 < 257 <= 15875, while no prime <= 251 divides the value
(checked by the finite computation below).  Hence minFac (4 * 505768^2 + 1) = 257,
so 505768 lies in the first set and not in the second.
-/

namespace RefuteA020ae13034ef07420d1b6a5

set_option maxRecDepth 200000 in
lemma no_small_dvd : ∀ p ∈ Finset.Icc (2 : ℕ) 251, ¬ (p ∣ 3981342721) := by decide

lemma minFac_gt : 251 < Nat.minFac (4 * (505768 : ℕ) ^ 2 + 1) := by
  have hN : 4 * (505768 : ℕ) ^ 2 + 1 = 257 * 3981342721 := by norm_num
  have hne : 4 * (505768 : ℕ) ^ 2 + 1 ≠ 1 := by norm_num
  have hp : Nat.Prime (Nat.minFac (4 * (505768 : ℕ) ^ 2 + 1)) := Nat.minFac_prime hne
  have hd : Nat.minFac (4 * (505768 : ℕ) ^ 2 + 1) ∣ 4 * (505768 : ℕ) ^ 2 + 1 :=
    Nat.minFac_dvd _
  rw [hN] at hd
  rcases hp.dvd_mul.mp hd with h1 | h2
  · have h257 : Nat.Prime 257 := by norm_num
    have hq : 257 = Nat.minFac (4 * (505768 : ℕ) ^ 2 + 1) :=
      (Nat.Prime.dvd_iff_eq h257 hp.ne_one).mp h1
    omega
  · by_contra hle
    have hle' : Nat.minFac (4 * (505768 : ℕ) ^ 2 + 1) ≤ 251 := by omega
    have hmem : Nat.minFac (4 * (505768 : ℕ) ^ 2 + 1) ∈ Finset.Icc (2 : ℕ) 251 :=
      Finset.mem_Icc.mpr ⟨hp.two_le, hle'⟩
    exact no_small_dvd _ hmem h2

lemma minFac_le : Nat.minFac (4 * (505768 : ℕ) ^ 2 + 1) ≤ 15875 := by
  have hN : 4 * (505768 : ℕ) ^ 2 + 1 = 257 * 3981342721 := by norm_num
  have hd : (257 : ℕ) ∣ 4 * (505768 : ℕ) ^ 2 + 1 := by rw [hN]; exact dvd_mul_right 257 3981342721
  have := Nat.minFac_le_of_dvd (n := 4 * (505768 : ℕ) ^ 2 + 1) (m := 257) (by norm_num) hd
  omega

end RefuteA020ae13034ef07420d1b6a5

theorem refutation :
    ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     x1 ≤ (1 : ℝ) →       ∀ (x4 x5 x6 : ℕ),         x4 ≤ x5 →           (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ) ≤ x6 ^ (3 : ℕ) →             (x6 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ) →               (1000000 : ℕ) < x5 →                 have x11 : ℕ → ℕ := fun (x11 : ℕ) => (4 : ℕ) * x11 ^ (2 : ℕ) + (1 : ℕ);                 have x12 : ℕ := Nat.nthRoot (5 : ℕ) (x5 ^ (2 : ℕ));                 have x13 : Finset ℕ := Finset.Ioc (x5 / (2 : ℕ)) x5;                 x1 * ↑{x14 ∈ x13 | x12 < (x11 x14).minFac}.card ≤ ↑{x14 ∈ x13 | x12 < (x11 x14).minFac ∧ x6 < (x11 x14).minFac}.card) := by
  intro h
  have H := h 1 one_pos (by norm_num) 0 1000001 15875 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  dsimp only at H
  rw [show Nat.nthRoot (5 : ℕ) (1000001 ^ 2) = 251 by decide,
      show (1000001 : ℕ) / 2 = 500000 by norm_num] at H
  set A : Finset ℕ := {x14 ∈ Finset.Ioc (500000 : ℕ) 1000001 |
    251 < (4 * x14 ^ 2 + 1).minFac}
  set B : Finset ℕ := {x14 ∈ Finset.Ioc (500000 : ℕ) 1000001 |
    251 < (4 * x14 ^ 2 + 1).minFac ∧ 15875 < (4 * x14 ^ 2 + 1).minFac}
  have hsub : B ⊆ A := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.1⟩
  have hA : (505768 : ℕ) ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    exact RefuteA020ae13034ef07420d1b6a5.minFac_gt
  have hB : (505768 : ℕ) ∉ B := by
    intro hn
    have h2 := (Finset.mem_filter.mp hn).2.2
    have hle := RefuteA020ae13034ef07420d1b6a5.minFac_le
    omega
  have hcard : B.card + 1 ≤ A.card := by
    rw [← Finset.card_insert_of_notMem hB]
    exact Finset.card_le_card (Finset.insert_subset hA hsub)
  have hlt : (B.card : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : B.card < A.card)
  have HH : (1 : ℝ) * (A.card : ℝ) ≤ (B.card : ℝ) := H
  linarith

open RefuteA020ae13034ef07420d1b6a5 in
theorem Conjectures.Cuts.Refuted12146cf8471cfe150215632 : ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     x1 ≤ (1 : ℝ) →       ∀ (x4 x5 x6 : ℕ),         x4 ≤ x5 →           (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ) ≤ x6 ^ (3 : ℕ) →             (x6 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ) →               (1000000 : ℕ) < x5 →                 have x11 : ℕ → ℕ := fun (x11 : ℕ) => (4 : ℕ) * x11 ^ (2 : ℕ) + (1 : ℕ);                 have x12 : ℕ := Nat.nthRoot (5 : ℕ) (x5 ^ (2 : ℕ));                 have x13 : Finset ℕ := Finset.Ioc (x5 / (2 : ℕ)) x5;                 x1 * ↑{x14 ∈ x13 | x12 < (x11 x14).minFac}.card ≤ ↑{x14 ∈ x13 | x12 < (x11 x14).minFac ∧ x6 < (x11 x14).minFac}.card) := by
  first
  | exact refutation
  | exact RefuteA020ae13034ef07420d1b6a5.minFac_le
  | exact RefuteA020ae13034ef07420d1b6a5.minFac_gt
  | exact RefuteA020ae13034ef07420d1b6a5.no_small_dvd
