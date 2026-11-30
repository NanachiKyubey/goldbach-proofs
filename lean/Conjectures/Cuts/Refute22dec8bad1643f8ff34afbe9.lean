import Mathlib

/-!
Refutation of L-quadratic-primes-cut-cc2dc3e2a6d8fbfd4b049582.

Counterexample: `x1 = 1`, `x4 = 0`, `x5 = 4`, `x6 = 5`.

* `4 * 4^2 + 1 = 65 ≤ 125 = 5^3` and `(5-1)^3 = 64 < 65`, and `4 ≤ 1000000`.
* `x13 = Finset.Ioc (4/2) 4 = {3, 4}` and `x12 = Nat.nthRoot 5 16 = 1`.
* `x11 3 = 37` is prime, so `minFac = 37 > 5`; `x11 4 = 65 = 5 * 13`, so `minFac ≤ 5`.

Hence the left-hand set is `{3, 4}` (card 2) while the right-hand set is `{3}` (card 1),
and the claimed inequality reads `1 * 2 ≤ 1`, which is false.
-/

theorem refutation :
    ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     x1 ≤ (1 : ℝ) →       ∀ (x4 x5 x6 : ℕ),         x4 ≤ x5 →           (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ) ≤ x6 ^ (3 : ℕ) →             (x6 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ) →               x5 ≤ (1000000 : ℕ) →                 have x11 : ℕ → ℕ := fun (x11 : ℕ) => (4 : ℕ) * x11 ^ (2 : ℕ) + (1 : ℕ);                 have x12 : ℕ := Nat.nthRoot (5 : ℕ) (x5 ^ (2 : ℕ));                 have x13 : Finset ℕ := Finset.Ioc (x5 / (2 : ℕ)) x5;                 x1 * ↑{x14 ∈ x13 | x12 < (x11 x14).minFac}.card ≤ ↑{x14 ∈ x13 | x12 < (x11 x14).minFac ∧ x6 < (x11 x14).minFac}.card) := by
  intro h
  have hx := h 1 (by norm_num) (by norm_num) 0 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hx
  have h12 : Nat.nthRoot 5 ((4 : ℕ) ^ 2) = 1 := by decide
  have hIoc : Finset.Ioc ((4 : ℕ) / 2) 4 = ({3, 4} : Finset ℕ) := by decide
  have h3 : ((4 : ℕ) * (3 : ℕ) ^ 2 + 1).minFac = 37 :=
    Nat.Prime.minFac_eq (by norm_num)
  have h4 : ((4 : ℕ) * (4 : ℕ) ^ 2 + 1).minFac ≤ 5 :=
    Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  have h4' : 1 < ((4 : ℕ) * (4 : ℕ) ^ 2 + 1).minFac :=
    (Nat.minFac_prime (by norm_num)).two_le
  have hsetL : {x14 ∈ Finset.Ioc ((4 : ℕ) / 2) 4 |
      Nat.nthRoot 5 ((4 : ℕ) ^ 2) < ((4 : ℕ) * x14 ^ 2 + 1).minFac} = ({3, 4} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      have hx34 : x = 3 ∨ x = 4 := by omega
      rcases hx34 with h | h <;> simp [h]
    · rintro (rfl | rfl)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩; rw [h12, h3]; norm_num
      · refine ⟨⟨by omega, by omega⟩, ?_⟩; rw [h12]; omega
  have hsetR : {x14 ∈ Finset.Ioc ((4 : ℕ) / 2) 4 |
      Nat.nthRoot 5 ((4 : ℕ) ^ 2) < ((4 : ℕ) * x14 ^ 2 + 1).minFac ∧
        (5 : ℕ) < ((4 : ℕ) * x14 ^ 2 + 1).minFac} = ({3} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, hq⟩
      have hx34 : x = 3 ∨ x = 4 := by omega
      rcases hx34 with h | h
      · simp [h]
      · exfalso; rw [h] at hq; omega
    · rintro rfl
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · rw [h12, h3]; norm_num
      · rw [h3]; norm_num
  rw [hsetL, hsetR] at hx
  have hcardL : ({3, 4} : Finset ℕ).card = 2 := by decide
  have hcardR : ({3} : Finset ℕ).card = 1 := by decide
  rw [hcardL, hcardR] at hx
  norm_num at hx

theorem Conjectures.Cuts.Refute22dec8bad1643f8ff34afbe9 : ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     x1 ≤ (1 : ℝ) →       ∀ (x4 x5 x6 : ℕ),         x4 ≤ x5 →           (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ) ≤ x6 ^ (3 : ℕ) →             (x6 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ) →               x5 ≤ (1000000 : ℕ) →                 have x11 : ℕ → ℕ := fun (x11 : ℕ) => (4 : ℕ) * x11 ^ (2 : ℕ) + (1 : ℕ);                 have x12 : ℕ := Nat.nthRoot (5 : ℕ) (x5 ^ (2 : ℕ));                 have x13 : Finset ℕ := Finset.Ioc (x5 / (2 : ℕ)) x5;                 x1 * ↑{x14 ∈ x13 | x12 < (x11 x14).minFac}.card ≤ ↑{x14 ∈ x13 | x12 < (x11 x14).minFac ∧ x6 < (x11 x14).minFac}.card) := by
  first
  | exact refutation
