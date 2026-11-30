import Mathlib

/-!
Refutation of `L-goldbach-cut-21164bb6f88120504cbc660c`.

The statement claims: for every `x1 ≥ 4` with `4 ∣ x1` there is an exponent `x4 ≥ 1` with
`((2:ℕ)^x4)^2 = 4^x4 ≤ x1` such that the set of primes `p < x1+1` with `x1 - 2^x4 - p` prime and
the two balance inequalities is nonempty.

`x1 = 4` is a counterexample: the outer filter contains only `x4 = 1` (since `4^2 = 16 > 4`), and
then `x1 - 2^x4 - p = 2 - p` is `0` for every prime `p ∈ range 5`, so the inner finset is empty.
-/

theorem not_task21164bb6f88120504cbc660c :
    ¬ (∀ x1 ≥ (4 : ℕ), x1 % (4 : ℕ) = (0 : ℕ) →
        ∃ x4 ∈ {x5 ∈ Finset.Icc (1 : ℕ) x1 |
            (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x1},
          {x5 ∈ Finset.range (x1 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Nat.Prime (x1 - (2 : ℕ) ^ x4 - x5) ∧
            x5 + (x1 - (2 : ℕ) ^ x4 - x5) ≤ (3 : ℕ) * x5 ∧
            (3 : ℕ) * x5 ≤ (2 : ℕ) * (x5 + (x1 - (2 : ℕ) ^ x4 - x5))}.card ≠ (0 : ℕ)) := by
  intro h
  have h4 := h 4 (by decide) (by decide)
  rcases h4 with ⟨x4, hx4, hcard⟩
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx4
  have hx4_eq : x4 = 1 := by
    have hpow : ((2 : ℕ) ^ x4) ^ (2 : ℕ) ≤ 4 := hx4.2.2
    have hle : x4 ≤ 4 := hx4.1.2
    have h1 : 1 ≤ x4 := hx4.1.1
    interval_cases x4 <;> first | rfl | omega
  subst hx4_eq
  have h0 : {x5 ∈ Finset.range ((4 : ℕ) + (1 : ℕ)) |
      Nat.Prime x5 ∧ Nat.Prime ((4 : ℕ) - (2 : ℕ) ^ (1 : ℕ) - x5) ∧
      x5 + ((4 : ℕ) - (2 : ℕ) ^ (1 : ℕ) - x5) ≤ (3 : ℕ) * x5 ∧
      (3 : ℕ) * x5 ≤ (2 : ℕ) * (x5 + ((4 : ℕ) - (2 : ℕ) ^ (1 : ℕ) - x5))}.card = 0 := by
    decide
  exact hcard h0

theorem Conjectures.Cuts.Refutec840e0c98e011d1a92824f5d : ¬ (∀ x1 ≥ (4 : ℕ), x1 % (4 : ℕ) = (0 : ℕ) → ∃ x4 ∈ {x5 ∈ Finset.Icc (1 : ℕ) x1 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x1}, {x5 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x1 - (2 : ℕ) ^ x4 - x5) ∧ x5 + (x1 - (2 : ℕ) ^ x4 - x5) ≤ (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 ≤ (2 : ℕ) * (x5 + (x1 - (2 : ℕ) ^ x4 - x5))}.card ≠ (0 : ℕ)) := by
  first
  | exact not_task21164bb6f88120504cbc660c
