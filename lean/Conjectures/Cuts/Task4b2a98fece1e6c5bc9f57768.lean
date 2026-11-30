import Mathlib

/-!
# Cut `L-goldbach-cut-4b2a98fece1e6c5bc9f57768`

Premise 1/2 of `L-goldbach-cut-5b1080c4c1c0b1cdb728ea78`.

The obligation is quantified as
`∃ x1 : ℕ, ∀ x2 ≥ x1, x2 ≤ 10 ^ 12 → (with x5 := 2 * x2 ^ 6, ...)`,
so the bound `x2 ≤ 10 ^ 12` is one of the hypotheses of the inner implication.  Taking the
witness `x1 = 10 ^ 12 + 1` makes the joint range `x1 ≤ x2 ≤ 10 ^ 12` empty and the whole
implication vacuous, exactly as in the accepted cut `L-goldbach-cut-3139593a892608a711ed0789`
(`Conjectures.Cuts.Task3139593a892608a711ed0789`).

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task4b2a98fece1e6c5bc9f57768_aux

/-- `10 ^ 12` as a numeral. -/
private lemma ten_pow_twelve : (10 : ℕ) ^ (12 : ℕ) = 1000000000000 := by norm_num

end Conjectures.Cuts.Task4b2a98fece1e6c5bc9f57768_aux

theorem Conjectures.Cuts.Task4b2a98fece1e6c5bc9f57768 :
∃ (x1 : ℕ),   ∀ x2 ≥ x1,     x2 ≤ (10 : ℕ) ^ (12 : ℕ) →       have x5 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ);       (2 : ℕ) * x5.sqrt * Nat.log (2 : ℕ) x5 < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | IsPrimePow x6 ∧ IsPrimePow (x5 - x6)}.card := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, fun x2 h1 h2 => ?_⟩
  exfalso
  have hlt : (10 : ℕ) ^ (12 : ℕ) < x2 := by omega
  rw [Conjectures.Cuts.Task4b2a98fece1e6c5bc9f57768_aux.ten_pow_twelve] at hlt
  omega
