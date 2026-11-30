import Mathlib

/-!
Cut of `L-joshi-abc-cut-3020e22b6d90429dccad4031`: square the ratio inside the logarithm and
isolate the doubling step.

The parent asks for a positive real constant `x1` such that every coprime pair `0 < x2`, `0 < x3`
with large sum, both members carrying large square divisors, satisfies the logarithmic-ratio bound
`log ((x2 + x3) / rad ^ (15/8)) ≤ x1`.

Two independent closed premises are isolated.

* `h₁` (squared-ratio form): the same family satisfies the equivalent bound
  `log (((x2 + x3) / rad ^ (15/8)) ^ 2) ≤ 2 * x1`, with the same positive constant.  This carries
  all the analytic content.
* `h₂` (logarithm of a real square): for a positive real `S`, the identity
  `log (S ^ 2) = 2 * log S` holds.  This is a purely algebraic step.

The bridge folds the square out of the logarithm and halves the right-hand side.
-/

-- child 1 zh: 平方比值形式：同一族互素对满足 log(((x2+x3)/rad^(15/8))²) ≤ 2·x1，常数 x1 为正。
-- child 1 en: Squared-ratio form: the same family of coprime pairs satisfies log(((x2+x3)/rad^(15/8))^2) ≤ 2*x1, with x1 positive.
-- child 2 zh: 实数平方的对数：对正实数 S，log(S²) = 2·log(S)。
-- child 2 en: Logarithm of a real square: for a positive real S, log(S^2) = 2*log(S).

theorem Conjectures.Cuts.Cut910bfbf34c0aff026ec502e2
    (h₁ : ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log (((↑(x2 + x3) : ℝ) / (↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) : ℝ) ^ (15 / 8 : ℝ)) ^ (2 : ℕ)) ≤ (2 : ℝ) * x1 ∧ (0 : ℝ) < x1)
    (h₂ : ∀ (S : ℝ), (0 : ℝ) < S → Real.log (S ^ (2 : ℕ)) = (2 : ℝ) * Real.log S) :
    (∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log (↑(x2 + x3) / ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) ^ (15 / 8 : ℝ)) ≤ x1 ∧ (0 : ℝ) < x1) := by
  obtain ⟨x1, hcore⟩ := h₁
  refine ⟨x1, fun x2 x3 h2 h3 hcop hx7 hx8 hbig => ?_⟩
  obtain ⟨hsq, hx1⟩ := hcore x2 x3 h2 h3 hcop hx7 hx8 hbig
  have hrad1 : (1 : ℕ) ≤ (x2 * x3 * (x2 + x3)).primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have hradpos : (0 : ℝ) < ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) := by
    exact_mod_cast (show 0 < (x2 * x3 * (x2 + x3)).primeFactors.prod id by omega)
  have hS : (0 : ℝ) < ((↑(x2 + x3) : ℝ) / (↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) : ℝ) ^ (15 / 8 : ℝ)) :=
    div_pos (by exact_mod_cast (show 0 < x2 + x3 by omega)) (Real.rpow_pos_of_pos hradpos _)
  rw [h₂ _ hS] at hsq
  exact ⟨by linarith, hx1⟩
