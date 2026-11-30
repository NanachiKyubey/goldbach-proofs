import Mathlib

/-!
Cut of `L-joshi-abc-cut-000deb7cb0761ceb9375482d`: pass to a logarithmic ratio and isolate the
splitting of that ratio.

The parent asks for a positive real constant `x1` such that every coprime pair `0 < x2`, `0 < x3`
with large sum, both members carrying a large square divisor, satisfies the logarithmic bound
`log (x2 + x3) ≤ (15/8) * log rad + x1`, where `rad` is the radical of `x2 * x3 * (x2 + x3)`.

Two independent closed premises are isolated.

* `h₁` (log-ratio form): the same family of pairs satisfies the equivalent bound
  `log ((x2 + x3) / rad ^ (15/8)) ≤ x1`, with the same positive constant.  This carries all the
  analytic content.
* `h₂` (splitting a logarithmic ratio): for a positive real `S`, a positive natural `R` and any
  real exponent `e`, the identity `log (S / R ^ e) = log S - e * log R` holds.  This is a purely
  algebraic step.

The bridge splits the ratio and rearranges the inequality.
-/

-- child 1 zh: 对数比值形式：同一族互素对满足 log((x2+x3) / rad^(15/8)) ≤ x1，常数 x1 为正。
-- child 1 en: Log-ratio form: the same family of coprime pairs satisfies log((x2+x3) / rad^(15/8)) ≤ x1, with x1 positive.
-- child 2 zh: 对数比值拆分：对正实数 S、正自然数 R 与任意实指数 e，log(S / R^e) = log S − e·log R。
-- child 2 en: Splitting a logarithmic ratio: for a positive real S, a positive natural R and any real e, log(S / R^e) = log S - e*log R.

theorem Conjectures.Cuts.Cut92fea4779bf9b13208a560dc
    (h₁ : ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log (((x2 + x3 : ℕ) : ℝ) / (↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) ^ (15 / 8 : ℝ))) ≤ x1 ∧ (0 : ℝ) < x1)
    (h₂ : ∀ (S : ℝ) (R : ℕ) (e : ℝ), (0 : ℝ) < S → (0 : ℕ) < R → Real.log (S / (↑R : ℝ) ^ e) = Real.log S - e * Real.log (↑R : ℝ)) :
    (∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1 ∧ (0 : ℝ) < x1) := by
  obtain ⟨x1, hcore⟩ := h₁
  refine ⟨x1, fun x2 x3 h2 h3 hcop hx7 hx8 hbig => ?_⟩
  have hrad1 : (1 : ℕ) ≤ (x2 * x3 * (x2 + x3)).primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have hradpos : (0 : ℕ) < (x2 * x3 * (x2 + x3)).primeFactors.prod id := by omega
  have hS : (0 : ℝ) < ((x2 + x3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < x2 + x3 by omega)
  obtain ⟨hratio, hx1⟩ := hcore x2 x3 h2 h3 hcop hx7 hx8 hbig
  rw [h₂ ((x2 + x3 : ℕ) : ℝ) ((x2 * x3 * (x2 + x3)).primeFactors.prod id) (15 / 8 : ℝ) hS hradpos] at hratio
  exact ⟨by linarith, hx1⟩
