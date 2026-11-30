import Mathlib

/-!
# Refutation of `L-goldbach-cut-d7002e7570802fa5415e243d`

The cut statement quantifies over EVERY function `x1 : ℕ → ℕ` and EVERY `x3 > 0`, with only
`2 * x6 ≤ x7` and `Even x7` as side conditions.  Witness: `x1 = fun _ => 0`, `x2 = 1`,
`x3 = 1 / 1000`, `x6 = 0`, `x7 = 2`.

* `Finset.Ico (2 / 2) (2 * 2) = {1, 2, 3}`; its even element `2` satisfies
  `(0 : ℝ) < 1 * 2 / (Real.log 2) ^ 2` because `Real.log 2 > 0`, so the counted finset is nonempty
  and its card is at least `1`.
* The right-hand side is `(1 / 1000) * 2 ^ (37 / 50) ≤ (1 / 1000) * 2 < 1`.

So `1 ≤ card ≤ rhs < 1`, a contradiction.  Mathlib only.
-/

theorem refute_cut :
    ¬ (∀ (x1 : ℕ → ℕ) (x2 x3 : ℝ), (0 : ℝ) < x2 → (0 : ℝ) < x3 → ∀ (x6 x7 : ℕ),
        (2 : ℕ) * x6 ≤ x7 → Even x7 →
        ↑{x10 ∈ Finset.Ico (x7 / (2 : ℕ)) ((2 : ℕ) * x7) |
            Even x10 ∧ ↑(x1 x10) < x2 * ↑x7 / Real.log ↑x7 ^ (2 : ℕ)}.card ≤
          x3 * ↑x7 ^ (37 / 50 : ℝ)) := by
  intro h
  have hx2 : (0 : ℝ) < 1 := by norm_num
  have hx3 : (0 : ℝ) < (1 : ℝ) / 1000 := by norm_num
  have hmain := h (fun _ => 0) 1 ((1 : ℝ) / 1000) hx2 hx3 0 2 (by omega) (by decide)
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hthr : ((0 : ℕ) : ℝ) < (1 : ℝ) * ((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ) ^ (2 : ℕ) := by
    have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
    have hp : (0 : ℝ) < Real.log ((2 : ℕ) : ℝ) ^ (2 : ℕ) := by positivity
    exact div_pos (by linarith) hp
  have hmem : (2 : ℕ) ∈ {x10 ∈ Finset.Ico ((2 : ℕ) / 2) ((2 : ℕ) * 2) |
      Even x10 ∧ ((fun _ => (0 : ℕ)) x10 : ℝ) <
        (1 : ℝ) * ((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ) ^ (2 : ℕ)} := by
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · simp [Finset.mem_Ico]
    · decide
    · simpa using hthr
  have hcard : 1 ≤ {x10 ∈ Finset.Ico ((2 : ℕ) / 2) ((2 : ℕ) * 2) |
      Even x10 ∧ ((fun _ => (0 : ℕ)) x10 : ℝ) <
        (1 : ℝ) * ((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ) ^ (2 : ℕ)}.card :=
    Finset.card_pos.mpr ⟨2, hmem⟩
  have hcardr : (1 : ℝ) ≤ (({x10 ∈ Finset.Ico ((2 : ℕ) / 2) ((2 : ℕ) * 2) |
      Even x10 ∧ ((fun _ => (0 : ℕ)) x10 : ℝ) <
        (1 : ℝ) * ((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ) ^ (2 : ℕ)}.card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hrpow : (2 : ℝ) ^ (37 / 50 : ℝ) ≤ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (37 / 50 : ℝ) ≤ 1)
    simpa using h1
  have hmain' : (({x10 ∈ Finset.Ico ((2 : ℕ) / 2) ((2 : ℕ) * 2) |
      Even x10 ∧ ((fun _ => (0 : ℕ)) x10 : ℝ) <
        (1 : ℝ) * ((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ) ^ (2 : ℕ)}.card : ℕ) : ℝ) ≤
      (1 : ℝ) / 1000 * (2 : ℝ) ^ (37 / 50 : ℝ) := hmain
  linarith

theorem Conjectures.Cuts.Refutedae58dccc1e60c9498e9c63c : ¬ (∀ (x1 : ℕ → ℕ) (x2 x3 : ℝ), (0 : ℝ) < x2 → (0 : ℝ) < x3 → ∀ (x6 x7 : ℕ), (2 : ℕ) * x6 ≤ x7 → Even x7 → ↑{x10 ∈ Finset.Ico (x7 / (2 : ℕ)) ((2 : ℕ) * x7) | Even x10 ∧ ↑(x1 x10) < x2 * ↑x7 / Real.log ↑x7 ^ (2 : ℕ)}.card ≤ x3 * ↑x7 ^ (37 / 50 : ℝ)) := by
  first
  | exact refute_cut
