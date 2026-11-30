import Mathlib

/-!
# Refutation of `L-goldbach-cut-5305802f00dc47691fc48e01`

The cut asks for a constant `x1 > 0` such that for every `x2 ≥ 10^6` the number of good
targets `x4` in the window, **restricted to `x4 ≤ x2 + 60`**, is at least
`1 + ⌊x1 (log x2)^2⌋`.

The restriction `x4 ≤ x2 + 60` together with `x4 ∈ Finset.Ioc x2 _` confines the counted set
to `Finset.Ioc x2 (x2 + 60)`, whose cardinality is `60`.  Hence the left-hand side of the
claimed inequality is at most `60` for every `x2`, while the required lower bound
`1 + ⌊x1 (log x2)^2⌋` is unbounded as `x2 → ∞` for any `x1 > 0`.  Choosing
`x2 = max 10^6 ⌈exp √(61 / x1)⌉₊` makes `x1 (log x2)^2 ≥ 61`, so the claim would give
`62 ≤ 60`.

No hypothesis of the statement is dropped: the refutation is a proof of the exact negation of
the formal statement, uniformly in the existential `x1`.
-/

namespace Refute5305802f00dc47691fc48e01

/-- The counted set has at most `60` elements, whatever the good-target condition is. -/
lemma card_le_sixty (x2 : ℕ) :
    {x4 ∈ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
        (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
          Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card} |
      x4 ≤ x2 + (60 : ℕ)}.card ≤ 60 := by
  have hsub :
      {x4 ∈ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card} |
        x4 ≤ x2 + (60 : ℕ)} ⊆ Finset.Ioc x2 (x2 + 60) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
    exact ⟨hx.1.1.1, hx.2⟩
  calc {x4 ∈ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card} |
        x4 ≤ x2 + (60 : ℕ)}.card
      ≤ (Finset.Ioc x2 (x2 + 60)).card := Finset.card_le_card hsub
    _ = 60 := by simp

/-- The formal statement of the cut is false. -/
theorem not_statement :
    ¬ (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 →
      (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤
        {x4 ∈ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card} |
          x4 ≤ x2 + (60 : ℕ)}.card) := by
  rintro ⟨x1, hx1, H⟩
  have hx1' : x1 ≠ 0 := ne_of_gt hx1
  set t : ℝ := Real.sqrt (61 / x1)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  let x2 : ℕ := max 1000000 ⌈Real.exp t⌉₊
  have hx2 : (1000000 : ℕ) ≤ x2 := le_max_left _ _
  have hexp : Real.exp t ≤ (x2 : ℝ) := by
    calc Real.exp t ≤ (⌈Real.exp t⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (x2 : ℝ) := by exact_mod_cast le_max_right 1000000 ⌈Real.exp t⌉₊
  have hlog : t ≤ Real.log (x2 : ℝ) := by
    rw [← Real.log_exp t]
    exact Real.log_le_log (Real.exp_pos t) hexp
  have hlog0 : 0 ≤ Real.log (x2 : ℝ) := ht.trans hlog
  have hsq : t ^ 2 ≤ Real.log (x2 : ℝ) ^ 2 := by nlinarith
  have ht2 : t ^ 2 = 61 / x1 := by
    dsimp [t]
    exact Real.sq_sqrt (by positivity)
  have hkey : (61 : ℝ) ≤ x1 * Real.log (x2 : ℝ) ^ 2 := by
    have h1 : x1 * (61 / x1) ≤ x1 * Real.log (x2 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hx1.le
    have h2 : x1 * (61 / x1) = 61 := by field_simp
    linarith
  have hfloor : (61 : ℕ) ≤ ⌊x1 * Real.log (x2 : ℝ) ^ 2⌋₊ :=
    Nat.le_floor (by exact_mod_cast hkey)
  have hH := H x2 hx2
  have hcard := card_le_sixty x2
  omega

end Refute5305802f00dc47691fc48e01

open Refute5305802f00dc47691fc48e01 in
theorem Conjectures.Cuts.Refutecbf5150c120a6e665c1f7a0d : ¬ (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card} | x4 ≤ x2 + (60 : ℕ)}.card) := by
  first
  | exact Refute5305802f00dc47691fc48e01.not_statement
  | exact Refute5305802f00dc47691fc48e01.card_le_sixty
