import MellinRichWindows
import MellinZetaStrip

/-!
# Goldbach numbers in every interval `(x, x + C (log x)²]`

Under `DirichletLZerosOnLine` (the Riemann hypothesis for Dirichlet L-functions; only its
`ζ`-case is used) there are constants `C > 0` and `x₀` such that every interval
`(x, x + C (log x)²]` with `x ≥ x₀` contains an even sum of two primes.  This is the classical
short-interval theorem of Kátai (1967) and Montgomery–Vaughan (1975); the exponent `2` of the
logarithm is the exponent in Selberg's mean-square bound for primes in short intervals.

The analytic content is the kernel-checked stage theorem
`GoldbachBridge.GRHTransfer.mellin_log_square_prime_pair_mean` (stage file
`MellinRichWindows.lean`, a Fejér-kernel proof of Selberg's sharp mean square for
`ψ(y+δy) - ψ(y) - δy` followed by the Montgomery–Vaughan pairing of the centres `y` and `x - y`).
It takes `MellinZetaStrip` (the zeros of `ζ` in the open strip lie on the line `Re s = 1/2`),
which the stage derives from `DirichletLZerosOnLine` by `mellin_strip_from_dirichlet`.

This module only wraps that theorem: it fixes the window length
`h_x = ⌈A (1 + log 4x)²⌉₊`, extracts one target `Y ∈ (x, x + h_x]` with a central prime pair,
checks that `Y` is even and that `h_x ≤ (9A + 1) (log x)²`.
-/

namespace Goldbach

open Finset Filter GoldbachBridge.GRHTransfer
open scoped Classical

/-- `1 + log 4x ≤ 3 log x` for `x ≥ 4`, because `log 4 ≥ 1`. -/
private theorem one_add_log_four_mul_le {x : ℝ} (hx : 4 ≤ x) :
    1 + Real.log (4 * x) ≤ 3 * Real.log x := by
  have h4 : (1 : ℝ) ≤ Real.log 4 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hlx : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < x).ne']
  linarith

/-- `(1 + log 4x)² ≤ 9 (log x)²` for `x ≥ 4`. -/
private theorem one_add_log_four_sq_le {x : ℝ} (hx : 4 ≤ x) :
    (1 + Real.log (4 * x)) ^ 2 ≤ 9 * Real.log x ^ 2 := by
  have h0 : 0 ≤ 1 + Real.log (4 * x) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * x by linarith)
    linarith
  calc (1 + Real.log (4 * x)) ^ 2 ≤ (3 * Real.log x) ^ 2 :=
        pow_le_pow_left₀ h0 (one_add_log_four_mul_le hx) 2
    _ = 9 * Real.log x ^ 2 := by ring

/-- `A (1 + log 4x)² ≤ x` for all large natural `x` (polylogarithms are `o(x)`). -/
private theorem eventually_mul_log_sq_le (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℕ in atTop, A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (x : ℝ) := by
  have hlo : ∀ᶠ y : ℝ in atTop, ‖Real.log y ^ 2‖ ≤ (1 / (9 * A)) * ‖y‖ :=
    Real.isLittleO_pow_log_id_atTop.def (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo, eventually_ge_atTop 4]
    with x hx h4
  have hx4 : (4 : ℝ) ≤ x := by exact_mod_cast h4
  have e1 : ‖Real.log (x : ℝ) ^ 2‖ = Real.log (x : ℝ) ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
  have e2 : ‖(x : ℝ)‖ = (x : ℝ) := Real.norm_of_nonneg (Nat.cast_nonneg x)
  rw [e1, e2] at hx
  calc A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ A * (9 * Real.log (x : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (one_add_log_four_sq_le hx4) hA.le
    _ = (9 * A) * Real.log (x : ℝ) ^ 2 := by ring
    _ ≤ (9 * A) * ((1 / (9 * A)) * (x : ℝ)) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = x := by field_simp

/-- **Goldbach numbers in every interval of length `C log² x`** (Kátai; Montgomery–Vaughan),
from the Riemann hypothesis for Dirichlet `L`-functions.  The proof is the stage theorem
`mellin_log_square_prime_pair_mean` together with `mellin_strip_from_dirichlet`. -/
theorem goldbach_short_interval_log_square (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
      ∃ n : ℕ, x < n ∧ (n : ℝ) ≤ x + C * Real.log x ^ 2 ∧ Even n ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨A, hA, hev⟩ := mellin_log_square_prime_pair_mean (mellin_strip_from_dirichlet H)
  have hA0 : 0 < A := by linarith
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (hev.and ((eventually_mul_log_sq_le A hA0).and (eventually_ge_atTop 8)))
  refine ⟨9 * A + 1, x₀, by linarith, fun x hx => ?_⟩
  obtain ⟨hmean, hsmall, h8⟩ := hx₀ x hx
  have hx8 : (8 : ℝ) ≤ x := by exact_mod_cast h8
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog1 : 1 ≤ Real.log (x : ℝ) := by
    have h4 : (1 : ℝ) ≤ Real.log 4 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr (Real.exp_one_lt_d9.le.trans (by norm_num))
    exact h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog4 : 0 ≤ Real.log (4 * (x : ℝ)) := Real.log_nonneg (by linarith)
  have hAL : 0 < A * (1 + Real.log (4 * (x : ℝ))) ^ 2 :=
    mul_pos hA0 (pow_pos (by linarith) 2)
  -- the window length `h_x = ⌈A (1 + log 4x)²⌉₊`
  obtain ⟨Hx, hHx⟩ : ∃ Hx : ℕ, Hx = ⌈A * (1 + Real.log (4 * (x : ℝ))) ^ 2⌉₊ := ⟨_, rfl⟩
  have hHx1 : A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (Hx : ℝ) := by
    rw [hHx]; exact Nat.le_ceil _
  have hHx2 : Hx ≤ x := by
    rw [hHx]; exact Nat.ceil_le.mpr hsmall
  have hHx3 : (Hx : ℝ) < A * (1 + Real.log (4 * (x : ℝ))) ^ 2 + 1 := by
    rw [hHx]; exact Nat.ceil_lt_add_one hAL.le
  have hHxpos : (0 : ℝ) < Hx := hAL.trans_le hHx1
  have hlow := hmean Hx hHx1 hHx2
  have hpos : 0 < mellinPairMeanConstant * (x : ℝ) * Hx / Real.log (x : ℝ) ^ 2 :=
    div_pos (mul_pos (mul_pos mellin_pair_mean_constant_pos hxpos) hHxpos)
      (pow_pos (by linarith) 2)
  -- a positive sum of nonnegative counts has a positive term
  have hex : ∃ Y ∈ Ioc x (x + Hx), 0 < ((mellinCentralGoldbachPairs x Y).card : ℝ) := by
    by_contra hno
    have hle : ∑ Y ∈ Ioc x (x + Hx), ((mellinCentralGoldbachPairs x Y).card : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun Y hY => not_lt.mp fun h => hno ⟨Y, hY, h⟩
    exact lt_irrefl _ (hpos.trans_le (hlow.trans hle))
  obtain ⟨Y, hYmem, hYpos⟩ := hex
  obtain ⟨hxY, hYle⟩ := Finset.mem_Ioc.mp hYmem
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hYpos)
  obtain ⟨hpp, hqp, hplo, hphi, hsum⟩ := mellin_central_pair_spec hxY.le hp
  -- both summands exceed 2, hence are odd, hence `Y` is even
  have hYeven : Even Y := by
    have hxYR : (x : ℝ) < Y := by exact_mod_cast hxY
    have hp2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith)
    have hpY : p ≤ Y := by omega
    have hq2 : 2 < Y - p := by
      have h : (2 : ℝ) < ((Y - p : ℕ) : ℝ) := by
        rw [Nat.cast_sub hpY]; linarith
      exact_mod_cast h
    rw [← hsum]
    exact (hpp.odd_of_ne_two hp2.ne').add_odd (hqp.odd_of_ne_two hq2.ne')
  refine ⟨Y, hxY, ?_, hYeven, p, Y - p, hpp, hqp, hsum⟩
  -- `Y ≤ x + h_x ≤ x + (9A + 1) log² x`
  have hYR : (Y : ℝ) ≤ x + Hx := by exact_mod_cast hYle
  have hsq := one_add_log_four_sq_le (show (4 : ℝ) ≤ x by linarith)
  have hAL9 : A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ A * (9 * Real.log (x : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hsq hA0.le
  have hlogsq : 1 ≤ Real.log (x : ℝ) ^ 2 := one_le_pow₀ hlog1
  calc (Y : ℝ) ≤ x + Hx := hYR
    _ ≤ x + (A * (1 + Real.log (4 * (x : ℝ))) ^ 2 + 1) := by linarith
    _ ≤ x + (A * (9 * Real.log (x : ℝ) ^ 2) + Real.log (x : ℝ) ^ 2) := by linarith
    _ = x + (9 * A + 1) * Real.log (x : ℝ) ^ 2 := by ring

/-- **Counting form.**  For `x ≥ x₀` and every window length `h` with `A (1 + log 4x)² ≤ h ≤ x`,
the number of pairs `(n, p)` with `n ∈ (x, x + h]`, `p` a prime in `(x/4, x/2]` and `n - p` prime
(`mellinCentralGoldbachPairs x n`, see `mellin_central_pair_spec`) is at least `c x h / log² x`.
This is the stage theorem `mellin_log_square_prime_pair_mean` with the explicit constant
`c = mellinPairMeanConstant` and the hypothesis discharged by `mellin_strip_from_dirichlet`. -/
theorem goldbach_short_interval_count (H : DirichletLZerosOnLine) :
    ∃ (A c : ℝ) (x₀ : ℕ), 1 ≤ A ∧ 0 < c ∧ ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ,
      A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (h : ℝ) → h ≤ x →
      c * (x : ℝ) * h / Real.log (x : ℝ) ^ 2 ≤
        ∑ n ∈ Ioc x (x + h), ((mellinCentralGoldbachPairs x n).card : ℝ) := by
  obtain ⟨A, hA, hev⟩ := mellin_log_square_prime_pair_mean (mellin_strip_from_dirichlet H)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  exact ⟨A, mellinPairMeanConstant, x₀, hA, mellin_pair_mean_constant_pos, hx₀⟩

/-- **Positive-proportion form.**  There are `A ≥ 1`, `κ > 0` and `x₀` such that for `x ≥ x₀` and
every `h` with `A (1 + log 4x)² ≤ h ≤ x`, at least `κ h` of the integers in `(x, x + h]` are even
sums of two primes.  This is `mellin_resilient_log_square_windows` (no deletions, `F₁ = F₂ = ∅`)
with the hypothesis discharged by `mellin_strip_from_dirichlet`. -/
theorem goldbach_short_interval_positive_proportion (H : DirichletLZerosOnLine) :
    ∃ (A κ : ℝ) (x₀ : ℕ), 1 ≤ A ∧ 0 < κ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ,
      A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (h : ℝ) → h ≤ x →
      κ * h ≤ (((Ioc x (x + h)).filter fun n =>
        Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n).card : ℝ) := by
  obtain ⟨A, d, κ, b, hA, hd, hκ, hb, hev⟩ :=
    mellin_resilient_log_square_windows (mellin_strip_from_dirichlet H)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 8))
  refine ⟨A, κ, x₀, hA, hκ, fun x hx h hAh hhx => ?_⟩
  obtain ⟨hev', h8⟩ := hx₀ x hx
  have hx8 : (8 : ℝ) ≤ x := by exact_mod_cast h8
  have hlog2 : 0 ≤ Real.log (2 * (x : ℝ)) := Real.log_nonneg (by linarith)
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hF : (((∅ : Finset ℕ).card : ℕ) : ℝ) ≤ d * (x : ℝ) / Real.log (2 * (x : ℝ)) := by
    rw [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg hd.le (Nat.cast_nonneg x)) hlog2
  have key := hev' h hAh hhx ∅ ∅ hF hF
  refine key.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro Y hY
  obtain ⟨hxY, hYh, hYe, hK⟩ := mellin_mem_surviving_targets.mp hY
  have hKpos : 0 < b * (x : ℝ) / Real.log (x : ℝ) ^ 2 :=
    div_pos (mul_pos hb (by linarith)) (pow_pos hlogx 2)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (hKpos.trans_le hK))
  obtain ⟨hp₁, -, -⟩ := mellin_mem_surviving_pairs.mp hp
  obtain ⟨hpp, hqp, -, -, hsum⟩ := mellin_central_pair_spec hxY.le hp₁
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxY, hYh⟩, hYe, p, Y - p, hpp, hqp, hsum⟩

end Goldbach
