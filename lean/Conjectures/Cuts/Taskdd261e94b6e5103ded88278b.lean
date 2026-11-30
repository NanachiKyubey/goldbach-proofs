import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WeightedTorusJets.Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem prime_log_div_bounded_error :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p - log x| ≤ C := by
  refine ⟨log 4 + 6 + E₁, by positivity [E₁.nonneg], fun x hx => ?_⟩
  rw [Nat.primesLE_eq_filter_Ioc_zero]
  change |E₁p x| ≤ log 4 + 6 + E₁
  have hlog : 0 ≤ log 4 := by positivity
  exact abs_le.mpr
    ⟨by linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx],
     by linarith [E₁Λ.le hx, E₁p.le_E₁Λ x, E₁.nonneg]⟩

end WeightedTorusJets.Mertens
namespace ErdosStraus.PrimeEstimates.Mertens

open Finset Real

/-- The set of primes `p ≤ x`. -/
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime

@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]

/-- The sum `∑_{p ≤ x} 1/p`. -/
noncomputable def primeReciprocalSum (x : ℕ) : ℝ :=
  (primesUpTo x).sum fun p => 1 / (p : ℝ)

end ErdosStraus.PrimeEstimates.Mertens
namespace ErdosStraus.PrimeEstimates
open Finset

theorem sum_Ioc_eq_prefix_sub (c : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (∑ j ∈ Ioc m n, c j) =
      (∑ j ∈ Icc 0 n, c j) - (∑ j ∈ Icc 0 m, c j) := by
  have hsplit : (∑ j ∈ Icc 0 n, c j) =
      (∑ j ∈ Icc 0 m, c j) + (∑ j ∈ Ioc m n, c j) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (f := c) (Nat.zero_le n),
      ← Finset.add_sum_Ioc_eq_sum_Icc (f := c) (Nat.zero_le m),
      ← Finset.sum_Ioc_consecutive c (Nat.zero_le m) hmn]
    ring
  linarith
end ErdosStraus.PrimeEstimates
namespace ErdosStraus.PrimeEstimates.Mertens

open Filter MeasureTheory Real Set
open scoped Topology

theorem hasDerivAt_neg_inv_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => -(log t)⁻¹) (x⁻¹ / (log x) ^ 2) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : log x ≠ 0 := (log_pos hx).ne'
  refine ((Real.hasDerivAt_log hx0).inv hl0).neg.congr_deriv ?_
  simp [div_eq_mul_inv]

theorem inv_log_tendsto_zero :
    Tendsto (fun t : ℝ => -(log t)⁻¹) atTop (𝓝 0) := by
  simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg

theorem integrableOn_inv_div_log_sq_Ioi {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t : ℝ => t⁻¹ / (log t) ^ 2) (Ioi x) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ => -(log t)⁻¹)
    (l := 0) (fun t ht => hasDerivAt_neg_inv_log (hx.trans_le ht))
    (fun t ht => div_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hx.trans ht)).le)
      (sq_nonneg _)) inv_log_tendsto_zero

theorem integral_inv_div_log_sq_Ioi {x : ℝ} (hx : 1 < x) :
    (∫ t in Ioi x, t⁻¹ / (log t) ^ 2) = 1 / log x := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun t : ℝ => -(log t)⁻¹)
    (l := 0) (fun t ht => hasDerivAt_neg_inv_log (hx.trans_le ht))
    (fun t ht => div_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hx.trans ht)).le)
      (sq_nonneg _)) inv_log_tendsto_zero
  simpa using h

theorem integral_interval_sub_Ioi {f : ℝ → ℝ} {a x : ℝ}
    (hf : IntegrableOn f (Ioi a)) (hx : a ≤ x) :
    (∫ t in a..x, f t) - (∫ t in Ioi a, f t) = -(∫ t in Ioi x, f t) := by
  have hdisj : Disjoint (Ioc a x) (Ioi x) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_lt_of_ge ht.2) ht'
  have h := setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hx))
  rw [Ioc_union_Ioi_eq_Ioi hx] at h
  rw [intervalIntegral.integral_of_le hx]
  linarith

end ErdosStraus.PrimeEstimates.Mertens
namespace ErdosStraus.PrimeEstimates.Mertens

open Finset Real
open scoped BigOperators
theorem mertensFirst :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primesUpTo ⌊x⌋₊, log p / p) - log x| ≤ C := by
  obtain ⟨C,hC,hh⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  refine ⟨C,hC, fun x hx => ?_⟩
  have heq : primesUpTo ⌊x⌋₊ = Nat.primesLE ⌊x⌋₊ := by
    ext q
    simp [Nat.mem_primesLE, and_comm]
  rw [heq]
  exact hh x (by linarith)
/-- `B₁(x) = ∑_{p ≤ x} log p / p`. -/
noncomputable def primeLogReciprocal (x : ℝ) : ℝ := ∑ p ∈ primesUpTo ⌊x⌋₊, log p / p

/-- The remainder `R(x) = B₁(x) - log x` in Mertens' first theorem. -/
noncomputable def mertensRemainder (x : ℝ) : ℝ := primeLogReciprocal x - log x

/-- `R(x) = B₁(x) - log x` is bounded on `[2, ∞)`. -/
theorem mertensRemainder_bound :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |mertensRemainder x| ≤ C :=
  mertensFirst

/-- Express `B₁(x)` as a sum over primes up to the given bound. -/
theorem primeLogReciprocal_eq_sum_Icc (x : ℝ) :
    primeLogReciprocal x =
      ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then log (n : ℝ) / n else 0 := by
  rw [primeLogReciprocal, primesUpTo, sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_range, mem_Icc]
  omega

theorem measurable_primeLogReciprocal : Measurable primeLogReciprocal :=
  (measurable_of_countable
    (fun N : ℕ => ∑ p ∈ primesUpTo N, log (p : ℝ) / p)).comp Nat.measurable_floor

theorem measurable_mertensRemainder : Measurable mertensRemainder :=
  measurable_primeLogReciprocal.sub measurable_log

end ErdosStraus.PrimeEstimates.Mertens

/-! ## Mertens' second theorem

Abel summation against `B₁` gives
`∑_{p ≤ x} 1/p = B₁(x)/log x + ∫_2^x B₁(t)/(t (log t)²) dt`.
Writing `B₁(t) = log t + R(t)` with `R` bounded, the error integral converges
with tail `O(1/log x)`, so `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`.
-/

namespace ErdosStraus.PrimeEstimates.Mertens

open Filter Finset MeasureTheory Real
open scoped BigOperators

/-- A function dominated by `C / (t (log t)²)` has tail integral at most `C / log x`. -/
theorem norm_integral_Ioi_le_div_log {f : ℝ → ℝ} {x C : ℝ} (hx : 1 < x)
    (hbound : ∀ t ∈ Set.Ioi x, ‖f t‖ ≤ C * (t⁻¹ / (log t) ^ 2)) :
    ‖∫ t in Set.Ioi x, f t‖ ≤ C / log x := by
  have hk : IntegrableOn (fun t : ℝ => t⁻¹ / (log t) ^ 2) (Set.Ioi x) volume :=
    integrableOn_inv_div_log_sq_Ioi hx
  have hCk : IntegrableOn (fun t : ℝ => C * (t⁻¹ / (log t) ^ 2)) (Set.Ioi x) volume :=
    hk.const_mul C
  calc
    ‖∫ t in Set.Ioi x, f t‖ ≤ ∫ t in Set.Ioi x, C * (t⁻¹ / (log t) ^ 2) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hCk
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbound t ht
    _ = C * ∫ t in Set.Ioi x, t⁻¹ / (log t) ^ 2 := by rw [integral_const_mul]
    _ = C / log x := by rw [integral_inv_div_log_sq_Ioi hx]; ring

/-- `(1 / log t)' = -1 / (t (log t)²)`. -/
theorem hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => (log u)⁻¹) (-(t⁻¹ / (log t) ^ 2)) t := by
  convert (hasDerivAt_neg_inv_log ht).neg using 1
  ext u
  simp
/-- Abel summation against `B₁`:
`∑_{p ≤ x} 1/p = B₁(x)/log x + ∫_2^x B₁(t)/(t (log t)²) dt`. -/
theorem primeReciprocalSum_abel {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ =
      primeLogReciprocal x / log x +
        ∫ t in (2 : ℝ)..x, primeLogReciprocal t / (t * (log t) ^ 2) := by
  let c : ℕ → ℝ := fun n => if n.Prime then log (n : ℝ) / n else 0
  let f : ℝ → ℝ := fun u => (log u)⁻¹
  have hderiv : ∀ t : ℝ, 1 < t → deriv f t = -(t⁻¹ / (log t) ^ 2) :=
    fun t ht => (hasDerivAt_inv_log ht).deriv
  have hf : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t :=
    fun t ht => (hasDerivAt_inv_log (by linarith [ht.1])).differentiableAt
  have hfi : IntegrableOn (deriv f) (Set.Icc 2 x) := by
    have hc : ContinuousOn (fun t : ℝ => -(t⁻¹ / (log t) ^ 2)) (Set.Icc 2 x) := by
      have hlog : ContinuousOn log (Set.Icc 2 x) := fun t ht =>
        (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
      refine (((continuousOn_id' _).inv₀ fun t ht => ?_).div (hlog.pow 2) fun t ht => ?_).neg
      · exact (show (0 : ℝ) < t by linarith [ht.1]).ne'
      · exact pow_ne_zero 2 (log_pos (by linarith [ht.1])).ne'
    exact hc.integrableOn_Icc.congr_fun
      (fun t ht => (hderiv t (by linarith [ht.1])).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c (by norm_num : (0 : ℝ) ≤ 2) hx hf hfi
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  simp only [Nat.floor_ofNat] at h
  rw [sum_Ioc_eq_prefix_sub (fun n => f n * c n) hfloor] at h
  have hinit : (∑ n ∈ Icc (0 : ℕ) 2, f n * c n) = f 2 * ∑ n ∈ Icc (0 : ℕ) 2, c n := by
    norm_num [c, Finset.sum_Icc_succ_top]
  have hB : ∀ t : ℝ, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) = primeLogReciprocal t :=
    fun t => (primeLogReciprocal_eq_sum_Icc t).symm
  have hsum : (∑ n ∈ Icc 0 ⌊x⌋₊, f n * c n) = primeReciprocalSum ⌊x⌋₊ := by
    unfold primeReciprocalSum primesUpTo
    have hset : range (⌊x⌋₊ + 1) = Icc 0 ⌊x⌋₊ := by
      ext n
      simp only [mem_range, mem_Icc]
      omega
    rw [hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : n.Prime
    · have hl : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp only [c, f, hp, ite_true]
      field_simp
    · simp [c, hp]
  rw [hinit, hsum] at h
  simp_rw [hB] at h
  rw [← intervalIntegral.integral_of_le hx] at h
  have hint : -(∫ t in (2 : ℝ)..x, deriv f t * primeLogReciprocal t) =
      ∫ t in (2 : ℝ)..x, primeLogReciprocal t / (t * (log t) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hl0 : log t ≠ 0 := (log_pos ht1).ne'
    simp only [hderiv t ht1]
    field_simp
  have hfx : f x * primeLogReciprocal x = primeLogReciprocal x / log x := by
    simp only [f]; ring
  linarith

/-- The integrand `R(t) / (t (log t)²)` of the remainder in Mertens' second theorem. -/
noncomputable def mertensKernel (t : ℝ) : ℝ := mertensRemainder t * (t⁻¹ / (log t) ^ 2)

theorem measurable_mertensKernel : Measurable mertensKernel :=
  measurable_mertensRemainder.mul (measurable_inv.div (measurable_log.pow_const 2))

/-- `|R(t) / (t (log t)²)| ≤ C / (t (log t)²)` whenever `|R(t)| ≤ C`. -/
theorem norm_mertensKernel_le {C t : ℝ} (ht : 0 ≤ t) (hR : |mertensRemainder t| ≤ C) :
    ‖mertensKernel t‖ ≤ C * (t⁻¹ / (log t) ^ 2) := by
  have hpos : 0 ≤ t⁻¹ / (log t) ^ 2 := by positivity
  rw [Real.norm_eq_abs, mertensKernel, abs_mul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right hR hpos

/-- The error integral `∫_2^∞ R(t) / (t (log t)²) dt` converges. -/
theorem integrableOn_mertensKernel : IntegrableOn mertensKernel (Set.Ioi 2) := by
  obtain ⟨C, _, hR⟩ := mertensRemainder_bound
  have hg : IntegrableOn (fun t : ℝ => C * (t⁻¹ / (log t) ^ 2)) (Set.Ioi 2) :=
    (integrableOn_inv_div_log_sq_Ioi (by norm_num)).const_mul C
  refine hg.mono' measurable_mertensKernel.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : (2 : ℝ) ≤ t := le_of_lt ht
  exact norm_mertensKernel_le (by linarith) (hR t ht2)

/-- The constant `B` in `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`. -/
noncomputable def mertensSecondConstant : ℝ :=
  1 - log (log 2) + ∫ t in Set.Ioi (2 : ℝ), mertensKernel t

/-- The remainder in Mertens' second theorem:
`∑_{p ≤ x} 1/p - log log x - B = R(x)/log x - ∫_x^∞ R(t)/(t (log t)²) dt`. -/
theorem mertensSecond_error_eq {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant) =
      mertensRemainder x / log x - ∫ t in Set.Ioi x, mertensKernel t := by
  have hlx : 0 < log x := log_pos (by linarith)
  have hlog : ContinuousOn log (Set.Icc 2 x) := fun t ht =>
    (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
  have hK : IntervalIntegrable mertensKernel volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (integrableOn_mertensKernel.mono_set Set.Ioc_subset_Ioi_self)
  have hL : IntervalIntegrable (fun t : ℝ => t⁻¹ / log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine ((continuousOn_id' _).inv₀ fun t ht => ?_).div hlog fun t ht => ?_
    · exact (show (0 : ℝ) < t by linarith [ht.1]).ne'
    · exact (log_pos (by linarith [ht.1])).ne'
  have hsplit : (∫ t in (2 : ℝ)..x, primeLogReciprocal t / (t * (log t) ^ 2)) =
      (∫ t in (2 : ℝ)..x, t⁻¹ / log t) + ∫ t in (2 : ℝ)..x, mertensKernel t := by
    rw [← intervalIntegral.integral_add hL hK]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    simp only [mertensKernel, mertensRemainder]
    field_simp
    ring
  have hloglog : (∫ t in (2 : ℝ)..x, t⁻¹ / log t) = log (log x) - log (log 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hL
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    exact (Real.hasDerivAt_log ht0).log hl0
  have htail := integral_interval_sub_Ioi integrableOn_mertensKernel hx
  have hBx : primeLogReciprocal x / log x = 1 + mertensRemainder x / log x := by
    unfold mertensRemainder
    field_simp
    ring
  rw [primeReciprocalSum_abel hx, hsplit, hloglog, hBx]
  unfold mertensSecondConstant
  linarith

/-- Mertens' second theorem: `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`. -/
theorem mertensSecond :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant)| ≤ C / log x := by
  obtain ⟨C, hC, hR⟩ := mertensRemainder_bound
  refine ⟨2 * C, by positivity, fun x hx => ?_⟩
  have hlx : 0 < log x := log_pos (by linarith)
  rw [mertensSecond_error_eq hx]
  have h1 : |mertensRemainder x / log x| ≤ C / log x := by
    rw [abs_div, abs_of_pos hlx]
    exact div_le_div_of_nonneg_right (hR x hx) hlx.le
  have h2 : ‖∫ t in Set.Ioi x, mertensKernel t‖ ≤ C / log x :=
    norm_integral_Ioi_le_div_log (by linarith) fun t ht =>
      norm_mertensKernel_le (by linarith [ht.out]) (hR t (hx.trans ht.out.le))
  rw [Real.norm_eq_abs] at h2
  calc
    _ ≤ |mertensRemainder x / log x| + |∫ t in Set.Ioi x, mertensKernel t| := abs_sub _ _
    _ ≤ C / log x + C / log x := add_le_add h1 h2
    _ = 2 * C / log x := by ring

end ErdosStraus.PrimeEstimates.Mertens

lemma fareyProdLe {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf0 i (by simp [hi])) (fun i hi => hfg i (by simp [hi]))
    have h2 : (0:ℝ) ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf0 i (by simp [hi]))
    have h3 : f a ≤ g a := hfg a (by simp)
    have h4 : (0:ℝ) ≤ f a := hf0 a (by simp)
    have h5 : (0:ℝ) ≤ g a := le_trans h4 h3
    exact mul_le_mul h3 h1 h2 h5

lemma fareyProdOne {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (by simp [hi])) (fun i hi => h1 i (by simp [hi]))
    have hnonneg : (0:ℝ) ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (by simp [hi]))
    have ha1 : f a ≤ 1 := h1 a (by simp)
    calc f a * (∏ i ∈ s, f i) ≤ 1 * 1 := mul_le_mul ha1 hprod hnonneg (by norm_num)
      _ = 1 := by norm_num

namespace ErdosStraus.RoughEstimates

open scoped BigOperators

section

open scoped Classical

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- The number of `n ∈ A` with `hit i n` for every `i ∈ u`. -/
noncomputable def intersectionCount (A : Finset α) (hit : ι → α → Prop)
    (u : Finset ι) : ℝ := by
  classical
  exact ((A.filter (fun n => ∀ i ∈ u, hit i n)).card : ℝ)

end

/-! ## Bonferroni inequalities -/

variable {ι : Type*} [DecidableEq ι]

/-- The elementary symmetric sum `e_m(w) = ∑_{u ⊆ s, |u| = m} ∏_{i ∈ u} w i`. -/
noncomputable def elementary (s : Finset ι) (w : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ s.powersetCard m, ∏ i ∈ u, w i

/-- The truncation `∑_{j ≤ m} (-1)^j e_j(w)` of the expansion of `∏_{i ∈ s} (1 - w i)`. -/
noncomputable def truncation (s : Finset ι) (w : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * elementary s w j

omit [DecidableEq ι] in
@[simp] theorem elementary_zero (s : Finset ι) (w : ι → ℝ) :
    elementary s w 0 = 1 := by
  simp [elementary]

omit [DecidableEq ι] in
@[simp] theorem elementary_empty_succ (w : ι → ℝ) (m : ℕ) :
    elementary ∅ w (m + 1) = 0 := by
  have h : (∅ : Finset ι).powersetCard (m + 1) = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp
  simp [elementary, h]

theorem elementary_insert {s : Finset ι} {a : ι} (ha : a ∉ s)
    (w : ι → ℝ) (m : ℕ) :
    elementary (insert a s) w (m + 1) =
      elementary s w (m + 1) + w a * elementary s w m := by
  unfold elementary
  rw [Finset.powersetCard_succ_insert ha]
  have hdis : Disjoint (s.powersetCard (m + 1))
      ((s.powersetCard m).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rcases Finset.mem_image.mp hv with ⟨v, hv, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_insert_self a v))
  rw [Finset.sum_union hdis, Finset.sum_image]
  · congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
    rw [Finset.prod_insert hau]
  · intro u hu v hv huv
    have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
    have hav : a ∉ v := fun h => ha ((Finset.mem_powersetCard.mp hv).1 h)
    have he := congrArg (fun t : Finset ι => t.erase a) huv
    simpa [Finset.erase_insert hau, Finset.erase_insert hav] using he

omit [DecidableEq ι] in
@[simp] theorem truncation_zero (s : Finset ι) (w : ι → ℝ) :
    truncation s w 0 = 1 := by
  simp [truncation]

omit [DecidableEq ι] in
@[simp] theorem truncation_empty (w : ι → ℝ) (m : ℕ) :
    truncation ∅ w m = 1 := by
  induction m with
  | zero => simp
  | succ m ih => simpa [truncation, Finset.sum_range_succ] using ih

theorem truncation_insert {s : Finset ι} {a : ι} (ha : a ∉ s)
    (w : ι → ℝ) (m : ℕ) :
    truncation (insert a s) w (m + 1) =
      truncation s w (m + 1) - w a * truncation s w m := by
  have hsucc (t : Finset ι) (j : ℕ) :
      truncation t w (j + 1) = truncation t w j +
        (-1 : ℝ) ^ (j + 1) * elementary t w (j + 1) := by
    simp [truncation, Finset.sum_range_succ]
  induction m with
  | zero =>
    rw [hsucc, hsucc, elementary_insert ha]
    simp only [truncation_zero, elementary_zero, zero_add, pow_one, neg_one_mul,
      mul_one]
    ring
  | succ m ih =>
    rw [hsucc (insert a s), ih, elementary_insert ha w (m + 1),
      hsucc s (m + 1), hsucc s m]
    rw [pow_succ, pow_succ]
    ring

omit [DecidableEq ι] in
theorem elementary_nonneg (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (m : ℕ) : 0 ≤ elementary s w m := by
  apply Finset.sum_nonneg
  intro u hu
  apply Finset.prod_nonneg
  intro i hi
  exact hw i ((Finset.mem_powersetCard.mp hu).1 hi)

omit [DecidableEq ι] in
theorem prod_one_sub_mem_unit (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    0 ≤ (∏ i ∈ s, (1 - w i)) ∧ (∏ i ∈ s, (1 - w i)) ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hw i hi).2)
  · exact fareyProdOne (fun i hi => sub_nonneg.mpr (hw i hi).2)
      (fun i hi => by linarith [(hw i hi).1])

theorem one_sub_prod_le_elementary_one (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    1 - (∏ i ∈ s, (1 - w i)) ≤ elementary s w 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hwa := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1 :=
      fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hp := prod_one_sub_mem_unit s w hws
    have hh := ih hws
    rw [Finset.prod_insert ha, elementary_insert ha]
    simp only [elementary_zero, mul_one]
    nlinarith

/-- Bonferroni's inequalities: for weights `0 ≤ w i ≤ 1` and the truncation `T_m` at rank `m`,
`0 ≤ (-1)^m (T_m - ∏_{i ∈ s} (1 - w i)) ≤ e_{m+1}(w)`. -/
theorem bonferroni (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (m : ℕ) :
    0 ≤ (-1 : ℝ) ^ m * (truncation s w m - ∏ i ∈ s, (1 - w i)) ∧
      (-1 : ℝ) ^ m * (truncation s w m - ∏ i ∈ s, (1 - w i)) ≤
        elementary s w (m + 1) := by
  induction s using Finset.induction_on generalizing m with
  | empty => simp
  | @insert a s ha ih =>
    have hwa := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1 :=
      fun i hi => hw i (Finset.mem_insert_of_mem hi)
    cases m with
    | zero =>
      simp only [pow_zero, truncation_zero, one_mul, zero_add]
      exact ⟨by linarith [(prod_one_sub_mem_unit (insert a s) w hw).2],
        one_sub_prod_le_elementary_one (insert a s) w hw⟩
    | succ m =>
      have h₁ := ih hws (m + 1)
      have h₀ := ih hws m
      rw [truncation_insert ha, Finset.prod_insert ha,
        elementary_insert ha w (m + 1)]
      have hidentity : (-1 : ℝ) ^ (m + 1) *
          (truncation s w (m + 1) - w a * truncation s w m -
            (1 - w a) * ∏ i ∈ s, (1 - w i)) =
          (-1 : ℝ) ^ (m + 1) *
            (truncation s w (m + 1) - ∏ i ∈ s, (1 - w i)) +
          w a * ((-1 : ℝ) ^ m *
            (truncation s w m - ∏ i ∈ s, (1 - w i))) := by
        rw [pow_succ]
        ring
      rw [hidentity]
      constructor
      · exact add_nonneg h₁.1 (mul_nonneg hwa.1 h₀.1)
      · exact add_le_add h₁.2 (mul_le_mul_of_nonneg_left h₀.2 hwa.1)

/-! ## Bounds for elementary symmetric sums -/

theorem elementary_one (P : Finset ι) (w : ι → ℝ) :
    elementary P w 1 = ∑ i ∈ P, w i := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    rw [elementary_insert ha, elementary_zero, ih, Finset.sum_insert ha]
    ring

theorem elementary_succ_mul_le (P : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ P, 0 ≤ w i) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * elementary P w (m + 1) ≤
      (∑ i ∈ P, w i) * elementary P w m := by
  induction P using Finset.induction_on generalizing m with
  | empty => simp
  | @insert a P ha ih =>
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self _ _)
    have hwp : ∀ i ∈ P, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    cases m with
    | zero => simp [elementary_one]
    | succ m =>
      have h1 := ih hwp (m + 1)
      have h0 := ih hwp m
      have he := elementary_nonneg P w hwp m
      rw [elementary_insert ha w (m + 1), elementary_insert ha w m,
        Finset.sum_insert ha]
      have hd :
          (w a + ∑ i ∈ P, w i) *
              (elementary P w (m + 1) + w a * elementary P w m) -
              ((m + 1 + 1 : ℕ) : ℝ) *
                (elementary P w (m + 1 + 1) + w a * elementary P w (m + 1)) =
            ((∑ i ∈ P, w i) * elementary P w (m + 1) -
              ((m + 1 + 1 : ℕ) : ℝ) * elementary P w (m + 1 + 1)) +
            w a * ((∑ i ∈ P, w i) * elementary P w m -
              ((m + 1 : ℕ) : ℝ) * elementary P w (m + 1)) +
            w a * w a * elementary P w m := by
        push_cast
        ring
      apply sub_nonneg.mp
      rw [hd]
      exact add_nonneg
        (add_nonneg (sub_nonneg.mpr h1) (mul_nonneg hwa (sub_nonneg.mpr h0)))
        (mul_nonneg (mul_nonneg hwa hwa) he)

theorem elementary_le_sum_pow_div_factorial (P : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ P, 0 ≤ w i) (m : ℕ) :
    elementary P w m ≤ (∑ i ∈ P, w i) ^ m / (Nat.factorial m : ℝ) := by
  have hsum : 0 ≤ ∑ i ∈ P, w i := Finset.sum_nonneg hw
  have hmul : ∀ m : ℕ,
      (Nat.factorial m : ℝ) * elementary P w m ≤ (∑ i ∈ P, w i) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hrec := elementary_succ_mul_le P w hw m
      calc
        (Nat.factorial (m + 1) : ℝ) * elementary P w (m + 1) =
            (Nat.factorial m : ℝ) *
              (((m + 1 : ℕ) : ℝ) * elementary P w (m + 1)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
        _ ≤ (Nat.factorial m : ℝ) * ((∑ i ∈ P, w i) * elementary P w m) :=
          mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _)
        _ = (∑ i ∈ P, w i) * ((Nat.factorial m : ℝ) * elementary P w m) := by ring
        _ ≤ (∑ i ∈ P, w i) * (∑ i ∈ P, w i) ^ m :=
          mul_le_mul_of_nonneg_left ih hsum
        _ = (∑ i ∈ P, w i) ^ (m + 1) := by rw [pow_succ]; ring
  apply (le_div_iff₀ (show (0 : ℝ) < Nat.factorial m by positivity)).mpr
  simpa [mul_comm] using hmul m

end ErdosStraus.RoughEstimates

namespace ErdosStraus.BrunHooley

open Classical RoughEstimates
open scoped BigOperators
open scoped Classical

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-! ## The block sieve -/

/-- The subsets of `P` with at most `r` elements. -/
noncomputable def smallSubsets (P : Finset α) (r : ℕ) : Finset (Finset α) :=
  P.powerset.filter (fun s => s.card ≤ r)

/-- The families `f` with `f j ⊆ P j` and `|f j| ≤ r j` for every block `j`. -/
noncomputable def choices (P : ι → Finset α) (r : ι → ℕ) :
    Finset (ι → Finset α) := Fintype.piFinset (fun j => smallSubsets (P j) (r j))

/-- The union `⋃_j f j` of a family of subsets. -/
noncomputable def selected (f : ι → Finset α) : Finset α := Finset.univ.biUnion f

/-- The sign `∏_j (-1)^{|f j|}` of a family of subsets. -/
noncomputable def sign (f : ι → Finset α) : ℝ := ∏ j, (-1 : ℝ) ^ (f j).card

omit [DecidableEq α] in
theorem mem_choices {P : ι → Finset α} {r : ι → ℕ} {f : ι → Finset α} :
    f ∈ choices P r ↔ ∀ j, f j ⊆ P j ∧ (f j).card ≤ r j := by
  simp [choices, smallSubsets]

omit [DecidableEq α] in
theorem truncation_eq_smallSubsets (P : Finset α) (w : α → ℝ) (r : ℕ) :
    truncation P w r = ∑ s ∈ smallSubsets P r,
      (-1 : ℝ) ^ s.card * ∏ p ∈ s, w p := by
  have hm : ∀ s ∈ smallSubsets P r, s.card ∈ Finset.range (r + 1) := by
    intro s hs
    exact Finset.mem_range.mpr (by
      have := (Finset.mem_filter.mp hs).2
      omega)
  have hf := Finset.sum_fiberwise_of_maps_to hm
    (fun s : Finset α => (-1 : ℝ) ^ s.card * ∏ p ∈ s, w p)
  rw [← hf]
  unfold truncation elementary
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  have hset : (smallSubsets P r).filter (fun s => s.card = j) = P.powersetCard j := by
    ext s
    simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_powersetCard]
    have hjr : j ≤ r := by have := Finset.mem_range.mp hj; omega
    constructor
    · rintro ⟨⟨hs, _⟩, he⟩
      exact ⟨hs, he⟩
    · rintro ⟨hs, he⟩
      exact ⟨⟨hs, he.le.trans hjr⟩, he⟩
  rw [hset]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_powersetCard.mp hs).2]

omit [DecidableEq α] in
theorem prod_truncation_eq_sum_choices (P : ι → Finset α) (w : α → ℝ) (r : ι → ℕ) :
    (∏ j, truncation (P j) w (r j)) =
      ∑ f ∈ choices P r, sign f * ∏ j, ∏ p ∈ f j, w p := by
  simp_rw [truncation_eq_smallSubsets]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro f hf
  exact Finset.prod_mul_distrib

theorem even_truncation_nonneg (P : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) (r : ℕ) :
    0 ≤ truncation P w (2 * r) := by
  have hb := (bonferroni P w hw (2 * r)).1
  have hv : 0 ≤ ∏ p ∈ P, (1 - w p) :=
    Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hw p hp).2)
  simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
  linarith

omit [DecidableEq ι] [DecidableEq α] in
theorem abs_sign (f : ι → Finset α) : |sign f| = 1 := by
  simp [sign, Finset.abs_prod]

theorem block_truncation_upper (P : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) (r : ℕ) :
    truncation P w (2 * r) ≤ (∏ p ∈ P, (1 - w p)) +
      (∑ p ∈ P, w p) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) := by
  have hb := (bonferroni P w hw (2 * r)).2
  simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
  have he := elementary_le_sum_pow_div_factorial P w
    (fun p hp => (hw p hp).1) (2 * r + 1)
  linarith

theorem selected_inter_block (P : ι → Finset α)
    (hP : Pairwise (fun j k => Disjoint (P j) (P k))) (r : ι → ℕ)
    {f : ι → Finset α} (hf : f ∈ choices P r) (j : ι) :
    selected f ∩ P j = f j := by
  have hmem := mem_choices.mp hf
  ext p
  simp only [Finset.mem_inter, selected, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, hpk⟩, hpj⟩
    by_cases hkj : k = j
    · simpa [hkj] using hpk
    · exact False.elim (Finset.disjoint_left.mp (hP hkj) ((hmem k).1 hpk) hpj)
  · intro hp
    exact ⟨⟨j, hp⟩, (hmem j).1 hp⟩

theorem choices_selected_injOn (P : ι → Finset α)
    (hP : Pairwise (fun j k => Disjoint (P j) (P k))) (r : ι → ℕ) :
    Set.InjOn selected (choices P r : Set (ι → Finset α)) := by
  intro f hf g hg he
  funext j
  rw [← selected_inter_block P hP r hf j, ← selected_inter_block P hP r hg j, he]

/-- The product of the selected primes, the divisor `d = ∏_j d_j` of the expansion. -/
noncomputable def selectedProduct (f : ι → Finset ℕ) : ℕ := ∏ p ∈ selected f, p

theorem selected_primes {P : ι → Finset ℕ} {r : ι → ℕ}
    (hP : ∀ j p, p ∈ P j → Nat.Prime p) {f : ι → Finset ℕ}
    (hf : f ∈ choices P r) : ∀ p ∈ selected f, Nat.Prime p := by
  intro p hp
  obtain ⟨j, _, hp⟩ := Finset.mem_biUnion.mp hp
  exact hP j p ((mem_choices.mp hf j).1 hp)

theorem selectedProduct_pos {P : ι → Finset ℕ} {r : ι → ℕ}
    (hP : ∀ j p, p ∈ P j → Nat.Prime p) {f : ι → Finset ℕ}
    (hf : f ∈ choices P r) : 0 < selectedProduct f :=
  Finset.prod_pos (fun p hp => (selected_primes hP hf p hp).pos)

theorem choices_product_injOn (P : ι → Finset ℕ)
    (hP : ∀ j p, p ∈ P j → Nat.Prime p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (r : ι → ℕ) :
    Set.InjOn selectedProduct (choices P r : Set (ι → Finset ℕ)) := by
  intro f hf g hg he
  apply choices_selected_injOn P hdisj r hf hg
  have hpf := Nat.primeFactors_prod (selected_primes hP hf)
  have hpg := Nat.primeFactors_prod (selected_primes hP hg)
  exact hpf.symm.trans ((congrArg Nat.primeFactors he).trans hpg)

theorem choices_card_le_of_product_le (P : ι → Finset ℕ)
    (hP : ∀ j p, p ∈ P j → Nat.Prime p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (r : ι → ℕ) (W : ℕ)
    (hW : ∀ f ∈ choices P r, selectedProduct f ≤ W) :
    (choices P r).card ≤ W := by
  have hsub : (choices P r).image selectedProduct ⊆ Finset.Icc 1 W := by
    intro d hd
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_Icc.mpr ⟨selectedProduct_pos hP hf, hW f hf⟩
  calc
    _ = ((choices P r).image selectedProduct).card :=
      (Finset.card_image_of_injOn (choices_product_injOn P hP hdisj r)).symm
    _ ≤ (Finset.Icc 1 W).card := Finset.card_le_card hsub
    _ = W := by simp

theorem selectedProduct_eq_block_products (P : ι → Finset ℕ)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (r : ι → ℕ)
    {f : ι → Finset ℕ} (hf : f ∈ choices P r) :
    selectedProduct f = ∏ j, ∏ p ∈ f j, p := by
  apply Finset.prod_biUnion
  intro j hj k hk hjk
  exact Finset.disjoint_left.mpr (fun p hpj hpk =>
    Finset.disjoint_left.mp (hdisj hjk) ((mem_choices.mp hf j).1 hpj)
      ((mem_choices.mp hf k).1 hpk))

theorem selectedProduct_le_block_budget (P : ι → Finset ℕ)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (r : ι → ℕ)
    (B : ι → ℝ) (hB : ∀ j, 1 ≤ B j)
    (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    {f : ι → Finset ℕ} (hf : f ∈ choices P r) :
    (selectedProduct f : ℝ) ≤ ∏ j, (B j) ^ (r j) := by
  rw [selectedProduct_eq_block_products P hdisj r hf]
  push_cast
  apply fareyProdLe
  · intro j hj
    exact Finset.prod_nonneg (fun p hp => Nat.cast_nonneg p)
  · intro j hj
    calc
      _ ≤ ∏ _p ∈ f j, B j := fareyProdLe
        (fun p hp => Nat.cast_nonneg p)
        (fun p hp => hbound j p ((mem_choices.mp hf j).1 hp))
      _ = (B j) ^ (f j).card := by simp
      _ ≤ (B j) ^ r j := pow_le_pow_right₀ (hB j) (mem_choices.mp hf j).2

omit [DecidableEq ι] [DecidableEq α] in
theorem product_hit_indicator (P : ι → Finset α) (hit : α → Prop) :
    (∏ j, ∏ p ∈ P j, if hit p then (1 : ℝ) else 0) =
      if ∀ j p, p ∈ P j → hit p then 1 else 0 := by
  by_cases h : ∀ j p, p ∈ P j → hit p
  · have he : (∏ j, ∏ p ∈ P j, if hit p then (1 : ℝ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      exact Finset.prod_eq_one (fun p hp => by simp [h j p hp])
    exact he.trans (ite_eq_left h).symm
  · have hn := h
    push Not at h
    obtain ⟨j, p, hp, hhit⟩ := h
    have he : (∏ j, ∏ p ∈ P j, if hit p then (1 : ℝ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact Finset.prod_eq_zero hp (by simp [hhit])
    exact he.trans (ite_eq_right hn).symm

theorem sum_block_weights {β : Type*} [DecidableEq β] (A : Finset β)
    (P : ι → Finset α) (hit : α → β → Prop) (r : ι → ℕ) :
    (∑ n ∈ A, ∏ j, truncation (P j) (fun p => if hit p n then 1 else 0) (r j)) =
      ∑ f ∈ choices P r, sign f * intersectionCount A hit (selected f) := by
  simp_rw [prod_truncation_eq_sum_choices]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [product_hit_indicator]
  have he (n : β) : (∀ j p, p ∈ f j → hit p n) ↔
      (∀ p ∈ selected f, hit p n) := by
    simp only [selected, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h p ⟨j, hp⟩ => h j p hp, fun h j p hp => h p ⟨j, hp⟩⟩
  simp_rw [he]
  simp [intersectionCount]

theorem weighted_geometric_budget (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 * (j + 1 : ℝ)) / 2 ^ j ≤ 8 := by
  have he : (∑ j ∈ Finset.range n, (2 * (j + 1 : ℝ)) / 2 ^ j) =
      8 - (4 * (n : ℝ) + 8) / 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      field_simp
      ring
  rw [he]
  exact sub_le_self 8 (by positivity)


omit [DecidableEq ι] in
theorem product_truncation_upper (P : ι → Finset α) (w : α → ℝ)
    (hw : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p < 1) (r : ι → ℕ) :
    (∏ j, truncation (P j) w (2 * r j)) ≤
      (∏ j, ∏ p ∈ P j, (1 - w p)) * Real.exp
        (∑ j, ((∑ p ∈ P j, w p) ^ (2 * r j + 1) /
          ((2 * r j + 1).factorial : ℝ)) / (∏ p ∈ P j, (1 - w p))) := by
  let V : ι → ℝ := fun j => ∏ p ∈ P j, (1 - w p)
  let F : ι → ℝ := fun j => (∑ p ∈ P j, w p) ^ (2 * r j + 1) /
    ((2 * r j + 1).factorial : ℝ)
  have hV (j : ι) : 0 < V j :=
    Finset.prod_pos (fun p hp => sub_pos.mpr (hw j p hp).2)
  have hprod : (∏ j, truncation (P j) w (2 * r j)) ≤
      ∏ j, V j * Real.exp (F j / V j) := by
    apply fareyProdLe
    · intro j hj
      exact even_truncation_nonneg _ _ (fun p hp => ⟨(hw j p hp).1,
        (hw j p hp).2.le⟩) _
    · intro j hj
      have hb := block_truncation_upper (P j) w
        (fun p hp => ⟨(hw j p hp).1, (hw j p hp).2.le⟩) (r j)
      apply hb.trans
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (F j / V j)) (hV j).le
      have hcancel : V j * (F j / V j + 1) = V j + F j := by
        field_simp [(hV j).ne']
        ring
      rwa [hcancel] at he
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod
  exact hprod


end ErdosStraus.BrunHooley

namespace FareyBrun
open Finset ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open scoped BigOperators
noncomputable section
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

def box (P : ι → Finset α) (w : α → ℝ) (r : ι → ℕ) : ℝ :=
  ∏ j, truncation (P j) w (r j)

def lower (P : ι → Finset α) (w : α → ℝ) (r : ι → ℕ) : ℝ :=
  let k := fun j => 2 * r j
  box P w k - ∑ j, (box P w k - box P w (Function.update k j (k j + 1)))

omit [DecidableEq α] in
theorem box_difference (P : ι → Finset α) (w : α → ℝ) (r : ι → ℕ) (j : ι) :
    let k := fun j => 2 * r j
    box P w k - box P w (Function.update k j (k j + 1)) =
      elementary (P j) w (k j + 1) *
      ∏ i ∈ univ.erase j, truncation (P i) w (k i) := by
  dsimp only
  let k := fun j => 2 * r j
  change box P w k - box P w (Function.update k j (k j + 1)) = _
  unfold box
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ
    (fun i => truncation (P i) w (Function.update k j (k j + 1) i)) (mem_univ j)]
  simp only [Function.update_self]
  have he : (∏ i ∈ univ.erase j, truncation (P i) w (Function.update k j (k j + 1) i)) =
      ∏ i ∈ univ.erase j, truncation (P i) w (k i) := by
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [he]
  have ht : truncation (P j) w (k j + 1) =
      truncation (P j) w (k j) - elementary (P j) w (k j + 1) := by
    unfold truncation
    rw [sum_range_succ]
    simp [k, pow_succ, pow_mul, sub_eq_add_neg]
  rw [ht]
  ring

theorem lower_as_error (P : ι → Finset α) (w : α → ℝ) (r : ι → ℕ) :
    lower P w r = box P w (fun j => 2*r j) -
      ∑ j, elementary (P j) w (2*r j+1) *
        ∏ i ∈ univ.erase j, truncation (P i) w (2*r i) := by
  unfold lower
  dsimp only
  congr 1
  exact sum_congr rfl (fun j _ => box_difference P w r j)

theorem lower_indicator (P : ι → Finset α) (hit : α → Prop) [DecidablePred hit]
    (r : ι → ℕ) :
    lower P (fun p => if hit p then 1 else 0) r ≤
      if ∀ j p, p ∈ P j → ¬ hit p then (1:ℝ) else 0 := by
  classical
  let w := fun p => if hit p then (1:ℝ) else 0
  have hw (p : α) : 0 ≤ w p ∧ w p ≤ 1 := by simp only [w]; split <;> norm_num
  let T := fun j => truncation (P j) w (2*r j)
  let E := fun j => elementary (P j) w (2*r j+1)
  have ht (j : ι) : 0 ≤ T j := even_truncation_nonneg _ _ (fun p _ => hw p) _
  have he (j : ι) : 0 ≤ E j := elementary_nonneg _ _ (fun p _ => (hw p).1) _
  rw [lower_as_error]
  change (∏ j, T j) - ∑ j, E j * (∏ i ∈ univ.erase j, T i) ≤ _
  split_ifs with hall
  · have htone (j : ι) : T j ≤ 1 := by
      have hzero : E j = 0 := by
        apply le_antisymm _ (he j)
        apply (elementary_le_sum_pow_div_factorial _ _ (fun p _ => (hw p).1) _).trans
        have hz : ∑ p ∈ P j, w p = 0 := sum_eq_zero (fun p hp => ite_eq_right (hall j p hp))
        rw [hz, zero_pow (by omega : 2*r j+1 ≠ 0), zero_div]
      have hb := (bonferroni (P j) w (fun p _ => hw p) (2*r j)).2
      change _ ≤ E j at hb
      rw [hzero] at hb
      simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
      exact (sub_nonpos.mp hb).trans (prod_one_sub_mem_unit _ _ (fun p _ => hw p)).2
    exact (sub_le_self _ (sum_nonneg (fun j _ => mul_nonneg (he j) (prod_nonneg (fun i _ => ht i))))).trans
      (fareyProdOne (fun j _ => ht j) (fun j _ => htone j))
  · push Not at hall
    obtain ⟨j,p,hp,hh⟩ := hall
    have hz : ∏ i ∈ P j, (1-w i) = 0 := prod_eq_zero hp (by simp [w,hh])
    have hb := (bonferroni (P j) w (fun p _ => hw p) (2*r j)).2
    simp only [pow_mul, neg_one_sq, one_pow, one_mul, hz, sub_zero] at hb
    have hsingle := single_le_sum (f := fun j => E j * ∏ i ∈ univ.erase j, T i)
      (fun j _ => mul_nonneg (he j) (prod_nonneg (fun i _ => ht i))) (mem_univ j)
    have hcross := mul_le_mul_of_nonneg_right hb (prod_nonneg (fun i (_ : i ∈ univ.erase j) => ht i))
    apply sub_nonpos.mpr
    rw [← mul_prod_erase univ T (mem_univ j)]
    exact hcross.trans hsingle
end
end FareyBrun

namespace FareyBrun
open Finset ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open scoped BigOperators
noncomputable section
variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
open scoped Classical

theorem box_mean (A : Finset β) (P : ι → Finset α) (hit : α → β → Prop)
    (r : ι → ℕ) (w : α → ℝ) (X E : ℝ)
    (hround : ∀ f ∈ choices P r, |intersectionCount A hit (selected f) -
      X * ∏ j, ∏ p ∈ f j, w p| ≤ E) :
    |(∑ u ∈ A, box P (fun p => if hit p u then 1 else 0) r) - X * box P w r| ≤
      (choices P r).card * E := by
  unfold box
  rw [sum_block_weights, prod_truncation_eq_sum_choices, Finset.mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _f ∈ choices P r, E := by
      apply sum_le_sum
      intro f hf
      rw [show sign f * intersectionCount A hit (selected f) -
        X * (sign f * ∏ j, ∏ p ∈ f j, w p) =
        sign f * (intersectionCount A hit (selected f) - X * ∏ j, ∏ p ∈ f j, w p) by ring,
        abs_mul, abs_sign, one_mul]
      exact hround f hf
    _ = _ := by simp

omit [DecidableEq β] in
theorem lower_count (A : Finset β) (P : ι → Finset α) (hit : α → β → Prop)
    (r : ι → ℕ) (w : α → ℝ) (X D : ℝ)
    (hbox : ∀ k : ι → ℕ, (∀ j, k j ≤ 2*r j+1) →
      |(∑ u ∈ A, box P (fun p => if hit p u then 1 else 0) k) - X * box P w k| ≤ D) :
    X * lower P w r - (1+2*(Fintype.card ι:ℝ))*D ≤
      ((A.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card:ℝ) := by
  let k := fun j => 2*r j
  let v := fun j => Function.update k j (k j+1)
  let emp := fun l : ι → ℕ => ∑ u ∈ A, box P (fun p => if hit p u then 1 else 0) l
  let modl := fun l => X * box P w l
  have he0 := abs_le.mp (hbox k (fun j => Nat.le_succ _))
  have he1 (j : ι) : -(D:ℝ) ≤ emp (v j) - modl (v j) := by
    apply (abs_le.mp (hbox _ ?_)).1
    intro i
    by_cases hi : i = j
    · subst i; simp [v,k]
    · simp [v,k,Function.update_of_ne hi]
  have hh (j : ι) : emp k - emp (v j) ≤ (modl k - modl (v j)) + 2*D := by
    change -D ≤ emp k - modl k ∧ emp k - modl k ≤ D at he0
    linarith [he1 j]
  have hs := sum_le_sum (s := univ) (fun j _ => hh j)
  rw [sum_add_distrib] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  have hpoint : ∑ u ∈ A, lower P (fun p => if hit p u then 1 else 0) r ≤
      ((A.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card:ℝ) := by
    simpa using (sum_le_sum (s:=A) (fun u _ => lower_indicator P (fun p => hit p u) r))
  apply le_trans _ hpoint
  unfold lower
  dsimp only
  conv_rhs =>
    rw [sum_sub_distrib, sum_comm]
  simp_rw [Finset.sum_sub_distrib (s := A)]
  rw [mul_sub,Finset.mul_sum]
  simp_rw [mul_sub]
  change modl k - (∑ j, (modl k - modl (v j))) - _ ≤
    emp k - (∑ j, (emp k - emp (v j)))
  change -D ≤ emp k - modl k ∧ emp k - modl k ≤ D at he0
  linarith

theorem lower_model (P : ι → Finset α) (r : ι → ℕ) (w : α → ℝ)
    (hw : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p < 1) (e : ℝ)
    (he : (∑ j, ((∑ p ∈ P j, w p) ^ (2*r j+1) / ((2*r j+1).factorial : ℝ)) /
       (∏ p ∈ P j, (1-w p))) ≤ e) :
    (∏ j, ∏ p ∈ P j, (1-w p)) * (1-e*Real.exp e) ≤ lower P w r := by
  let T := fun j => truncation (P j) w (2*r j)
  let V := fun j => ∏ p ∈ P j, (1-w p)
  let F := fun j => (∑ p ∈ P j, w p) ^ (2*r j+1) / ((2*r j+1).factorial : ℝ)
  have hV (j : ι) : 0 < V j := prod_pos (fun p hp => sub_pos.mpr (hw j p hp).2)
  have hF (j : ι) : 0 ≤ F j := div_nonneg (pow_nonneg (sum_nonneg (fun p hp => (hw j p hp).1)) _) (by positivity)
  have hVT (j : ι) : V j ≤ T j := by
    have hb := (bonferroni (P j) w (fun p hp => ⟨(hw j p hp).1,(hw j p hp).2.le⟩) (2*r j)).1
    simpa [pow_mul,sub_nonneg] using hb
  have hT (j : ι) := (hV j).le.trans (hVT j)
  have hErr (j : ι) : elementary (P j) w (2*r j+1) * (∏ i ∈ univ.erase j, T i) ≤
      (F j / V j) * ∏ i, T i := by
    have hE := elementary_le_sum_pow_div_factorial (P j) w (fun p hp => (hw j p hp).1) (2*r j+1)
    rw [← mul_prod_erase univ T (mem_univ j), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun i _ => hT i))
    apply hE.trans
    calc F j = F j / V j * V j := (div_mul_cancel₀ _ (hV j).ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (hVT j) (div_nonneg (hF j) (hV j).le)
  have hs := sum_le_sum (s:=univ) (fun j _ => hErr j)
  rw [←sum_mul] at hs
  have hprod := product_truncation_upper P w hw r
  have hp0 : 0 ≤ ∏ j, V j := prod_nonneg (fun j _ => (hV j).le)
  have htotal : ∏ j, T j ≤ (∏ j, V j) * Real.exp e := hprod.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hp0)
  have he0 : 0 ≤ e := (sum_nonneg (fun j _ => div_nonneg (hF j) (hV j).le)).trans he
  have htot := mul_le_mul he htotal (prod_nonneg (fun j _ => hT j)) he0
  have hgood := fareyProdLe (s:=univ) (fun j _ => (hV j).le) (fun j _ => hVT j)
  rw [lower_as_error]
  change (∏ j, V j) * _ ≤ (∏ j, T j) - _
  linarith only [hs,htot,hgood]
end
end FareyBrun

namespace FareyBrun
open Finset ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open scoped BigOperators
noncomputable section
open scoped Classical

/-- Finite lower sieve for blocks. The remainder is paid on squarefree selections;
the deterministic loss is controlled by the first omitted symmetric sum in each block. -/
theorem finite_block_lower {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [DecidableEq β] (A : Finset β) (P : ι → Finset α) (hit : α → β → Prop)
    (r : ι → ℕ) (w : α → ℝ) (X D e : ℝ) (hX : 0 ≤ X)
    (hw : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p < 1)
    (htail : (∑ j, ((∑ p ∈ P j, w p) ^ (2*r j+1) / ((2*r j+1).factorial : ℝ)) /
       (∏ p ∈ P j, (1-w p))) ≤ e)
    (hround : ∀ k : ι → ℕ, (∀ j, k j ≤ 2*r j+1) →
      ∃ E : ℝ, (choices P k).card * E ≤ D ∧ ∀ f ∈ choices P k,
        |intersectionCount A hit (selected f) - X * ∏ j, ∏ p ∈ f j, w p| ≤ E) :
    X * ((∏ j, ∏ p ∈ P j, (1-w p)) * (1-e*Real.exp e)) -
      (1+2*(Fintype.card ι:ℝ))*D ≤
      ((A.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card:ℝ) := by
  apply le_trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (lower_model P r w hw e htail) hX) _)
  apply lower_count
  intro k hk
  obtain ⟨E,hE,hf⟩ := hround k hk
  exact (box_mean A P hit k w X E hf).trans hE

end
end FareyBrun

namespace FareyBrun
open Finset Real
noncomputable section
def edge (z : ℝ) (j : ℕ) := Real.exp (Real.log z / 2^j)
def blockCount (z : ℕ) := ⌈Real.log z / Real.log 2⌉₊ + 1
theorem edge_antitone {z : ℕ} (hz : 1 ≤ z) : Antitone (edge (z:ℝ)) := by
  intro i j hij
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hz)) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij)


theorem last_edge {z : ℕ} (_hz : 2≤z) : edge (z:ℝ) (blockCount z) < 2 := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hceil := Nat.le_ceil (Real.log z / Real.log 2)
  have hcount : Real.log z / Real.log 2 < (blockCount z:ℝ) := by dsimp [blockCount]; push_cast; linarith
  have hn : ((blockCount z):ℝ) ≤ 2^(blockCount z) := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n:=blockCount z)))
  have hh := (div_lt_iff₀ hlog).mp (hcount.trans_le hn)
  unfold edge
  rw [←Real.exp_log (by norm_num : (0:ℝ)<2)]
  apply Real.exp_lt_exp.mpr
  rw [div_lt_iff₀ (by positivity)]
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)]
  linarith


theorem natDiv_le_div_le (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdr]
  have h3 : (n : ℝ) = d * (n / d : ℕ) + (Nat.mod n d : ℕ) := by exact_mod_cast (Nat.div_add_mod n d).symm
  have h4 : ((Nat.mod n d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt n hd).le
  nlinarith
end
end FareyBrun

namespace Taskdd261e94

open Finset Real
open ErdosStraus.RoughEstimates
open ErdosStraus.BrunHooley
open ErdosStraus.PrimeEstimates.Mertens

noncomputable section

open scoped Classical

private lemma iter5_sqrt_pow_le (X : ℕ) :
    X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 32 ≤ X := by
  have h1 : X.sqrt ^ 2 ≤ X := by simpa [pow_two] using Nat.sqrt_le X
  have h2 : X.sqrt.sqrt ^ 2 ≤ X.sqrt := by simpa [pow_two] using Nat.sqrt_le X.sqrt
  have h3 : X.sqrt.sqrt.sqrt ^ 2 ≤ X.sqrt.sqrt := by
    simpa [pow_two] using Nat.sqrt_le X.sqrt.sqrt
  have h4 : X.sqrt.sqrt.sqrt.sqrt ^ 2 ≤ X.sqrt.sqrt.sqrt := by
    simpa [pow_two] using Nat.sqrt_le X.sqrt.sqrt.sqrt
  have h5 : X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 2 ≤ X.sqrt.sqrt.sqrt.sqrt := by
    simpa [pow_two] using Nat.sqrt_le X.sqrt.sqrt.sqrt.sqrt
  have p4 : X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 4 ≤ X.sqrt.sqrt.sqrt := by
    calc
      X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 4 = (X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 2) ^ 2 := by ring
      _ ≤ X.sqrt.sqrt.sqrt.sqrt ^ 2 := Nat.pow_le_pow_left h5 2
      _ ≤ X.sqrt.sqrt.sqrt := h4
  have p8 : X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 8 ≤ X.sqrt.sqrt := by
    calc
      X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 8 = (X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 4) ^ 2 := by ring
      _ ≤ X.sqrt.sqrt.sqrt ^ 2 := Nat.pow_le_pow_left p4 2
      _ ≤ X.sqrt.sqrt := h3
  have p16 : X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 16 ≤ X.sqrt := by
    calc
      X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 16 = (X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 8) ^ 2 := by ring
      _ ≤ X.sqrt.sqrt ^ 2 := Nat.pow_le_pow_left p8 2
      _ ≤ X.sqrt := h2
  calc
    X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 32 = (X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 16) ^ 2 := by ring
    _ ≤ X.sqrt ^ 2 := Nat.pow_le_pow_left p16 2
    _ ≤ X := h1

private lemma le_iter5_sqrt_of_pow_le {a X : ℕ} (h : a ^ 32 ≤ X) :
    a ≤ X.sqrt.sqrt.sqrt.sqrt.sqrt := by
  have h1 : a ^ 16 ≤ X.sqrt := Nat.le_sqrt.mpr (by
    calc a ^ 16 * a ^ 16 = a ^ 32 := by ring
      _ ≤ X := h)
  have h2 : a ^ 8 ≤ X.sqrt.sqrt := Nat.le_sqrt.mpr (by
    calc a ^ 8 * a ^ 8 = a ^ 16 := by ring
      _ ≤ X.sqrt := h1)
  have h3 : a ^ 4 ≤ X.sqrt.sqrt.sqrt := Nat.le_sqrt.mpr (by
    calc a ^ 4 * a ^ 4 = a ^ 8 := by ring
      _ ≤ X.sqrt.sqrt := h2)
  have h4 : a ^ 2 ≤ X.sqrt.sqrt.sqrt.sqrt := Nat.le_sqrt.mpr (by
    calc a ^ 2 * a ^ 2 = a ^ 4 := by ring
      _ ≤ X.sqrt.sqrt.sqrt := h3)
  exact Nat.le_sqrt.mpr (by
    calc a * a = a ^ 2 := by ring
      _ ≤ X.sqrt.sqrt.sqrt.sqrt := h4)

private lemma avoid_four_mod_prime (n p : ℕ) (hp : p.Prime) (hn6 : Nat.mod n 6 = 4) :
    ∃ r : ZMod p, r ≠ 0 ∧ r + 2 ≠ 0 ∧ r ≠ (n : ZMod p) ∧ r ≠ (n : ZMod p) + 2 := by
  have hq : n = 6 * (n / 6) + 4 := by
    have hdiv : 6 * (n / 6) + Nat.mod n 6 = n := Nat.div_add_mod n 6
    omega
  by_cases hp2 : p = 2
  · subst hp2
    have hne : (n : ZMod 2) = 0 := by
      have hdiv : 2 ∣ n := ⟨3 * (n / 6) + 2, by omega⟩
      exact (ZMod.natCast_eq_zero_iff n 2).mpr hdiv
    refine ⟨1, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · rw [hne]; decide
    · rw [hne]; decide
  · by_cases hp3 : p = 3
    · subst hp3
      have h3 : (n : ZMod 3) = 1 := by
        rw [hq]
        push_cast
        have h6 : (6 : ZMod 3) = 0 := by decide
        have h4 : (4 : ZMod 3) = 1 := by decide
        rw [h6, zero_mul, zero_add, h4]
      refine ⟨2, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · rw [h3]; decide
      · rw [h3]; decide
    · have : NeZero p := ⟨hp.ne_zero⟩
      have hp5 : 5 ≤ p := by
        have := hp.two_le
        by_contra hlt
        interval_cases p
        · exact hp2 rfl
        · exact hp3 rfl
        · exact absurd hp (by decide)
      let F : Finset (ZMod p) := {0, -2, (n : ZMod p), (n : ZMod p) + 2}
      have hcard : F.card < (Finset.univ : Finset (ZMod p)).card := by
        have hF : F.card ≤ 4 := by
          calc
            F.card ≤ ({-2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card + 1 :=
              Finset.card_insert_le _ _
            _ ≤ ({(n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ ({(n : ZMod p) + 2} : Finset (ZMod p)).card + 1 + 1 + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
            _ = 4 := by simp
        rw [Finset.card_univ, ZMod.card]
        omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨r, ?_, ?_, ?_, ?_⟩
      · intro h0; exact hr (by simp [F, h0])
      · intro h2
        have : r = -2 := eq_neg_of_add_eq_zero_left h2
        exact hr (by simp [F, this])
      · intro h3; exact hr (by simp [F, h3])
      · intro h4; exact hr (by simp [F, h4])

private lemma crt_avoid_small_primes (n : ℕ) (hn6 : Nat.mod n 6 = 4) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∃ m0 : ℕ, m0 < ∏ p ∈ s, p ∧
      ∀ p ∈ s, (m0 : ZMod p) ≠ 0 ∧ (m0 : ZMod p) + 2 ≠ 0 ∧
        (m0 : ZMod p) ≠ (n : ZMod p) ∧ (m0 : ZMod p) ≠ (n : ZMod p) + 2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, by simp⟩
  | @insert p t hpNot ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨m1, _, hm1⟩ := ih ht
    obtain ⟨rp, hrp0, hrp2, hrpn, hrpn2⟩ := avoid_four_mod_prime n p hp hn6
    have : NeZero p := ⟨hp.ne_zero⟩
    let D := ∏ q ∈ t, q
    have hDpos : 0 < D := Finset.prod_pos (fun q hq => (ht q hq).pos)
    have hcop : Nat.Coprime p D := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hpNot (heq ▸ hq)
      exact (Nat.coprime_primes hp (ht q hq)).mpr hne
    let c := Nat.chineseRemainder hcop rp.val m1
    let m0 := Nat.mod c.val (p * D)
    have hprod_pos : 0 < p * D := Nat.mul_pos hp.pos hDpos
    have hm0_lt : m0 < ∏ q ∈ insert p t, q := by
      rw [Finset.prod_insert hpNot]
      exact Nat.mod_lt c.val hprod_pos
    refine ⟨m0, hm0_lt, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with hqp | hqt
    · subst hqp
      have hmod : m0 ≡ rp.val [MOD q] := by
        have h1 : m0 ≡ c.val [MOD q] :=
          (Nat.mod_modEq c.val (q * D)).of_dvd (dvd_mul_right q D)
        exact h1.trans c.property.1
      have hcast : (m0 : ZMod q) = rp := by
        rw [(ZMod.natCast_eq_natCast_iff m0 rp.val q).mpr hmod, ZMod.natCast_zmod_val]
      rw [hcast]
      exact ⟨hrp0, hrp2, hrpn, hrpn2⟩
    · have hqd : q ∣ D := Finset.dvd_prod_of_mem _ hqt
      have hmod : m0 ≡ m1 [MOD q] := by
        have h1 : m0 ≡ c.val [MOD q] :=
          (Nat.mod_modEq c.val (p * D)).of_dvd (dvd_mul_of_dvd_right hqd p)
        exact h1.trans (c.property.2.of_dvd hqd)
      have hcast : (m0 : ZMod q) = (m1 : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff m0 m1 q).mpr hmod
      rw [hcast]
      exact hm1 q hqt

private def badRes (M0 m0 n p : ℕ) : Finset (ZMod p) :=
  if hp : p = 0 then ∅
  else
    letI : NeZero p := ⟨hp⟩
    (Finset.univ : Finset (ZMod p)).filter fun r =>
      let y : ZMod p := (M0 : ZMod p) * (r + 1) + (m0 : ZMod p)
      y = 0 ∨ y + 2 = 0 ∨ y = (n : ZMod p) ∨ y = (n : ZMod p) + 2

private lemma card_badRes_le_four (M0 m0 n p : ℕ) (hp : p.Prime) (hcop : p.Coprime M0) :
    (badRes M0 m0 n p).card ≤ 4 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  let g : ZMod p → ZMod p := fun r => (M0 : ZMod p) * (r + 1) + (m0 : ZMod p)
  have hM0unit : IsUnit (M0 : ZMod p) := (ZMod.isUnit_iff_coprime M0 p).mpr hcop.symm
  have hginj : Function.Injective g := by
    intro r1 r2 heq
    dsimp [g] at heq
    have h1 : (M0 : ZMod p) * (r1 + 1) = (M0 : ZMod p) * (r2 + 1) := add_right_cancel heq
    have h2 : r1 + 1 = r2 + 1 := hM0unit.mul_left_cancel h1
    exact add_right_cancel h2
  let F : Finset (ZMod p) := {0, -2, (n : ZMod p), (n : ZMod p) + 2}
  have hsub : (badRes M0 m0 n p).image g ⊆ F := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    simp only [badRes, hp0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with h | h | h | h
    · simp [F, g, h]
    · have : g r = -2 := eq_neg_of_add_eq_zero_left h
      simp [F, this]
    · simp [F, g, h]
    · simp [F, g, h]
  have hF : F.card ≤ 4 := by
    calc
      F.card ≤ ({-2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ({(n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({(n : ZMod p) + 2} : Finset (ZMod p)).card + 1 + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  calc
    (badRes M0 m0 n p).card = ((badRes M0 m0 n p).image g).card :=
      (Finset.card_image_of_injective _ hginj).symm
    _ ≤ F.card := Finset.card_le_card hsub
    _ ≤ 4 := hF

private lemma hit_iff_mem_badRes (M0 m0 n p k : ℕ) (hp0 : p ≠ 0) (hle : M0 * (k + 1) + m0 ≤ n) :
    (p ∣ M0 * (k + 1) + m0 ∨ p ∣ M0 * (k + 1) + m0 + 2 ∨
      p ∣ n - (M0 * (k + 1) + m0) ∨ p ∣ n - (M0 * (k + 1) + m0) + 2) ↔
      (k : ZMod p) ∈ badRes M0 m0 n p := by
  let yNat := M0 * (k + 1) + m0
  have hyCast : (yNat : ZMod p) = (M0 : ZMod p) * ((k : ZMod p) + 1) + (m0 : ZMod p) := by
    dsimp [yNat]
    push_cast
    ring
  have h1 : p ∣ yNat ↔ (yNat : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff yNat p).symm
  have h2 : p ∣ yNat + 2 ↔ (yNat : ZMod p) + 2 = 0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  have h3 : p ∣ n - yNat ↔ (yNat : ZMod p) = (n : ZMod p) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, sub_eq_zero, eq_comm]
  have h4 : p ∣ n - yNat + 2 ↔ (yNat : ZMod p) = (n : ZMod p) + 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hle]
    have h2c : ((2 : ℕ) : ZMod p) = (2 : ZMod p) := by norm_num
    rw [h2c]
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h
  simp only [badRes, hp0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hyCast]
  exact or_congr h1 (or_congr h2 (or_congr h3 h4))

private lemma card_range_zmod_eq_local (d : ℕ) [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)).card =
      N / d + if r.val < Nat.mod N d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  let qmax := N / d + if r.val < Nat.mod N d then 1 else 0
  let f : ℕ → ℕ := fun q => q * d + r.val
  have hfinj : Function.Injective f := by
    intro q1 q2 h
    dsimp [f] at h
    have hmul : q1 * d = q2 * d := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  have himg : (Finset.range qmax).image f = (Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hdivmod : d * (N / d) + Nat.mod N d = N := Nat.div_add_mod N d
      have hrlt : r.val < d := ZMod.val_lt r
      have hklt : q * d + r.val < N := by
        dsimp [qmax] at hq
        split_ifs at hq with hr
        · have hqle : q ≤ N / d := by omega
          rcases lt_or_eq_of_le hqle with hlt | rfl
          · nlinarith only [hlt, hrlt, hdivmod]
          · nlinarith only [hr, hdivmod]
        · have hqle : q + 1 ≤ N / d := by omega
          nlinarith only [hqle, hrlt, hdivmod]
      refine ⟨hklt, ?_⟩
      dsimp [f]
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
    · rintro ⟨hkN, hkr⟩
      have hmod_eq : Nat.mod k d = r.val := by
        have hval := congrArg ZMod.val hkr
        rw [ZMod.val_natCast] at hval
        exact hval
      refine ⟨k / d, ?_, ?_⟩
      · have hdivmodN : d * (N / d) + Nat.mod N d = N := Nat.div_add_mod N d
        have hdivmodk : d * (k / d) + Nat.mod k d = k := Nat.div_add_mod k d
        rw [hmod_eq] at hdivmodk
        dsimp [qmax]
        split_ifs with hr
        · by_contra hge
          have hle : N / d + 1 ≤ k / d := by omega
          have hmodNlt : Nat.mod N d < d := Nat.mod_lt N hd
          nlinarith only [hle, hdivmodN, hdivmodk, hmodNlt, hkN]
        · by_contra hge
          have hle : N / d ≤ k / d := by omega
          have hrge : Nat.mod N d ≤ r.val := by omega
          nlinarith only [hle, hrge, hdivmodN, hdivmodk, hkN]
      · dsimp [f]
        have hdivmodk : d * (k / d) + Nat.mod k d = k := Nat.div_add_mod k d
        rw [hmod_eq] at hdivmodk
        linarith only [hdivmodk]
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_range]

private lemma abs_card_range_zmod_mem_sub_local (d : ℕ) [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    |(((Finset.range N).filter (fun k : ℕ => (k : ZMod d) ∈ S)).card : ℝ) -
      (N : ℝ) * (S.card : ℝ) / (d : ℝ)| ≤ (S.card : ℝ) := by
  have hd : 0 < d := NeZero.pos d
  have hpart : (Finset.range N).filter (fun k : ℕ => (k : ZMod d) ∈ S) =
      S.biUnion (fun r => (Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hk, hmem⟩
      exact ⟨(k : ZMod d), hmem, hk, rfl⟩
    · rintro ⟨r, hr, hk, rfl⟩
      exact ⟨hk, hr⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (ZMod d))
      (fun r => (Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)) := by
    intro r1 _ r2 _ hne
    refine Finset.disjoint_left.mpr fun k hk1 hk2 => ?_
    have e1 := (Finset.mem_filter.mp hk1).2
    have e2 := (Finset.mem_filter.mp hk2).2
    exact hne (e1.symm.trans e2)
  rw [hpart, Finset.card_biUnion hdisj]
  push_cast
  have hsum_target : (N : ℝ) * (S.card : ℝ) / (d : ℝ) = ∑ _r ∈ S, (N : ℝ) / (d : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_target, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ S, ((((Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)).card : ℝ) -
        (N : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ S, |(((Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)).card : ℝ) -
          (N : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [card_range_zmod_eq_local d N r]
        have hdiv := FareyBrun.natDiv_le_div_le N d hd
        split_ifs
        · push_cast
          rw [abs_le]
          constructor <;> linarith only [hdiv.1, hdiv.2]
        · push_cast
          rw [abs_le]
          constructor <;> linarith only [hdiv.1, hdiv.2]
    _ = (S.card : ℝ) := by simp

private def crtSet (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (R : ∀ p : ℕ, Finset (ZMod p)) :
    Finset (ZMod (∏ p ∈ s, p)) :=
  letI : NeZero (∏ p ∈ s, p) := ⟨(Finset.prod_pos fun p hp => (hs p hp).pos).ne'⟩
  (Finset.univ : Finset (ZMod (∏ p ∈ s, p))).filter fun x =>
    ∀ p : ℕ, (hp : p ∈ s) → ZMod.castHom (Finset.dvd_prod_of_mem id hp) (ZMod p) x ∈ R p

private lemma card_crtSet (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (R : ∀ p : ℕ, Finset (ZMod p)) :
    (crtSet s hs R).card = ∏ p ∈ s, (R p).card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [crtSet, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      Finset.filter_true, Finset.prod_empty]
    exact ZMod.card 1
  | @insert p t hpNot ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    let D := ∏ q ∈ t, q
    have hcop : Nat.Coprime p D := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hpNot (heq ▸ hq)
      exact (Nat.coprime_primes hp (ht q hq)).mpr hne
    have hprod_eq : ∏ q ∈ insert p t, q = p * D := Finset.prod_insert hpNot
    let eCast : ZMod (∏ q ∈ insert p t, q) ≃+* ZMod (p * D) :=
      ZMod.ringEquivCongr hprod_eq
    let eCRT : ZMod (p * D) ≃+* ZMod p × ZMod D := ZMod.chineseRemainder hcop
    let e : ZMod (∏ q ∈ insert p t, q) ≃+* ZMod p × ZMod D := eCast.trans eCRT
    have he1 : ∀ x : ZMod (∏ q ∈ insert p t, q),
        (e x).1 = ZMod.castHom (Finset.dvd_prod_of_mem id (Finset.mem_insert_self p t)) (ZMod p) x := by
      intro x
      have hhom : (RingHom.fst (ZMod p) (ZMod D)).comp e.toRingHom =
          ZMod.castHom (Finset.dvd_prod_of_mem id (Finset.mem_insert_self p t)) (ZMod p) :=
        Subsingleton.elim _ _
      exact DFunLike.congr_fun hhom x
    have he2 : ∀ (q : ℕ) (hq : q ∈ t) (x : ZMod (∏ q ∈ insert p t, q)),
        ZMod.castHom (Finset.dvd_prod_of_mem id hq) (ZMod q) (e x).2 =
          ZMod.castHom (Finset.dvd_prod_of_mem id (Finset.mem_insert_of_mem hq)) (ZMod q) x := by
      intro q hq x
      have hhom : (ZMod.castHom (Finset.dvd_prod_of_mem id hq) (ZMod q)).comp
          ((RingHom.snd (ZMod p) (ZMod D)).comp e.toRingHom) =
          ZMod.castHom (Finset.dvd_prod_of_mem id (Finset.mem_insert_of_mem hq)) (ZMod q) :=
        Subsingleton.elim _ _
      exact DFunLike.congr_fun hhom x
    have himg : (crtSet (insert p t) hs R).image e = (R p) ×ˢ (crtSet t ht R) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_product, crtSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have h1 : a = (e x).1 := (congrArg Prod.fst hxe).symm
        have h2 : b = (e x).2 := (congrArg Prod.snd hxe).symm
        refine ⟨?_, ?_⟩
        · rw [h1, he1 x]
          exact hx p (Finset.mem_insert_self p t)
        · intro q hq
          rw [h2, he2 q hq x]
          exact hx q (Finset.mem_insert_of_mem hq)
      · rintro ⟨ha, hb⟩
        refine ⟨e.symm (a, b), ?_, e.apply_symm_apply (a, b)⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqt
        · rw [← he1, e.apply_symm_apply]
          exact ha
        · rw [← he2 q hqt, e.apply_symm_apply]
          exact hb q hqt
    calc
      (crtSet (insert p t) hs R).card = ((crtSet (insert p t) hs R).image e).card :=
        (Finset.card_image_of_injective _ e.injective).symm
      _ = ((R p) ×ˢ (crtSet t ht R)).card := by rw [himg]
      _ = (R p).card * (crtSet t ht R).card := Finset.card_product _ _
      _ = (R p).card * ∏ q ∈ t, (R q).card := by rw [ih ht]
      _ = ∏ q ∈ insert p t, (R q).card := (Finset.prod_insert (f := fun q => (R q).card) hpNot).symm

private lemma exp_2785_le : Real.exp (2785 / 1000 : ℝ) ≤ 164 / 10 := by
  have he1 : Real.exp 1 ≤ 27183 / 10000 := by
    have h := Real.exp_one_lt_d9
    linarith only [h]
  have hstep : Real.exp (157 / 6400 : ℝ) ≤ 6400 / 6243 := by
    have h1 : 1 - (157 / 6400 : ℝ) ≤ Real.exp (-(157 / 6400 : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(157 / 6400 : ℝ))]
    have hpos : (0 : ℝ) < 1 - 157 / 6400 := by norm_num
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (157 / 6400 : ℝ) ≤ (1 - 157 / 6400 : ℝ)⁻¹ := by
      have hinv := inv_anti₀ hpos h1
      simpa using hinv
    linarith only [h2, (show (1 - 157 / 6400 : ℝ)⁻¹ = 6400 / 6243 by norm_num)]
  have hdecomp : Real.exp (2785 / 1000 : ℝ) =
      Real.exp 1 ^ 2 * Real.exp (157 / 6400 : ℝ) ^ 32 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
  rw [hdecomp]
  have hp1 : Real.exp 1 ^ 2 ≤ (27183 / 10000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
  have hp2 : Real.exp (157 / 6400 : ℝ) ^ 32 ≤ (6400 / 6243 : ℝ) ^ 32 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hstep 32
  have hmul : Real.exp 1 ^ 2 * Real.exp (157 / 6400 : ℝ) ^ 32 ≤
      (27183 / 10000 : ℝ) ^ 2 * (6400 / 6243 : ℝ) ^ 32 :=
    mul_le_mul hp1 hp2 (by positivity) (by positivity)
  have hnum : (27183 / 10000 : ℝ) ^ 2 * (6400 / 6243 : ℝ) ^ 32 ≤ 164 / 10 := by norm_num
  exact hmul.trans hnum

private lemma exp_049_le : Real.exp (49 / 100 : ℝ) ≤ 165 / 100 := by
  have hstep : Real.exp (49 / 1600 : ℝ) ≤ 1600 / 1551 := by
    have h1 : 1 - (49 / 1600 : ℝ) ≤ Real.exp (-(49 / 1600 : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(49 / 1600 : ℝ))]
    have hpos : (0 : ℝ) < 1 - 49 / 1600 := by norm_num
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (49 / 1600 : ℝ) ≤ (1 - 49 / 1600 : ℝ)⁻¹ := by
      have hinv := inv_anti₀ hpos h1
      simpa using hinv
    linarith only [h2, (show (1 - 49 / 1600 : ℝ)⁻¹ = 1600 / 1551 by norm_num)]
  have hdecomp : Real.exp (49 / 100 : ℝ) = Real.exp (49 / 1600 : ℝ) ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hdecomp]
  have hp : Real.exp (49 / 1600 : ℝ) ^ 16 ≤ (1600 / 1551 : ℝ) ^ 16 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hstep 16
  have hnum : (1600 / 1551 : ℝ) ^ 16 ≤ 165 / 100 := by norm_num
  exact hp.trans hnum

private lemma tail_term_bound (j : ℕ) :
    (139 / 50 : ℝ) ^ (9 + 2 * j) / ((9 + 2 * j).factorial : ℝ) ≤
      ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (1 / 14 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hnext : 9 + 2 * (j + 1) = (9 + 2 * j) + 2 := by omega
    rw [hnext, pow_add, pow_succ (1 / 14 : ℝ) j]
    have hfac : ((9 + 2 * j + 2).factorial : ℝ) =
        ((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ) * ((9 + 2 * j).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hden : (110 : ℝ) ≤ ((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ) := by
      have h1 : (11 : ℝ) ≤ ((9 + 2 * j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 11 ≤ 9 + 2 * j + 2)
      have h2 : (10 : ℝ) ≤ ((9 + 2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ 9 + 2 * j + 1)
      nlinarith only [h1, h2]
    have hratio : (139 / 50 : ℝ) ^ 2 / (((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ)) ≤
        1 / 14 := by
      calc
        (139 / 50 : ℝ) ^ 2 / (((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ))
          ≤ (139 / 50 : ℝ) ^ 2 / 110 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ ≤ 1 / 14 := by norm_num
    have hrew : (139 / 50 : ℝ) ^ (9 + 2 * j) * (139 / 50 : ℝ) ^ 2 /
        (((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ) * ((9 + 2 * j).factorial : ℝ)) =
        ((139 / 50 : ℝ) ^ (9 + 2 * j) / ((9 + 2 * j).factorial : ℝ)) *
        ((139 / 50 : ℝ) ^ 2 / (((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ))) := by
      ring
    rw [hrew]
    calc
      ((139 / 50 : ℝ) ^ (9 + 2 * j) / ((9 + 2 * j).factorial : ℝ)) *
          ((139 / 50 : ℝ) ^ 2 / (((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ)))
        ≤ (((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (1 / 14 : ℝ) ^ j) * (1 / 14 : ℝ) :=
          mul_le_mul ih hratio (by positivity) (by positivity)
      _ = ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * ((1 / 14 : ℝ) ^ j * (1 / 14 : ℝ)) := by
          ring

private lemma geom_14_sum_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 14 : ℝ) ^ j ≤ 14 / 13 := by
  have heq : ∑ j ∈ Finset.range m, (1 / 14 : ℝ) ^ j = (14 / 13 : ℝ) * (1 - (1 / 14 : ℝ) ^ m) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq]
  have hp : 0 ≤ (1 / 14 : ℝ) ^ m := by positivity
  linarith only [hp]

private lemma geom_two_inv_sum_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ j ≤ 2 := by
  have heq : ∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ j = 2 - 2 / 2 ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [heq]
  exact sub_le_self 2 (by positivity)

private lemma rank_22_support {m : ℕ} (P : Fin m → Finset ℕ)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) {z : ℝ} (hz : 1 ≤ z)
    (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ FareyBrun.edge z j.val)
    (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2 * (4 + j.val) + 1)
    {f : Fin m → Finset ℕ} (hf : f ∈ choices P k) :
    (selectedProduct f : ℝ) ≤ z ^ 22 := by
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have hone (j : Fin m) : 1 ≤ FareyBrun.edge z j.val := Real.one_le_exp (by positivity)
  apply (selectedProduct_le_block_budget P hdisj k (fun j => FareyBrun.edge z j.val) hone hbound hf).trans
  have hsum : ∑ j : Fin m, (k j : ℝ) / 2 ^ j.val ≤ 22 := by
    have hdeg (j : Fin m) : (k j : ℝ) ≤ 7 + 2 * (j.val + 1 : ℝ) := by
      have hkj : k j ≤ 9 + 2 * j.val := by
        have := hk j
        omega
      have hkjR : (k j : ℝ) ≤ ((9 + 2 * j.val : ℕ) : ℝ) := by exact_mod_cast hkj
      push_cast at hkjR
      linarith only [hkjR]
    calc
      ∑ j : Fin m, (k j : ℝ) / 2 ^ j.val
        ≤ ∑ j : Fin m, (7 + 2 * (j.val + 1 : ℝ)) / 2 ^ j.val :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hdeg j) (by positivity)
      _ = 7 * (∑ j : Fin m, (1 : ℝ) / 2 ^ j.val) +
            ∑ j : Fin m, 2 * (j.val + 1 : ℝ) / 2 ^ j.val := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 7 * (∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ j) +
            ∑ j ∈ Finset.range m, 2 * (j + 1 : ℝ) / 2 ^ j := by
          rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 : ℝ) / 2 ^ j) m,
              Fin.sum_univ_eq_sum_range (fun j : ℕ => 2 * (j + 1 : ℝ) / 2 ^ j) m]
      _ ≤ 7 * 2 + 8 := by
          linarith only [geom_two_inv_sum_le m, weighted_geometric_budget m]
      _ = 22 := by norm_num
  have hp (j : Fin m) : FareyBrun.edge z j.val ^ k j =
      Real.exp (Real.log z * ((k j : ℝ) / 2 ^ j.val)) := by
    rw [FareyBrun.edge, ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hp]
  rw [← Real.exp_sum, ← Finset.mul_sum]
  have hz' : 0 < z := zero_lt_one.trans_le hz
  rw [← Real.exp_log hz', ← Real.exp_nat_mul, Real.log_exp]
  apply Real.exp_le_exp.mpr
  push_cast
  have hm := mul_le_mul_of_nonneg_left hsum hlog
  linarith only [hm]

private lemma log_four_root_factor {p : ℕ} (hp : 4096 ≤ p) :
    -(4 / (p : ℝ)) - 32 / (p : ℝ) ^ 2 ≤ Real.log (1 - 4 / (p : ℝ)) := by
  have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith only [hpR]
  let t : ℝ := 4 / p
  have ht : 0 ≤ t := by positivity
  have htmax : t ≤ 1 / 2 := by
    dsimp [t]
    rw [div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
    linarith only [hpR]
  have htpos : 0 < 1 - t := by linarith only [htmax]
  have hinv : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ htpos]
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith only [htmax])]
  have hlow := Real.one_sub_inv_le_log_of_pos htpos
  have hpoly : -t - 2 * t ^ 2 ≤ Real.log (1 - t) := by linarith only [hinv, hlow]
  calc
    -(4 / (p : ℝ)) - 32 / (p : ℝ) ^ 2 = -t - 2 * t ^ 2 := by dsimp [t]; ring
    _ ≤ Real.log (1 - 4 / (p : ℝ)) := hpoly

private lemma exp_four_log_log {y : ℝ} (hy : 0 < y) :
    Real.exp (4 * Real.log y) = y ^ 4 := by
  have h4 : (4 : ℝ) * Real.log y = ((4 : ℕ) : ℝ) * Real.log y := by norm_num
  rw [h4, Real.exp_nat_mul, Real.exp_log hy]

private lemma four_prime_product_lower (B0 : ℕ) (hB0 : 4096 ≤ B0) :
    ∃ cE > (0 : ℝ), ∀ z : ℕ, 3 ≤ z →
      cE / (Real.log (z : ℝ)) ^ 4 ≤
        ∏ p ∈ (primesUpTo z).filter (fun p => B0 < p), (1 - 4 / (p : ℝ)) := by
  obtain ⟨C, hC, hMertens⟩ := mertensSecond
  let K : ℝ := ∑' p : ℕ, 1 / (p : ℝ) ^ 2
  let A : ℝ := -4 * (mertensSecondConstant + C / Real.log 3) - 32 * K
  refine ⟨Real.exp A, Real.exp_pos A, fun z hz => ?_⟩
  let s := (primesUpTo z).filter (fun p => B0 < p)
  have hzR : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_cmp : Real.log 3 ≤ Real.log (z : ℝ) := Real.log_le_log (by norm_num) hzR
  have hlog : 0 < Real.log (z : ℝ) := hlog3.trans_le hlog_cmp
  have hrecip : (∑ p ∈ s, 1 / (p : ℝ)) ≤
      Real.log (Real.log (z : ℝ)) + mertensSecondConstant + C / Real.log 3 := by
    have hsub : s ⊆ primesUpTo z := Finset.filter_subset _ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (p : ℕ) _ _ => show 0 ≤ 1 / (p : ℝ) by positivity)
    have h := hMertens (z : ℝ) (by linarith only [hzR])
    rw [Nat.floor_natCast] at h
    have hCdiv := div_le_div_of_nonneg_left hC.le hlog3 hlog_cmp
    unfold primeReciprocalSum at h
    linarith only [hsum, le_trans (le_abs_self _) h, hCdiv]
  have hsum_sq : (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ K :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum _
      (fun _ _ => by positivity)
  have hpos : ∀ p ∈ s, 0 < 1 - 4 / (p : ℝ) := by
    intro p hp
    have hpB : 4096 ≤ p := by
      have := (Finset.mem_filter.mp hp).2
      omega
    have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast hpB
    exact sub_pos.mpr ((div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR]))
  have hprod : 0 < ∏ p ∈ s, (1 - 4 / (p : ℝ)) := Finset.prod_pos hpos
  have hbound : A - 4 * Real.log (Real.log (z : ℝ)) ≤
      Real.log (∏ p ∈ s, (1 - 4 / (p : ℝ))) := by
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    calc
      A - 4 * Real.log (Real.log (z : ℝ))
        ≤ -4 * (∑ p ∈ s, 1 / (p : ℝ)) - 32 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) := by
          dsimp [A]
          linarith only [hrecip, hsum_sq]
      _ = ∑ p ∈ s, (-(4 / (p : ℝ)) - 32 / (p : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ s, Real.log (1 - 4 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpB : 4096 ≤ p := by
            have := (Finset.mem_filter.mp hp).2
            omega
          exact log_four_root_factor hpB
  have hexp := Real.exp_le_exp.mpr hbound
  rw [Real.exp_log hprod, Real.exp_sub, exp_four_log_log hlog] at hexp
  exact hexp

private lemma block_recip_sum_le {C : ℝ} (hC : 0 < C)
    (hMertens : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤
        C / Real.log x)
    (B0 : ℕ) (hB0 : 4096 ≤ B0) (hB0log : 2000 * C ≤ Real.log (B0 : ℝ))
    (z j : ℕ) :
    let Pj := ((primesUpTo z).filter (fun p => B0 < p)).filter
      (fun p : ℕ => FareyBrun.edge (z : ℝ) (j + 1) < (p : ℝ) ∧
        (p : ℝ) ≤ FareyBrun.edge (z : ℝ) j)
    (∑ p ∈ Pj, 4 / (p : ℝ)) ≤ 139 / 50 := by
  intro Pj
  let u : ℝ := max (B0 : ℝ) (FareyBrun.edge (z : ℝ) (j + 1))
  have huB : (B0 : ℝ) ≤ u := le_max_left _ _
  have hB2 : (2 : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast (by omega : 2 ≤ B0)
  have hu2 : (2 : ℝ) ≤ u := hB2.trans huB
  have hu_pos : (0 : ℝ) < u := by linarith only [hu2]
  have hu2_ge : (2 : ℝ) ≤ u ^ 2 := by nlinarith only [hu2]
  have hsub : Pj ⊆ primesUpTo ⌊u ^ 2⌋₊ \ primesUpTo ⌊u⌋₊ := by
    intro p hp
    have hp1 := (Finset.mem_filter.mp hp).1
    have hp2 := (Finset.mem_filter.mp hp).2
    have hprime : p.Prime := (mem_primesUpTo.mp (Finset.mem_filter.mp hp1).1).1
    have hpB : B0 < p := (Finset.mem_filter.mp hp1).2
    have hup : u < (p : ℝ) := max_lt (by exact_mod_cast hpB) hp2.1
    have hedge_sq : FareyBrun.edge (z : ℝ) j = FareyBrun.edge (z : ℝ) (j + 1) ^ 2 := by
      unfold FareyBrun.edge
      rw [← Real.exp_nat_mul]
      congr 1
      rw [pow_succ]
      ring
    have hpu2 : (p : ℝ) ≤ u ^ 2 := by
      have he_le : FareyBrun.edge (z : ℝ) (j + 1) ≤ u := le_max_right _ _
      have he_nonneg : 0 ≤ FareyBrun.edge (z : ℝ) (j + 1) := (Real.exp_pos _).le
      calc
        (p : ℝ) ≤ FareyBrun.edge (z : ℝ) j := hp2.2
        _ = FareyBrun.edge (z : ℝ) (j + 1) ^ 2 := hedge_sq
        _ ≤ u ^ 2 := pow_le_pow_left₀ he_nonneg he_le 2
    rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
    refine ⟨⟨hprime, Nat.le_floor hpu2⟩, ?_⟩
    rintro ⟨_, hple⟩
    have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_pos.le
    have hpR : (p : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hple
    linarith only [hup, hfl, hpR]
  have hsub_incl : primesUpTo ⌊u⌋₊ ⊆ primesUpTo ⌊u ^ 2⌋₊ := by
    intro p hp
    rw [mem_primesUpTo] at hp ⊢
    refine ⟨hp.1, hp.2.trans (Nat.floor_mono (by nlinarith only [hu2]))⟩
  have hsum_le : (∑ p ∈ Pj, 1 / (p : ℝ)) ≤
      primeReciprocalSum ⌊u ^ 2⌋₊ - primeReciprocalSum ⌊u⌋₊ := by
    calc
      ∑ p ∈ Pj, 1 / (p : ℝ)
        ≤ ∑ p ∈ primesUpTo ⌊u ^ 2⌋₊ \ primesUpTo ⌊u⌋₊, 1 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = primeReciprocalSum ⌊u ^ 2⌋₊ - primeReciprocalSum ⌊u⌋₊ := by
          unfold primeReciprocalSum
          rw [Finset.sum_sdiff_eq_sub hsub_incl]
  have hm1 := abs_le.mp (hMertens u hu2)
  have hm2 := abs_le.mp (hMertens (u ^ 2) hu2_ge)
  have hlogB : 0 < Real.log (B0 : ℝ) := Real.log_pos (by linarith only [hB2])
  have hlogu_ge : Real.log (B0 : ℝ) ≤ Real.log u := Real.log_le_log (by linarith only [hB2]) huB
  have hlogu : 0 < Real.log u := hlogB.trans_le hlogu_ge
  have hlogu2 : Real.log (u ^ 2) = 2 * Real.log u := by
    rw [Real.log_pow]
    norm_num
  have hloglog : Real.log (Real.log (u ^ 2)) - Real.log (Real.log u) = Real.log 2 := by
    rw [hlogu2, Real.log_mul (by norm_num) hlogu.ne']
    ring
  have hC1 : C / Real.log u ≤ 1 / 2000 := by
    have h1 := div_le_div_of_nonneg_left hC.le hlogB hlogu_ge
    have h2 : C / Real.log (B0 : ℝ) ≤ 1 / 2000 := by
      rw [div_le_iff₀ hlogB]
      linarith only [hB0log]
    exact h1.trans h2
  have hC2 : C / Real.log (u ^ 2) ≤ 1 / 4000 := by
    rw [hlogu2]
    have : C / (2 * Real.log u) = (1 / 2 : ℝ) * (C / Real.log u) := by ring
    linarith only [this, hC1]
  have hdiff : primeReciprocalSum ⌊u ^ 2⌋₊ - primeReciprocalSum ⌊u⌋₊ ≤
      Real.log 2 + 3 / 4000 := by
    linarith only [hm1.1, hm2.2, hloglog, hC1, hC2]
  have hlog2 : Real.log 2 < 6932 / 10000 := by
    have := Real.log_two_lt_d9
    linarith only [this]
  calc
    ∑ p ∈ Pj, 4 / (p : ℝ) = 4 * ∑ p ∈ Pj, 1 / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 4 * (Real.log 2 + 3 / 4000) := by linarith only [hsum_le, hdiff]
    _ ≤ 139 / 50 := by linarith only [hlog2]

private lemma log_pow40_le_linear (eps : ℝ) (heps : 0 < eps) :
    ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      (9 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 40 ≤ eps ^ 8 * (X : ℝ) := by
  let K : ℝ := (9 : ℝ) ^ 8 * (80 : ℝ) ^ 40 / eps ^ 8
  refine ⟨max 16 (⌈K ^ 2⌉₊ + 1), le_max_left _ _, fun X hX => ?_⟩
  have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast (le_trans (le_max_left _ _) hX)
  have hXpos : (0 : ℝ) < X := by linarith only [hX16]
  have hK2 : K ^ 2 ≤ (X : ℝ) := by
    have h1 : ⌈K ^ 2⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : (⌈K ^ 2⌉₊ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : ⌈K ^ 2⌉₊ ≤ X)
    exact (Nat.le_ceil (K ^ 2)).trans h2
  have hK_le : K ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : K ^ 2 ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hXpos.le]
      norm_num
      exact hK2
    have hKnonneg : 0 ≤ K := by positivity
    nlinarith only [hsq, hKnonneg, Real.rpow_nonneg hXpos.le (1 / 2 : ℝ)]
  have hlog : Real.log (X : ℝ) ≤ 80 * (X : ℝ) ^ (1 / 80 : ℝ) := by
    have h := Real.log_le_rpow_div hXpos.le (by norm_num : (0 : ℝ) < 1 / 80)
    linarith only [h]
  have hlog_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith only [hX16])
  have hpow : (Real.log (X : ℝ)) ^ 40 ≤ (80 : ℝ) ^ 40 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (Real.log (X : ℝ)) ^ 40 ≤ (80 * (X : ℝ) ^ (1 / 80 : ℝ)) ^ 40 :=
        pow_le_pow_left₀ hlog_nonneg hlog 40
      _ = (80 : ℝ) ^ 40 * ((X : ℝ) ^ (1 / 80 : ℝ)) ^ (40 : ℕ) := by rw [mul_pow]
      _ = (80 : ℝ) ^ 40 * (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 80 : ℝ)) 40, ← Real.rpow_mul hXpos.le]
        norm_num
  have hsqrt_mul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
    rw [← Real.rpow_add hXpos]
    norm_num
  have heps8 : 0 < eps ^ 8 := by positivity
  calc
    (9 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 40
      ≤ (9 : ℝ) ^ 8 * ((80 : ℝ) ^ 40 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = eps ^ 8 * (K * (X : ℝ) ^ (1 / 2 : ℝ)) := by
        dsimp [K]
        field_simp [heps8.ne']
    _ ≤ eps ^ 8 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hXpos.le _)) heps8.le
    _ = eps ^ 8 * (X : ℝ) := by rw [hsqrt_mul]

private theorem main_sieve_lower :
    ∃ (c0 : ℝ), (0 : ℝ) < c0 ∧
      ∃ (X0 : ℕ), ∀ (X : ℕ), X0 ≤ X →
        let z : ℕ := X.sqrt.sqrt.sqrt.sqrt.sqrt
        ∀ (n : ℕ), X ≤ n → n ≤ 2 * X → Nat.mod n 6 = 4 →
          c0 * ((X : ℝ) / Real.log (X : ℝ) ^ 4) ≤
            (({m ∈ Finset.range (n + 1) |
              z < m.minFac ∧ z < (m + 2).minFac ∧
              z < (n - m).minFac ∧ z < (n - m + 2).minFac}).card : ℝ) := by
  obtain ⟨C, hC, hMertens⟩ := mertensSecond
  let B0 : ℕ := max 4096 ⌈Real.exp (2000 * C)⌉₊
  have hB0 : 4096 ≤ B0 := le_max_left _ _
  have hB0log : 2000 * C ≤ Real.log (B0 : ℝ) := by
    have h1 : Real.exp (2000 * C) ≤ (B0 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4096 ⌈Real.exp (2000 * C)⌉₊)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  obtain ⟨cE, hcE, hProdLow⟩ := four_prime_product_lower B0 hB0
  let M0 : ℕ := ∏ p ∈ primesUpTo B0, p
  have hM0pos : 0 < M0 :=
    Finset.prod_pos fun p hp => (mem_primesUpTo.mp hp).1.pos
  let c0 : ℝ := cE / (40 * (M0 : ℝ))
  have hc0 : 0 < c0 := by positivity
  obtain ⟨Xlog, hXlog16, hXlog⟩ := log_pow40_le_linear c0 hc0
  let X0 : ℕ := max Xlog (max (8 * M0 + 16) ((B0 + 2) ^ 32))
  refine ⟨c0, hc0, X0, fun X hX => ?_⟩
  intro z n hXn hn2X hn6
  have hz_ge : B0 + 2 ≤ z := le_iter5_sqrt_of_pow_le
    ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hz32 : z ^ 32 ≤ X := iter5_sqrt_pow_le X
  have hz3 : 3 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  have hz1 : 1 ≤ z := by omega
  have hz_le_X : z ≤ X := by
    have h1 : z ≤ z ^ 32 := Nat.le_self_pow (by norm_num) z
    exact h1.trans hz32
  have hX_ge_M0 : 8 * M0 + 16 ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX_ge_log : Xlog ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := hXlog16.trans hX_ge_log
  obtain ⟨m0, hm0_lt, hm0_avoid⟩ :=
    crt_avoid_small_primes n hn6 (primesUpTo B0) (fun p hp => (mem_primesUpTo.mp hp).1)
  let N0 : ℕ := (n - 2 * M0 - 4) / M0
  let A : Finset ℕ := Finset.range N0
  let mfun : ℕ → ℕ := fun k => M0 * (k + 1) + m0
  have hN0_ge : (X : ℝ) / (2 * (M0 : ℝ)) ≤ (N0 : ℝ) := by
    have hnat : X ≤ 2 * M0 * N0 := by
      have hdiv : M0 * N0 + Nat.mod (n - 2 * M0 - 4) M0 = n - 2 * M0 - 4 :=
        Nat.div_add_mod (n - 2 * M0 - 4) M0
      have hmodlt : Nat.mod (n - 2 * M0 - 4) M0 < M0 := Nat.mod_lt _ hM0pos
      have hM0N0 : n ≤ M0 * N0 + 3 * M0 + 4 := by omega
      have h2eq : 2 * M0 * N0 = 2 * (M0 * N0) := by ring
      omega
    have hR : (X : ℝ) ≤ 2 * (M0 : ℝ) * (N0 : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]
    linarith only [hR]
  have hmfun_bounds : ∀ k ∈ A, 2 ≤ mfun k ∧ mfun k + 2 ≤ n := by
    intro k hk
    have hkN : k < N0 := Finset.mem_range.mp hk
    have hMN : M0 * N0 ≤ n - 2 * M0 - 4 := Nat.mul_div_le (n - 2 * M0 - 4) M0
    have hM0ge : 2 ≤ M0 := by
      have h2mem : 2 ∈ primesUpTo B0 := mem_primesUpTo.mpr ⟨Nat.prime_two, by omega⟩
      exact Nat.le_of_dvd hM0pos (Finset.dvd_prod_of_mem _ h2mem)
    constructor
    · dsimp [mfun]
      nlinarith only [hM0ge]
    · dsimp [mfun]
      have hk1 : k + 1 ≤ N0 := hkN
      have hmul : M0 * (k + 1) ≤ M0 * N0 := Nat.mul_le_mul_left M0 hk1
      omega
  let bigPrimes : Finset ℕ := (primesUpTo z).filter (fun p => B0 < p)
  let mBlk : ℕ := FareyBrun.blockCount z
  let P : Fin mBlk → Finset ℕ := fun j =>
    bigPrimes.filter fun p =>
      FareyBrun.edge (z : ℝ) (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge (z : ℝ) j.val
  have hP_prime : ∀ j p, p ∈ P j → p.Prime := fun j p hp =>
    (mem_primesUpTo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have hP_gtB0 : ∀ j p, p ∈ P j → B0 < p := fun j p hp =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hP_disj : Pairwise (fun i j : Fin mBlk => Disjoint (P i) (P j)) := by
    intro i j hne
    refine Finset.disjoint_left.mpr fun p hi hj => ?_
    have hi2 := (Finset.mem_filter.mp hi).2
    have hj2 := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with hlt | hlt
    · exact (not_lt_of_ge (hj2.2.trans (FareyBrun.edge_antitone hz1 (by omega : i.val + 1 ≤ j.val)))) hi2.1
    · exact (not_lt_of_ge (hi2.2.trans (FareyBrun.edge_antitone hz1 (by omega : j.val + 1 ≤ i.val)))) hj2.1
  have hP_cover : Finset.univ.biUnion P = bigPrimes := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hj).1
    · intro hp
      have hpPrime := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1
      have hpLez := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).2
      have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPrime.two_le
      let Q : ℕ → Prop := fun j => FareyBrun.edge (z : ℝ) (j + 1) < (p : ℝ)
      have hmpos : 0 < mBlk := by dsimp [mBlk, FareyBrun.blockCount]; omega
      have hex : ∃ j, Q j := by
        refine ⟨mBlk - 1, ?_⟩
        dsimp [Q]
        rw [Nat.sub_add_cancel hmpos]
        exact (FareyBrun.last_edge hz2).trans_le h2p
      let j := Nat.find hex
      have hlow : Q j := Nat.find_spec hex
      have hjle : j ≤ mBlk - 1 := Nat.find_min' hex (by
        dsimp [Q]
        rw [Nat.sub_add_cancel hmpos]
        exact (FareyBrun.last_edge hz2).trans_le h2p)
      have hupp : (p : ℝ) ≤ FareyBrun.edge (z : ℝ) j := by
        by_cases hj0 : j = 0
        · rw [hj0, FareyBrun.edge]
          simp only [pow_zero, div_one, Real.exp_log (show (0 : ℝ) < z by exact_mod_cast (by omega : 0 < z))]
          exact_mod_cast hpLez
        · have hmin := Nat.find_min hex (show j - 1 < j by omega)
          change ¬ FareyBrun.edge (z : ℝ) (j - 1 + 1) < (p : ℝ) at hmin
          rw [Nat.sub_add_cancel (by omega)] at hmin
          exact le_of_not_gt hmin
      exact Finset.mem_biUnion.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hp, hlow, hupp⟩⟩
  let hit : ℕ → ℕ → Prop := fun p k =>
    p ∣ mfun k ∨ p ∣ mfun k + 2 ∨ p ∣ n - mfun k ∨ p ∣ n - mfun k + 2
  let w : ℕ → ℝ := fun p => ((badRes M0 m0 n p).card : ℝ) / (p : ℝ)
  have hcop_M0 : ∀ p, p.Prime → B0 < p → p.Coprime M0 := by
    intro p hp hpB
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hqP := (mem_primesUpTo.mp hq).1
    have hqLe := (mem_primesUpTo.mp hq).2
    exact (Nat.coprime_primes hp hqP).mpr (by omega)
  have hw_le_four : ∀ p, p.Prime → B0 < p → w p ≤ 4 / (p : ℝ) := by
    intro p hp hpB
    have h4 := card_badRes_le_four M0 m0 n p hp (hcop_M0 p hp hpB)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h4) (by positivity)
  have hw_bounds : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p < 1 := by
    intro j p hp
    have hpr := hP_prime j p hp
    have hgt := hP_gtB0 j p hp
    have hw4 := hw_le_four p hpr hgt
    have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by omega : 4096 ≤ p)
    refine ⟨by dsimp [w]; positivity, ?_⟩
    have hlt : 4 / (p : ℝ) < 1 := (div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR])
    exact hw4.trans_lt hlt
  let r : Fin mBlk → ℕ := fun j => 4 + j.val
  have hblock_sum : ∀ j : Fin mBlk, ∑ p ∈ P j, w p ≤ 139 / 50 := by
    intro j
    calc
      ∑ p ∈ P j, w p ≤ ∑ p ∈ P j, 4 / (p : ℝ) :=
        Finset.sum_le_sum fun p hp => hw_le_four p (hP_prime j p hp) (hP_gtB0 j p hp)
      _ ≤ 139 / 50 := block_recip_sum_le hC hMertens B0 hB0 hB0log z j.val
  have hblock_prod : ∀ j : Fin mBlk, Real.exp (-(2785 / 1000 : ℝ)) ≤ ∏ p ∈ P j, (1 - w p) := by
    intro j
    have hpos : ∀ p ∈ P j, 0 < 1 - w p := fun p hp => sub_pos.mpr (hw_bounds j p hp).2
    have hprod_pos : 0 < ∏ p ∈ P j, (1 - w p) := Finset.prod_pos hpos
    rw [← Real.exp_log hprod_pos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    have hterm : ∀ p ∈ P j, -(1024 / 1023 : ℝ) * w p ≤ Real.log (1 - w p) := by
      intro p hp
      have hpr := hP_prime j p hp
      have hgt := hP_gtB0 j p hp
      have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by omega : 4096 ≤ p)
      have hw4 := hw_le_four p hpr hgt
      have hw_small : w p ≤ 1 / 1024 := by
        calc
          w p ≤ 4 / (p : ℝ) := hw4
          _ ≤ 4 / 4096 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
          _ = 1 / 1024 := by norm_num
      have h1sub : (1023 / 1024 : ℝ) ≤ 1 - w p := by linarith only [hw_small]
      have h1pos : 0 < 1 - w p := by linarith only [h1sub]
      have hinv : (1 - w p)⁻¹ ≤ 1024 / 1023 := by
        rw [inv_le_iff_one_le_mul₀ h1pos]
        linarith only [h1sub]
      have hlog := Real.one_sub_inv_le_log_of_pos h1pos
      have hdiff : -(1024 / 1023 : ℝ) * w p ≤ 1 - (1 - w p)⁻¹ := by
        have hid : 1 - (1 - w p)⁻¹ = -(w p * (1 - w p)⁻¹) := by
          field_simp [h1pos.ne']
          ring
        rw [hid]
        have hm := mul_le_mul_of_nonneg_left hinv (hw_bounds j p hp).1
        linarith only [hm]
      exact hdiff.trans hlog
    calc
      -(2785 / 1000 : ℝ) ≤ -(1024 / 1023 : ℝ) * (139 / 50 : ℝ) := by norm_num
      _ ≤ -(1024 / 1023 : ℝ) * ∑ p ∈ P j, w p := by
        have := hblock_sum j
        nlinarith only [this]
      _ = ∑ p ∈ P j, -(1024 / 1023 : ℝ) * w p := by rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ P j, Real.log (1 - w p) := Finset.sum_le_sum hterm
  have htail : (∑ j : Fin mBlk,
      ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
        (∏ p ∈ P j, (1 - w p))) ≤ 49 / 100 := by
    have hterm : ∀ j : Fin mBlk,
        ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
          (∏ p ∈ P j, (1 - w p)) ≤
          ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (164 / 10 : ℝ) *
            (1 / 14 : ℝ) ^ j.val := by
      intro j
      have hdeg : 2 * r j + 1 = 9 + 2 * j.val := by dsimp [r]; omega
      rw [hdeg]
      have hnum : (∑ p ∈ P j, w p) ^ (9 + 2 * j.val) / ((9 + 2 * j.val).factorial : ℝ) ≤
          (139 / 50 : ℝ) ^ (9 + 2 * j.val) / ((9 + 2 * j.val).factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun p hp => (hw_bounds j p hp).1)
            (hblock_sum j) _) (by positivity)
      have hdiv := div_le_div₀ (by positivity) hnum (Real.exp_pos _) (hblock_prod j)
      have hdiv2 : ((139 / 50 : ℝ) ^ (9 + 2 * j.val) / ((9 + 2 * j.val).factorial : ℝ)) /
          Real.exp (-(2785 / 1000 : ℝ)) =
          ((139 / 50 : ℝ) ^ (9 + 2 * j.val) / ((9 + 2 * j.val).factorial : ℝ)) *
            Real.exp (2785 / 1000 : ℝ) := by
        rw [Real.exp_neg, div_inv_eq_mul]
      rw [hdiv2] at hdiv
      calc
        _ ≤ ((139 / 50 : ℝ) ^ (9 + 2 * j.val) / ((9 + 2 * j.val).factorial : ℝ)) *
              Real.exp (2785 / 1000 : ℝ) := hdiv
        _ ≤ (((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (1 / 14 : ℝ) ^ j.val) *
              (164 / 10 : ℝ) :=
            mul_le_mul (tail_term_bound j.val) exp_2785_le (Real.exp_pos _).le (by positivity)
        _ = ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (164 / 10 : ℝ) *
              (1 / 14 : ℝ) ^ j.val := by ring
    calc
      _ ≤ ∑ j : Fin mBlk, ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) *
            (164 / 10 : ℝ) * (1 / 14 : ℝ) ^ j.val := Finset.sum_le_sum fun j _ => hterm j
      _ = ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (164 / 10 : ℝ) *
            ∑ j ∈ Finset.range mBlk, (1 / 14 : ℝ) ^ j := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 14 : ℝ) ^ j) mBlk]
      _ ≤ ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (164 / 10 : ℝ) * (14 / 13 : ℝ) :=
          mul_le_mul_of_nonneg_left (geom_14_sum_le mBlk) (by positivity)
      _ ≤ 49 / 100 := by
          have h9 : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
          rw [h9]
          norm_num
  have hround : ∀ k : Fin mBlk → ℕ, (∀ j, k j ≤ 2 * r j + 1) →
      ∃ E : ℝ, ((choices P k).card : ℝ) * E ≤ (z : ℝ) ^ 28 ∧
        ∀ f ∈ choices P k,
          |intersectionCount A hit (selected f) - (N0 : ℝ) * ∏ j, ∏ p ∈ f j, w p| ≤ E := by
    intro k hk
    refine ⟨(z : ℝ) ^ 6, ?_, ?_⟩
    · have hW : ∀ f ∈ choices P k, selectedProduct f ≤ z ^ 22 := by
        intro f hf
        have hR := rank_22_support P hP_disj (by exact_mod_cast hz1)
          (fun j p hp => (Finset.mem_filter.mp hp).2.2) k hk hf
        exact_mod_cast hR
      have hcard := choices_card_le_of_product_le P hP_prime hP_disj k (z ^ 22) hW
      have hcardR : ((choices P k).card : ℝ) ≤ (z : ℝ) ^ 22 := by exact_mod_cast hcard
      calc
        ((choices P k).card : ℝ) * (z : ℝ) ^ 6 ≤ (z : ℝ) ^ 22 * (z : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = (z : ℝ) ^ 28 := by ring
    · intro f hf
      let s := selected f
      let d := ∏ p ∈ s, p
      have hs_prime : ∀ p ∈ s, p.Prime := selected_primes hP_prime hf
      have hs_gtB0 : ∀ p ∈ s, B0 < p := by
        intro p hp
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
        exact hP_gtB0 j p ((mem_choices.mp hf j).1 hpj)
      have hd_pos : 0 < d := selectedProduct_pos hP_prime hf
      have : NeZero d := ⟨hd_pos.ne'⟩
      let S := crtSet s hs_prime (badRes M0 m0 n)
      have hcnt_eq : intersectionCount A hit s =
          (((A.filter (fun u : ℕ => ((u : ℕ) : ZMod d) ∈ S)).card : ℕ) : ℝ) := by
        unfold intersectionCount
        congr 1
        refine congrArg Finset.card ?_
        ext u
        simp only [Finset.mem_filter]
        refine and_congr_right fun hu => ?_
        have hle : M0 * (u + 1) + m0 ≤ n := by
          have hb := (hmfun_bounds u hu).2
          dsimp [mfun] at hb
          omega
        dsimp only [S, crtSet]
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hhit p hp
          have hp0 : p ≠ 0 := (hs_prime p hp).ne_zero
          have hmem := (hit_iff_mem_badRes M0 m0 n p u hp0 hle).mp (hhit p hp)
          simpa only [map_natCast] using hmem
        · intro hcrt p hp
          have hp0 : p ≠ 0 := (hs_prime p hp).ne_zero
          have hmem : (u : ZMod p) ∈ badRes M0 m0 n p := by
            simpa only [map_natCast] using hcrt p hp
          exact (hit_iff_mem_badRes M0 m0 n p u hp0 hle).mpr hmem
      have hScard : S.card = ∏ p ∈ s, (badRes M0 m0 n p).card :=
        card_crtSet s hs_prime (badRes M0 m0 n)
      have hprod_w : (∏ j : Fin mBlk, ∏ p ∈ f j, w p) = (S.card : ℝ) / (d : ℝ) := by
        have hdisj_f : Pairwise (fun i j : Fin mBlk => Disjoint (f i) (f j)) := by
          intro i j hij
          exact Finset.disjoint_left.mpr fun p hpi hpj =>
            Finset.disjoint_left.mp (hP_disj hij)
              ((mem_choices.mp hf i).1 hpi) ((mem_choices.mp hf j).1 hpj)
        have hs_prod : (∏ j : Fin mBlk, ∏ p ∈ f j, w p) = ∏ p ∈ s, w p := by
          dsimp [s, selected]
          rw [Finset.prod_biUnion]
          intro i _ j _ hij
          exact hdisj_f hij
        rw [hs_prod, hScard]
        dsimp [w, d]
        rw [Finset.prod_div_distrib]
        push_cast
        rfl
      have hdisc : |intersectionCount A hit s - (N0 : ℝ) * ∏ j, ∏ p ∈ f j, w p| ≤ (S.card : ℝ) := by
        rw [hcnt_eq, hprod_w]
        have hmul : (N0 : ℝ) * ((S.card : ℝ) / (d : ℝ)) = (N0 : ℝ) * (S.card : ℝ) / (d : ℝ) := by
          ring
        rw [hmul]
        exact abs_card_range_zmod_mem_sub_local d N0 S
      have hS_le_z6 : (S.card : ℝ) ≤ (z : ℝ) ^ 6 := by
        have hS4 : S.card ^ 4 ≤ d := by
          rw [hScard]
          dsimp [d]
          rw [← Finset.prod_pow]
          refine Finset.prod_le_prod fun p hp => ?_
          have h4 := card_badRes_le_four M0 m0 n p (hs_prime p hp)
            (hcop_M0 p (hs_prime p hp) (hs_gtB0 p hp))
          have h256 : 256 ≤ p := by
            have := hs_gtB0 p hp
            omega
          calc
            (badRes M0 m0 n p).card ^ 4 ≤ 4 ^ 4 := Nat.pow_le_pow_left h4 4
            _ = 256 := by norm_num
            _ ≤ p := h256
        have hd_le : d ≤ z ^ 22 := by
          change selectedProduct f ≤ z ^ 22
          have hR := rank_22_support P hP_disj (by exact_mod_cast hz1)
            (fun j p hp => (Finset.mem_filter.mp hp).2.2) k hk hf
          exact_mod_cast hR
        have hS4_le : S.card ^ 4 ≤ (z ^ 6) ^ 4 := by
          calc
            S.card ^ 4 ≤ d := hS4
            _ ≤ z ^ 22 := hd_le
            _ ≤ z ^ 24 := Nat.pow_le_pow_right (by omega) (by norm_num)
            _ = (z ^ 6) ^ 4 := by ring
        have hSnat : S.card ≤ z ^ 6 := by
          by_contra hgt
          have hlt : z ^ 6 < S.card := by omega
          have hpowlt : (z ^ 6) ^ 4 < S.card ^ 4 := Nat.pow_lt_pow_left hlt (by norm_num)
          omega
        exact_mod_cast hSnat
      exact hdisc.trans hS_le_z6
  have hsieve := FareyBrun.finite_block_lower A P hit r w (N0 : ℝ) ((z : ℝ) ^ 28) (49 / 100 : ℝ)
    (Nat.cast_nonneg N0) hw_bounds htail hround
  have hprod_all : (∏ j : Fin mBlk, ∏ p ∈ P j, (1 - w p)) =
      ∏ p ∈ bigPrimes, (1 - w p) := by
    rw [← hP_cover, Finset.prod_biUnion]
    intro i _ j _ hij
    exact hP_disj hij
  have hprod_ge : cE / (Real.log (X : ℝ)) ^ 4 ≤ ∏ p ∈ bigPrimes, (1 - w p) := by
    have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hlogX : Real.log (z : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) (by exact_mod_cast hz_le_X)
    calc
      cE / (Real.log (X : ℝ)) ^ 4 ≤ cE / (Real.log (z : ℝ)) ^ 4 :=
        div_le_div_of_nonneg_left hcE.le (pow_pos hlogz 4) (pow_le_pow_left₀ hlogz.le hlogX 4)
      _ ≤ ∏ p ∈ bigPrimes, (1 - 4 / (p : ℝ)) := hProdLow z hz3
      _ ≤ ∏ p ∈ bigPrimes, (1 - w p) := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro p hp
          have hgt := (Finset.mem_filter.mp hp).2
          have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by omega : 4096 ≤ p)
          exact sub_nonneg.mpr ((div_le_one (by linarith only [hpR])).mpr (by linarith only [hpR]))
        · intro p hp
          have hpr := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1
          have hgt := (Finset.mem_filter.mp hp).2
          linarith only [hw_le_four p hpr hgt]
  have h1sub : (1 / 10 : ℝ) ≤ 1 - (49 / 100 : ℝ) * Real.exp (49 / 100 : ℝ) := by
    linarith only [exp_049_le]
  have hmain : 2 * (c0 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 4)) ≤
      (N0 : ℝ) * ((∏ j : Fin mBlk, ∏ p ∈ P j, (1 - w p)) *
        (1 - (49 / 100 : ℝ) * Real.exp (49 / 100 : ℝ))) := by
    rw [hprod_all]
    have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hprod_nonneg : 0 ≤ cE / (Real.log (X : ℝ)) ^ 4 := by positivity
    calc
      2 * (c0 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 4))
        = ((X : ℝ) / (2 * (M0 : ℝ))) * ((cE / (Real.log (X : ℝ)) ^ 4) * (1 / 10 : ℝ)) := by
          dsimp [c0]
          field_simp [hM0pos.ne', hlogX.ne']
          ring
      _ ≤ (N0 : ℝ) * ((∏ p ∈ bigPrimes, (1 - w p)) *
            (1 - (49 / 100 : ℝ) * Real.exp (49 / 100 : ℝ))) := by
          refine mul_le_mul hN0_ge
            (mul_le_mul hprod_ge h1sub (by norm_num) (hprod_nonneg.trans hprod_ge))
            (by positivity) (Nat.cast_nonneg N0)
  have herr : (1 + 2 * (Fintype.card (Fin mBlk) : ℝ)) * (z : ℝ) ^ 28 ≤
      c0 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 4) := by
    have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
      have h3 : Real.exp 1 ≤ (X : ℝ) := by
        have hX16R : (16 : ℝ) ≤ X := by exact_mod_cast hX16
        linarith only [Real.exp_one_lt_d9, hX16R]
      have h := Real.log_le_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at h
    have hlogX : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge1]
    have hmBlk_le : (1 + 2 * (Fintype.card (Fin mBlk) : ℝ)) ≤ 9 * Real.log (X : ℝ) := by
      rw [Fintype.card_fin]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith only [this]
      have hlogz_le : Real.log (z : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) (by exact_mod_cast hz_le_X)
      have hceil : (⌈Real.log (z : ℝ) / Real.log 2⌉₊ : ℝ) ≤ Real.log (z : ℝ) / Real.log 2 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hdiv2 : Real.log (z : ℝ) / Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
        calc
          Real.log (z : ℝ) / Real.log 2 ≤ Real.log (X : ℝ) / (1 / 2 : ℝ) :=
            div_le_div₀ hlogX.le hlogz_le (by norm_num) hlog2
          _ = 2 * Real.log (X : ℝ) := by ring
      have hmR : (mBlk : ℝ) = (⌈Real.log (z : ℝ) / Real.log 2⌉₊ : ℝ) + 1 := by
        dsimp [mBlk, FareyBrun.blockCount]
        push_cast
        rfl
      linarith only [hmR, hceil, hdiv2, hlogX_ge1]
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hlogX 4)]
    have h1 : (1 + 2 * (Fintype.card (Fin mBlk) : ℝ)) * (z : ℝ) ^ 28 * (Real.log (X : ℝ)) ^ 4 ≤
        9 * (Real.log (X : ℝ)) ^ 5 * (z : ℝ) ^ 28 := by
      have hm := mul_le_mul_of_nonneg_right hmBlk_le (by positivity : 0 ≤ (z : ℝ) ^ 28 * (Real.log (X : ℝ)) ^ 4)
      linarith only [hm]
    refine h1.trans ?_
    have h8 : (9 * (Real.log (X : ℝ)) ^ 5 * (z : ℝ) ^ 28) ^ 8 ≤ (c0 * (X : ℝ)) ^ 8 := by
      have hz32R : (z : ℝ) ^ 32 ≤ (X : ℝ) := by exact_mod_cast hz32
      have hlog40 := hXlog X hX_ge_log
      calc
        (9 * (Real.log (X : ℝ)) ^ 5 * (z : ℝ) ^ 28) ^ 8
          = (9 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 40 * ((z : ℝ) ^ 32) ^ 7 := by ring
        _ ≤ (c0 ^ 8 * (X : ℝ)) * (X : ℝ) ^ 7 :=
          mul_le_mul hlog40 (pow_le_pow_left₀ (by positivity) hz32R 7) (by positivity) (by positivity)
        _ = (c0 * (X : ℝ)) ^ 8 := by ring
    by_contra hlt
    push Not at hlt
    have hpowlt : (c0 * (X : ℝ)) ^ 8 < (9 * (Real.log (X : ℝ)) ^ 5 * (z : ℝ) ^ 28) ^ 8 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith only [h8, hpowlt]
  have hcard_inj : (A.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card ≤
      ({m ∈ Finset.range (n + 1) |
        z < m.minFac ∧ z < (m + 2).minFac ∧
        z < (n - m).minFac ∧ z < (n - m + 2).minFac}).card := by
    have hinj : Function.Injective mfun := by
      intro k1 k2 heq
      dsimp [mfun] at heq
      have h1 : M0 * (k1 + 1) = M0 * (k2 + 1) := Nat.add_right_cancel heq
      have h2 : k1 + 1 = k2 + 1 := Nat.eq_of_mul_eq_mul_left hM0pos h1
      omega
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hkA : k ∈ A := (Finset.mem_filter.mp hk).1
    have hnohit : ∀ j p, p ∈ P j → ¬ hit p k := (Finset.mem_filter.mp hk).2
    have hmb := hmfun_bounds k hkA
    have hnot_dvd : ∀ p, p.Prime → p ≤ z → ¬ hit p k := by
      intro p hp hpz
      by_cases hpB : p ≤ B0
      · have hpmem : p ∈ primesUpTo B0 := mem_primesUpTo.mpr ⟨hp, hpB⟩
        have hpdvd : p ∣ M0 := Finset.dvd_prod_of_mem _ hpmem
        have hM0z : (M0 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M0 p).mpr hpdvd
        have havoid := hm0_avoid p hpmem
        intro hhit
        have hle_m : M0 * (k + 1) + m0 ≤ n := by
          have hb := hmb.2
          dsimp [mfun] at hb
          omega
        have hmem := (hit_iff_mem_badRes M0 m0 n p k hp.ne_zero hle_m).mp hhit
        simp only [badRes, hp.ne_zero, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
          true_and, hM0z, zero_mul, zero_add] at hmem
        rcases hmem with h | h | h | h
        · exact havoid.1 h
        · exact havoid.2.1 h
        · exact havoid.2.2.1 h
        · exact havoid.2.2.2 h
      · have hpbig : p ∈ bigPrimes :=
          Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hp, hpz⟩, by omega⟩
        rw [← hP_cover] at hpbig
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hpbig
        exact hnohit j p hpj
    have hminfac_gt : ∀ a : ℕ, 2 ≤ a → (∀ p, p.Prime → p ≤ z → ¬ p ∣ a) → z < a.minFac := by
      intro a ha hnd
      by_contra hle
      have hp : a.minFac.Prime := Nat.minFac_prime (by omega)
      exact hnd a.minFac hp (by omega) (Nat.minFac_dvd a)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · exact hminfac_gt (mfun k) hmb.1 (fun p hp hpz hd => hnot_dvd p hp hpz (Or.inl hd))
    · exact hminfac_gt (mfun k + 2) (by omega)
        (fun p hp hpz hd => hnot_dvd p hp hpz (Or.inr (Or.inl hd)))
    · exact hminfac_gt (n - mfun k) (by omega)
        (fun p hp hpz hd => hnot_dvd p hp hpz (Or.inr (Or.inr (Or.inl hd))))
    · exact hminfac_gt (n - mfun k + 2) (by omega)
        (fun p hp hpz hd => hnot_dvd p hp hpz (Or.inr (Or.inr (Or.inr hd))))
  have hcardR : ((A.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card : ℝ) ≤
      (({m ∈ Finset.range (n + 1) |
        z < m.minFac ∧ z < (m + 2).minFac ∧
        z < (n - m).minFac ∧ z < (n - m + 2).minFac}).card : ℝ) := by
    exact_mod_cast hcard_inj
  have hsieve' : (N0 : ℝ) * ((∏ j : Fin mBlk, ∏ p ∈ P j, (1 - w p)) *
      (1 - (49 / 100 : ℝ) * Real.exp (49 / 100 : ℝ))) -
      (1 + 2 * (Fintype.card (Fin mBlk) : ℝ)) * (z : ℝ) ^ 28 ≤
      ((A.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card : ℝ) := by
    convert hsieve
  linarith only [hmain, herr, hsieve', hcardR]

end

end Taskdd261e94

theorem Conjectures.Cuts.Taskdd261e94b6e5103ded88278b : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ (x3 : ℕ),         x2 ≤ x3 →           have x5 : ℕ := x3.sqrt.sqrt.sqrt.sqrt.sqrt;           ∀ (x6 : ℕ), x3 ≤ x6 → x6 ≤ (2 : ℕ) * x3 → x6.mod (6 : ℕ) = (4 : ℕ) → x1 * (↑x3 / Real.log ↑x3 ^ (4 : ℕ)) ≤ ↑{x10 ∈ Finset.range (x6 + (1 : ℕ)) | x5 < x10.minFac ∧ x5 < (x10 + (2 : ℕ)).minFac ∧ x5 < (x6 - x10).minFac ∧ x5 < (x6 - x10 + (2 : ℕ)).minFac}.card) :=
  Taskdd261e94.main_sieve_lower
