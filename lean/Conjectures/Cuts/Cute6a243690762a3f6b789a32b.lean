import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

-- child 1 zh: 在截断平方网格的每一格，用左端点严格截断的素数倒数和认证右端点所需的下界。
-- child 1 en: On each clipped square grid cell certify the lower envelope at the right endpoint against the prime sum at the left.
-- child 2 zh: 在同一网格，用左端点的双对数与右端点的误差项认证右端点严格截断的素数倒数和上界。
-- child 2 en: Bound the right endpoint prime sum by the left endpoint iterated logarithm and the right endpoint error allowance.

theorem Conjectures.Cuts.Cute6a243690762a3f6b789a32b
    (lower : ∀ k : ℕ,
      let a := max (Real.exp 10) (((k : ℝ) / 64)^2)
      let b := min ((10 : ℝ)^12) ((((k : ℝ) + 1) / 64)^2)
      a ≤ b → Real.log (Real.log b) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) - 2964e-9 / Real.log b ≤ (∑ p ∈ (Finset.range ⌈a⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)))
    (upper : ∀ k : ℕ,
      let a := max (Real.exp 10) (((k : ℝ) / 64)^2)
      let b := min ((10 : ℝ)^12) ((((k : ℝ) + 1) / 64)^2)
      a ≤ b → (∑ p ∈ (Finset.range ⌈b⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log a) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) + 2 / (Real.sqrt b * Real.log b)) : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  intro M x hx htop
  have he : 1 < Real.exp (10 : ℝ) := by
    exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hxpos : 0 < x := (zero_lt_one.trans he).trans hx
  let k := ⌊64 * Real.sqrt x⌋₊
  let a := max (Real.exp 10) (((k : ℝ) / 64)^2)
  let b := min ((10 : ℝ)^12) ((((k : ℝ) + 1) / 64)^2)
  have hfloor : (k : ℝ) ≤ 64 * Real.sqrt x := Nat.floor_le (by positivity)
  have hnext : 64 * Real.sqrt x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hax : a ≤ x := by
    apply max_le hx.le
    calc
      _ ≤ (Real.sqrt x)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hfloor]) 2
      _ = x := Real.sq_sqrt hxpos.le
  have hxb : x ≤ b := by
    apply le_min htop
    calc
      x = (Real.sqrt x)^2 := (Real.sq_sqrt hxpos.le).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [hnext]) 2
  have ha : 1 < a := he.trans_le (le_max_left _ _)
  have hla := Real.log_pos ha
  have hlax := Real.log_le_log (zero_lt_one.trans ha) hax
  have hlx := hla.trans_le hlax
  have hlxb := Real.log_le_log hxpos hxb
  let S := fun y : ℝ => ∑ p ∈ (Finset.range ⌈y⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  have hmono : Monotone S := by
    intro u v huv
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.ceil_mono huv))
    · intro p _ _
      positivity
  have hL : Real.log (Real.log b) + M - 2964e-9 / Real.log b ≤ S a := lower k (hax.trans hxb)
  have hU : S b ≤ Real.log (Real.log a) + M + 2 / (Real.sqrt b * Real.log b) := upper k (hax.trans hxb)
  change Real.log (Real.log x) + M - 2964e-9 / Real.log x ≤ S x ∧
    S x ≤ Real.log (Real.log x) + M + 2 / (Real.sqrt x * Real.log x)
  constructor
  · have hlog := Real.log_le_log hlx hlxb
    have herr := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2964e-9) hlx hlxb
    linarith only [hlog, herr, hL, hmono hax]
  · have hlog := Real.log_le_log hla hlax
    have hden : Real.sqrt x * Real.log x ≤ Real.sqrt b * Real.log b :=
      mul_le_mul (Real.sqrt_le_sqrt hxb) hlxb hlx.le (Real.sqrt_nonneg _)
    have herr := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (mul_pos (Real.sqrt_pos.2 hxpos) hlx) hden
    linarith only [hmono hxb, hU, hlog, herr]
