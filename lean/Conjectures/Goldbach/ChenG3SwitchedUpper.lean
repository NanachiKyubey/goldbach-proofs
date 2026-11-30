import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve

/-!
# Major-arc estimates for the prime logarithmic sum

The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).

The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
It is specialized to the declarations required for the small-modulus estimate and
ported from toolchain 4.34.1 to the version locked by this repository.
-/

section

-- Source module: CharacterErrors
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0

end LargePrimeGaps
end OAI

-- Source module: ConductorBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(Real.log x)^(-A)

theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) _),one_mul] using h

end LargePrimeGaps
end OAI

-- Source module: LogParameters
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
noncomputable def poleRemovedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction

noncomputable def primeLogDerivativeRegular {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s

theorem poleRemovedL_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ

theorem poleRemovedL_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

theorem primeLogDerivativeRegular_analyticAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : poleRemovedL χ s ≠ 0) :
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s := by
  have h := (poleRemovedL_differentiable χ).analyticAt s
  exact h.deriv.neg.div h hs

theorem primeLogDerivativeRegular_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    primeLogDerivativeRegular χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ = 1
  · subst χ
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) = _
    field_simp
    ring
  · simp [primeLogDerivativeRegular, poleRemovedL, hχ]

end LargePrimeGaps
end OAI

-- Source module: DirichletGrowth
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))

lemma discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf

lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg

open Finset
lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz

lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)

noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t

lemma measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)

noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s

lemma regularSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))

lemma regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  have hint : (∫ t in Ioi (1:ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1))) =
      ∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) :=
    setIntegral_congr_fun measurableSet_Ioi (fun {t} ht => he t ht)
  rw [hint,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring

lemma sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]

lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (Finset.Ioc 1 N) : Finset ℕ) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [Nat.cast_one, Complex.ofReal_natCast, Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring

lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp

lemma regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring

lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
      (Real.rpow_nonneg N.cast_nonneg _)

lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le

lemma regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring

lemma regularSeries_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := Nat.le_ceil B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring

def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

lemma positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]

lemma positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]

lemma sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]

lemma LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]

lemma discrepancy_character_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊

lemma discrepancy_constant_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have := Nat.lt_floor_add_one t
  linarith

lemma regularSeries_character_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (show IsOpen {z : ℂ | 0 < z.re} from isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs

lemma LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  rw [regularSeries_character_eq hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring

lemma regularSeries_deriv_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := Complex.re_le_norm (s-z)
    rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularSeries_differentiableAt hD (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K*((D+1)*(‖z‖+2))^(2*ε) := h f c D hf0 hf hc hD hb z hzR
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
  convert hder using 1
  ring

end LargePrimeGaps
end OAI

-- Source module: TaylorBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M)
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl

lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := Finset.sum_le_sum (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith

noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re

lemma signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs := (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Complex.abs_re_le_norm _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp

lemma signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,Complex.ofReal_re]

lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,Complex.sub_re]

open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Complex.nonneg_iff.mp h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr

open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1

open scoped ComplexOrder in
set_option maxHeartbeats 800000 in
lemma signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]

lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  let N : ℕ := ⌈60*Real.log Q⌉₊
  have hNlo : 60*Real.log Q ≤ (N:ℝ) := Nat.le_ceil _
  have hNhi : (N:ℝ) < 60*Real.log Q+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : Real.log (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (5/6:ℝ)*(N:ℝ)) := by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ Real.exp (Real.log Q*(-10)) := by
        apply Real.exp_le_exp.mpr
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (Real.rpow_def_of_pos hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q⁻¹ := Real.rpow_neg_one Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*Real.log z ≤ ε := by
      have := Real.log_le_sub_one_of_pos hz0
      linarith
    calc
      _ = Real.exp (Real.log z*(N:ℝ)) := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z+(Real.log Q)*ε) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith

open Complex Filter Topology Finset Set MeasureTheory
noncomputable def zetaRegular : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1

lemma zetaRegular_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaRegular s :=
  regularSeries_differentiableAt zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs

lemma zetaRegular_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
    zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs,LSeries_positiveCoefficients]
  rw [show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]

lemma poleRemovedZeta_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (show IsOpen {z : ℂ | 0 < z.re} from isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*zetaRegular s+1 := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs

lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h

lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring

lemma closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := Complex.re_le_norm ((2:ℂ)-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith

lemma zetaRegular_norm_le_seventeen {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have h := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

lemma LFunction_norm_polynomial {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) q]

noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s

lemma regularizedZetaProduct_differentiableOn {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (show IsOpen {z : ℂ | 0 < z.re} from isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hd := (Complex.differentiableOn_dslope hs).mpr hP
  have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
    fun s hs => (zetaRegular_differentiableAt hs).differentiableWithinAt
  exact (hz.mul hP).add hd

lemma regularizedZetaProduct_eq {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring

lemma regularizedZetaProduct_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B := by
  have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) : 0 < s.re := by
    have := (closedBall_two_re_norm hs).1
    linarith
  have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B := by
    have hsub : Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ) := by
      intro z hz
      have hdist := dist_triangle z s (2:ℂ)
      have hz' := Metric.mem_closedBall.mp hz
      have hs' := Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1; ring
  have hone : (1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
    by_cases hs1 : s = 1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd := (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((show IsOpen {z : ℂ | 0 < z.re} from isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (regularizedZetaProduct_differentiableOn hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖ := norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring

open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)

lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f := fun _ => rfl

lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]

lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]

lemma primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1 := by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]

lemma primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]

lemma arithmetic_convolution_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))

noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  ArithmeticFunction.zeta * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))

lemma biquadraticCoefficients_multiplicative {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (biquadraticCoefficients χ ψ).IsMultiplicative := by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))

lemma biquadraticCoefficients_comm {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [ArithmeticFunction.pmul_comm]
  ring

lemma biquadratic_prime_zero {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [primePower_character χ hp, hχ,primePower_one hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h

lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*ArithmeticFunction.zeta*
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadratic_prime_neg_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) := by
    intro k
    rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      ArithmeticFunction.zeta := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*ArithmeticFunction.zeta = χ.zetaMul*χ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(biquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization] using
      Finset.prod_nonneg (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)

end LargePrimeGaps
end OAI

-- Source module: SiegelBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]

lemma regularSeries_im_zero {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 := by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0 := by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [Complex.mul_im,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,Complex.mul_im,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,Complex.mul_im,hc,he]

lemma quadratic_LFunction_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]

lemma LSeries_character_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs

lemma LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]

lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,ArithmeticFunction.LSeries_mul' hz
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]

open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Complex.pos_iff.mp hp).1
  rw [Complex.mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2

lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hn : 0≤(χ.LFunction 1).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using he.symm
  · simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one

lemma quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)

end
section
open Complex Finset ArithmeticFunction
noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)

lemma changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h

lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]

lemma productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (productCharacter χ ψ)^2=1 := by
  simp [productCharacter,mul_pow,←map_pow,hχ,hψ]

lemma productCharacter_ne_one_of_levels_ne {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    productCharacter χ ψ≠1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc

lemma productCharacter_toArithmeticFunction {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [ArithmeticFunction.pmul_apply]
    simp [toArithmeticFunction,hn,productCharacter_apply]

end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
      ←haP s hs,hR]
    simp only [Complex.ofReal_re]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,Complex.sub_re,hR,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [Complex.ofReal_one,Complex.ofReal_re]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n := by
    apply (signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring

lemma zeta_re_neg_near_one {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0 := by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (Complex.re_le_norm (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,Complex.sub_re,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith

end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]

lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
      (LSeries_character_summable ψ hs)) (LSeries_character_summable (productCharacter χ ψ) hs)

lemma LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s) := by
  have hz := LSeries_zeta_complex_summable hs
  have hχ := LSeries_character_summable χ hs
  have hψ := LSeries_character_summable ψ hs
  have hp := LSeries_character_summable (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ) hp,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ,
    ArithmeticFunction.LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
    LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
    LSeries_character_eq (productCharacter χ ψ) hs]
  ring

lemma quadratic_residue_lower_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [Complex.mul_re,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (Complex.re_le_norm _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one)

lemma biquadratic_norm_bound {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : productCharacter χ ψ≠1)
    {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2 := by
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg q
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg r
  have hp' := LFunction_norm_polynomial hp hs
  simp only [Nat.cast_mul] at hp'
  calc
    _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)) := by
      simp only [norm_mul]
      gcongr
      · exact LFunction_norm_polynomial hχ hs
      · exact LFunction_norm_polynomial hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]

lemma biquadratic_residue_lower_of_root {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 := fun s hs => biquadratic_norm_bound hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
  have hip : ((productCharacter ψ χ).LFunction 1).im=0 := by
    simpa using quadratic_LFunction_im hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,Complex.mul_im,hiψ,hiχ,hip]
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (Complex.re_le_norm (P 1))
  simpa only [P,norm_mul] using this

lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := LFunction_norm_small_power (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (Real.rpow_pos_of_pos hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := Nat.cast_nonneg r; linarith
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : productCharacter ψ χ≠1 :=
      productCharacter_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [Real.mul_rpow hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := Real.rpow_pos_of_pos hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←Real.rpow_add hQ0]; congr 1; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)) := by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩

lemma finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)

lemma LFunction_one_finite_lower (N : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((Finset.univ : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)

theorem quadratic_siegel {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  obtain ⟨c,Q₀,hc,hcb⟩ := quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩ := LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := Nat.le_ceil Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))

end LargePrimeGaps
end OAI

-- Source module: ZeroFreeBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)

lemma characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp

lemma characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    characterMean χ=0 := by simp [characterMean,char_sum_range_zero hχ]

lemma discrepancy_characterMean_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) t‖≤2*q+3 := by
  let c := characterMean χ
  have hc : ‖c‖≤1 := characterMean_norm_le χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c) := by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
    have := Nat.lt_floor_add_one t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,Nat.card_Icc,
      Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (q:ℝ)*2+2+1 := by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring

lemma LFunction_regularSeries_characterMean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s = regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1) := by
  rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => discrepancy_characterMean_bound χ ht.le) hs,
    sub_add_cancel,LSeries_positiveCoefficients,←χ.LFunction_eq_LSeries hs]

lemma LFunction_deriv_norm_small_power {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_deriv_norm_small_power hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact regularSeries_character_eq hχ hz
  rw [←he.deriv_eq]
  have hb := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring

noncomputable def characterRegular {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)

lemma character_line_bounds {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖characterRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := LFunction_deriv_norm_small_power hε hε1
  let K := 1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q := Nat.cast_nonneg q
  have ht : 0≤|t| := abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb := h₀ _ (characterMean χ) (2*q+3) (positiveCoefficients_zero _)
      (positiveCoefficients_norm_le (fun n => χ.norm_le_one _)) (characterMean_norm_le χ)
      (by positivity) (fun t ht => discrepancy_characterMean_bound χ ht) s (by linarith)
    change ‖characterRegular χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith

lemma line_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)

end
lemma three_four_one_lower {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a := by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ := 1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    have hp : (1:ℝ)≤D^7 := one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E := one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh := h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith

open Complex Filter Topology Finset
lemma line_sample_norm {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2) := by
  have h := Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
    Complex.one_im,Complex.mul_im,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]

lemma LFunction_norm_le_regular_add_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖characterRegular χ s‖+1/‖s-1‖ := by
  rw [LFunction_regularSeries_characterMean χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (characterMean_norm_le χ) (norm_nonneg _)

lemma characterRegular_eq_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : characterRegular χ s=χ.LFunction s := by
  rw [characterRegular,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]

lemma nonprincipal_line_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
    simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1 ∧ |t|≤c/(2*K*P^2)
  · have hdiff := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t| := by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P) := by
      calc
        _ ≤ K*P*|t| := hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖ := by
      have htri := norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi' := hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _ ≤ _ := hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖ := by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ := by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2) := by
          simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ := by
        have hl := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2 := by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t| := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖ := by
            have h := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c := by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h := hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c ≤ K*P^2+K*P^2/c := add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod := χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _ ≤ _ := hLo

lemma nonprincipal_line_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖ := by
  obtain ⟨K,hK,hgrowth⟩ := character_line_bounds (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := quadratic_siegel (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  let d := min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [Real.rpow_neg hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
          (Real.rpow_nonneg hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh

lemma character_interior_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ := by
    have hp := LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖ := by
      simpa using Complex.re_le_norm ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le hδ1 hu)
    have hfrac := div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd := mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ := by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ := by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh := χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv

lemma nonprincipal_strip_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma nonprincipal_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := character_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

end LargePrimeGaps
end OAI

-- Source module: PrincipalGrowth
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
      ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := regularSeries_deriv_norm_small_power hε hε1
  let K := 1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s hs
  change ‖zetaRegular s‖ ≤ _ at hb₀
  change ‖deriv zetaRegular s‖ ≤ _ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) (hs1 : s≠1) :
    deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2 := by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh := (zetaRegular_differentiableAt hs).hasDerivAt.add hd
  simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv

lemma horizontal_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2 ≤ 4*(|t|+2)) (hwn : ‖w‖+2 ≤ 4*(|t|+2)) :
    ‖f z-f w‖ ≤ D*‖z-w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk Complex.add_im Complex.smul_im) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)

lemma zeta_high_line_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ |t| →
      (∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖characterRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := character_line_bounds hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zetaRegular_bounds hε hε1
  let K := K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [Nat.cast_one,show (1:ℝ)+2=3 by norm_num] at hb
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := Complex.abs_im_le_norm (s-1)
      simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := Real.rpow_le_rpow (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _ ≤ K₁*(‖s‖+2)^(2*ε)+1 := add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_high_line_lower_aux {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ K*P)
    (hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
    (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖ := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ := by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
      have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
        simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ ≤ _
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ := by
      have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl := horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hl
      have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖ := by
        have hb := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1
  field_simp
  ring

lemma zeta_high_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ := (|t|+2)^(ε/7)
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [Real.rpow_neg (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh

lemma zeta_high_strip_lower_aux {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif := horizontal_growth_lipschitz hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt := character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma zeta_high_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := zeta_high_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ := (|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

lemma principal_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) :
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s := by
  have he : poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh := (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv

lemma principal_deriv_growth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re →
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε := by
  obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring

lemma principal_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by
  obtain ⟨c₀,hc₀,hl⟩ := zeta_high_strip_lower hε hε1
  let F := poleRemovedL (1:DirichletCharacter ℂ 1)
  let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using Complex.re_add_im z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S := by
    intro z hz
    exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
      (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let D := max M 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ := (σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1 ≤ (|t|+2)^ε := Real.one_le_rpow hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := Complex.abs_im_le_norm (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t| ≤ 1 := le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb := (hM z hzS).trans (le_max_left M 1)
    have hn : 0 < ‖F z‖ := norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D ≤ ‖F z‖ := by
      apply (div_le_iff₀ hD).mpr
      have hh := (div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring

end LargePrimeGaps
end OAI

-- Source module: RieszBounds
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
noncomputable def logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (-deriv f s / f s)/(s*(s+1))

lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤  z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (z-w)
  rw [Complex.sub_re,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := Complex.re_le_norm (w+1)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [Complex.abs_im_le_norm z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := Complex.abs_im_le_norm (z+1)
    simp only [Complex.add_im,Complex.one_im,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith

lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2 := by
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0 := by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖*‖w+1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖ ≤ 2*M/m := by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _  ≤  (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring

lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))

lemma logRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2 ≤ 1/4 := by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2) ≤ (c*W/P)/2 := by
    calc
      _ = (K*d)*W/P := by field_simp
      _ ≤ (c/2)*W/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := logRiesz_iteratedDeriv_bound n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp

lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (((σ:ℂ)+I*t)-w)
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]

lemma nonprincipal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := LFunction_deriv_norm_small_power (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K := K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,Real.rpow_neg hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀*((q+2)*(‖w‖+2))^ε := h
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

end LargePrimeGaps
end OAI

-- Source module: MellinSmoothing
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1-(t:ℂ))

lemma hasMellin_rieszKernel {s : ℂ} (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel := by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh

lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]

lemma rieszKernel_continuousAt {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm

lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1≤‖s+1‖ := by have h := Complex.re_le_norm (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im|≤‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith

set_option maxHeartbeats 800000 in
lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
    Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb

lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=rieszKernel x := by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv,hm]

open Complex Filter Topology
lemma principal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤
          D*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := principal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := principal_deriv_growth hε hε1
  let K := 3*K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X : ℝ := (|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ ≤ K*(|t|+2)*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε := h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

lemma primitive_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := nonprincipal_logRiesz_bound n
  obtain ⟨D₁,hD₁,h₁⟩ := principal_logRiesz_bound n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [Nat.cast_one] using hq
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ) := by
      calc
        D₁ ≤ max D₀ D₁ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb := h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

lemma logRiesz_poleRemoved_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  exact (primeLogDerivativeRegular_analyticAt χ (poleRemovedL_ne_zero χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)

open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analyticAt_iteratedDeriv_local {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma vertical_contDiff {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z+a*t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))

lemma vertical_iteratedDeriv {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n * iteratedDeriv n f (z+a*t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t := by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv

noncomputable def decayMajorant (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))

lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2))

lemma integrable_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) : Integrable g := by
  exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma integral_norm_le_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) :
    ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t) := by
  rw [←integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb

lemma fourierInv_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M/|u|^n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hpow : |u|^n ≤ (2*Real.pi*|u|)^n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]

open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,Complex.real_smul,mul_left_comm,integral_const_mul,mul_assoc]

lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [ite_eq_right hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast,Complex.cpow_neg]
  ring

lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring

lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _

lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  obtain ⟨hi,hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n

noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))

lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [ite_eq_right (by omega : n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ) := by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [ite_eq_right hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]

lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x := by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]

open Complex Real Set MeasureTheory Filter Topology
noncomputable def poleRieszKernel (y : ℝ) : ℂ :=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)

lemma hasMellin_poleRieszKernel {s : ℂ} (hs : 1<s.re) :
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))) := by
  have h₀ := hasMellin_rieszKernel (s:=s) (by linarith)
  have h₁ := hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t:ℂ)^(-1:ℂ) • rieszKernel t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm := mellin_cpow_smul rieszKernel s (-1)
  have hh := hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)) := by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t : ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
  simpa only [smul_eq_mul] using hhalf

lemma poleRieszKernel_continuousAt {y : ℝ} (hy : 0<y) :
    ContinuousAt poleRieszKernel y := by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
  apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
  simp only [Complex.cpow_neg_one]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y := Complex.continuous_ofReal.continuousAt
  exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')

set_option maxHeartbeats 3000000 in
lemma poleRiesz_verticalIntegrable {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  have hbase : Integrable (fun t : ℝ => ‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖) :=
    (rieszDenominator_verticalIntegrable hσ.le).norm
  change Integrable (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))
  apply (hbase.const_mul (1/(σ-1))).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using Complex.re_le_norm ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := lt_of_lt_of_le (by linarith) hl
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))

lemma poleRiesz_mellinInv {σ y : ℝ} (hσ : 1<σ) (hy : 0<y) :
    mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y := by
  have hm (t : ℝ) : mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin poleRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact poleRiesz_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ poleRieszKernel hy
    (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv,hm]

lemma poleRieszKernel_inv {x : ℝ} (hx : 1≤x) :
    poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ) := by
  have hx0 : 0<x := by linarith
  have hy : 0<1/x := one_div_pos.mpr hx0
  have hy1 : 1/x≤1 := (div_le_one hx0).mpr hx
  rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith : 0≤1-1/x)]
  simp only [Complex.cpow_neg_one,Complex.ofReal_div,Complex.ofReal_one,inv_div,div_one,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp
  ring

lemma mellinInv_integrable {σ y : ℝ} (hy : 0<y) {f : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)) := by
  have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
  have hc := he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]

lemma mellinInv_add_of_verticalIntegrable {σ y : ℝ} (hy : 0<y) {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]

open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI

-- Source module: RieszDecay
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
noncomputable def logRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) : ℂ := logRiesz (poleRemovedL χ) (σ+2*π*t*I)

lemma logRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (logRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring

lemma logRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (logRieszVertical χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  have he : logRieszVertical χ σ=(fun t : ℝ => logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t

lemma logRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
          (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t) := by gcongr
    _ = _ := by ring

lemma logRieszVertical_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (logRieszVertical χ σ)) := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)

lemma logRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x →
        ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hi := logRieszVertical_integrable χ hp hσ hσ2
  have hg := logRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1/x))=Real.log x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (Real.log x)‖ ≤ _
  rw [one_div,Real.inv_rpow hx0.le,←Real.rpow_neg hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|Real.log x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(Real.log x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring

open Complex Real Set MeasureTheory Filter Topology
noncomputable def primeCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ=1 then 1 else 0

lemma characterMain_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num

lemma primeCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (primeCoefficients χ) s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

lemma primeCoefficients_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖primeCoefficients χ n‖≤Real.log n := by
  rw [primeCoefficients,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

lemma primeRiesz_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog : logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) := rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [hlog,he,characterMain]
  split_ifs <;> field_simp <;> ring

lemma logRiesz_verticalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) :
    VerticalIntegrable (logRiesz (poleRemovedL χ)) σ := by
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hi := (logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
      (fun t : ℝ => logRiesz (poleRemovedL χ) (σ+t*I)) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi

set_option maxHeartbeats 800000 in
lemma primeRiesz_mellinInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ x : ℝ} (hσ : 1<σ) (hσ2 : σ≤2) (hx : 0<x) :
    mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
      rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x) := by
  have he : rieszSum (primeCoefficients χ) x=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x) := by
    rw [←rieszSum_mellinInv hσ.le hx _ (primeCoefficients_summable χ (by simpa using hσ))]
    calc
      _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
          characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) := by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [primeRiesz_identity χ (by simpa using hσ)]
      _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
          mellinInv σ (fun s => characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
        mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
          (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
      _ = _ := by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
  linear_combination -he

lemma primeRiesz_error_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1<σ → σ≤2 → 1<x →
        ‖rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n+1 := by
  obtain ⟨D,hD,hb⟩ := logRiesz_mellinInv_bound n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := primeRiesz_mellinInv χ hp hσ hσ2 (by linarith : 0<x)
  rw [poleRieszKernel_inv hx.le] at he
  have he' : rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*((-1+1/(2*x):ℝ):ℂ) := by
    push_cast at he ⊢
    linear_combination -he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |-1+1/(2*x)|≤1 := by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

open Complex Real Set MeasureTheory Filter Topology
noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n

lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have he : Finset.Ioc 0 ⌊x+h⌋₊=Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [Finset.mem_Ioc] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,Finset.sum_union hd]
  have hs : (∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring

lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hn (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [Nat.lt_floor_add_one x]
    have hup : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo := Nat.lt_floor_add_one x
    have hup := Nat.floor_le (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply Finset.sum_le_sum
      intro n hn'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)

lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h, mul_comm _ h, hd]
  exact hn

open Complex Real Set MeasureTheory Filter Topology
lemma weightedPrefix_eq_mul_rieszSum (a : ℕ → ℂ) {x : ℝ} (hx : 0<x) :
    weightedPrefix a x=(x:ℂ)*rieszSum a x := by
  unfold weightedPrefix rieszSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp

lemma rpow_one_add_inv_log {x : ℝ} (hx : 1<x) :
    x^(1+1/Real.log x)=Real.exp 1*x := by
  have hx0 : 0<x := by linarith
  have hlog : Real.log x≠0 := (Real.log_pos hx).ne'
  rw [Real.rpow_add hx0,Real.rpow_one,Real.rpow_def_of_pos hx0]
  rw [mul_one_div_cancel hlog]
  ring

lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤Real.log x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*Real.exp 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hσ : 1<1+1/Real.log x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/Real.log x≤2 := by
    have : 1/Real.log x≤1 := (div_le_one hlog).mpr hL
    linarith
  have he : weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  calc
    _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/Real.log x)/(Real.log x)^⌈a⌉₊+1) :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-(⌈a⌉₊:ℝ))+x := by
      rw [rpow_one_add_inv_log hx,Real.rpow_neg hlog.le,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      have hn : a≤(⌈a⌉₊:ℝ) := Nat.le_ceil a
      gcongr

end LargePrimeGaps
end OAI

-- Source module: Main
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
lemma primeCharacterError_log_bound (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ, 0<M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 2≤x → 1≤Real.log x → (Real.log x)^(2*A+2)≤x →
        (q:ℝ)≤(Real.log x)^B →
        ‖primeCharacterError x χ‖≤M*x*(Real.log x)^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := Real.log x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K := Real.rpow_pos_of_pos hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hK1 : 1≤L^K := Real.one_le_rpow hL hK.le
  have hhx : h≤x := (div_le_self hx0.le hK1)
  have hKh : L^K≤x := by
    apply (Real.rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤Real.log (x+h) := Real.log_le_log hx0 hyx
  have hLy1 : 1≤Real.log (x+h) := hL.trans hLy
  have hLy2 : Real.log (x+h)≤2*L := by
    calc
      _ ≤ Real.log (x^2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by have := Nat.cast_nonneg (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B := Real.one_le_rpow hL hB.le
    linarith
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ D*Q*(x+h)^2*(Real.log (x+h))^(-a)+(x+h) := hb q χ hp (x+h) hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith : 0≤x+h)).mp (Finset.mem_Ioc.mp hn).2
    exact (primeCoefficients_norm_le χ n).trans ((Real.log_le_log hn0 hnx).trans hLy2)
  have heq : primeCharacterError x χ=
      (∑ n∈Finset.Ioc 0 ⌊x⌋₊, primeCoefficients χ n)-characterMain χ*(x:ℂ) := by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs <;> simp
  rw [heq]
  have hu := prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 at hu
  have hδ : ‖characterMain χ‖*h/2≤h := by
    have := mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A) := by
    calc
      _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h := by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _ = 15*D*x*L^(-A)+3*L^K := by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A) := by
          rw [←Real.rpow_add hL0,←Real.rpow_add hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←Real.rpow_add hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←Real.rpow_neg hL0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = 4*x*L^(1-K) := by
        dsimp [h]
        rw [div_eq_mul_inv,Real.rpow_sub hL0,Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 := hu
    _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) := by
      exact add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring

theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤Real.log x ∧ (Real.log x)^(2*A+2)≤x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
      eventually_log_rpow_le_rpow (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [Real.rpow_one] using hp⟩
    rw [←Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hex
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩ := hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog

end LargePrimeGaps
end OAI


-- Source module: OrthantIntegrals
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n

noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c

end LargePrimeGaps
end OAI

-- Source module: CharacterErrors
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n % q = c := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,Complex.ofReal_sum,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (Nat.totient_pos.mpr hq)
  simp only [primeCharacterError,mul_sub,Finset.sum_sub_distrib]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp

theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := congrArg norm hh.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)≤(Nat.log 2 X:ℝ)*Real.log q := by
  classical
  let S := (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n≠0)
  have he : (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)=∑ n∈S,ArithmeticFunction.vonMangoldt n := by
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := Nat.pow_le_pow_left hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (Finset.mem_Ioc.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q^(Nat.log 2 X):ℕ):ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]

theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem primeCharacterPrefix_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hsame (n : ℕ) (hn : Nat.Coprime n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬Nat.Coprime n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
  calc
    _ = ‖∑ n∈Finset.Ioc 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ n∈Finset.Ioc 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Nat.Coprime n q
      · simp [hn,hsame n hn]
      · simp only [ite_eq_left hn,hzero n hn,zero_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq

theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ

theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)

end LargePrimeGaps
end OAI

end

open Finset Filter MeasureTheory
open scoped Topology

namespace GoldbachMajorArc

noncomputable section

def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def primeSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (primeWeight k : ℂ) * phase ((k : ℝ) * t)

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- The geometric sum in the rational-frequency approximation, with the same endpoints as the prime sum. -/
def kernel (n : ℕ) (β : ℝ) : ℂ := ∑ k ∈ range (n + 1), phase ((k : ℝ) * β)

def unitMean (q a : ℕ) : ℂ :=
  (∑ r ∈ (range q).filter (fun r => Nat.Coprime r q), phase ((r : ℝ) * ((a : ℝ) / q))) /
    (q.totient : ℂ)

def centerErrorTerm (r : ℝ) (A : ℂ) (k : ℕ) : ℂ :=
  (primeWeight k : ℂ) * phase ((k : ℝ) * r) - A

/-- The largest initial segment discrepancy at the center, through the last term k = n. -/
def prefixError (n : ℕ) (r : ℝ) (A : ℂ) : ℝ :=
  (range (n + 2)).sup' ⟨0, by simp⟩ (fun m => ‖∑ k ∈ range m, centerErrorTerm r A k‖)

private theorem prefix_le {m n : ℕ} (hm : m ≤ n + 1) (r : ℝ) (A : ℂ) :
    ‖∑ k ∈ range m, centerErrorTerm r A k‖ ≤ prefixError n r A :=
  Finset.le_sup' (fun m => ‖∑ k ∈ range m, centerErrorTerm r A k‖) (mem_range.mpr (by omega))

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem phase_step (k : ℕ) (β : ℝ) :
    ‖phase (((k + 1 : ℕ) : ℝ) * β) - phase ((k : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  have shift : ((k + 1 : ℕ) : ℝ) * β = k * β + β := by push_cast; ring
  rw [shift, phase_add, ← mul_sub_one, norm_mul, norm_phase, one_mul]
  unfold phase
  rw [mul_comm _ Complex.I]
  calc
    _ ≤ ‖2 * Real.pi * β‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

/-- Abel summation transports the finite initial segment discrepancies at r to a nearby frequency. -/
theorem shifted_sum_error (n : ℕ) (r β : ℝ) (A : ℂ) :
    ‖primeSum n (r + β) - A * kernel n β‖ ≤
      prefixError n r A * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
  let g := centerErrorTerm r A
  let v := fun k : ℕ => phase ((k : ℝ) * β)
  let D := prefixError n r A
  have hD : 0 ≤ D := (norm_nonneg _).trans (prefix_le (m := 0) (n := n) (by omega) r A)
  have expand : primeSum n (r + β) - A * kernel n β = ∑ k ∈ range (n + 1), v k * g k := by
    unfold primeSum kernel
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add, phase_add]
    dsimp [v, g, centerErrorTerm]
    ring
  have habel := Finset.sum_range_by_parts (M := ℂ) v g (n + 1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at habel
  have hfirst : ‖v n * ∑ k ∈ range (n + 1), g k‖ ≤ D := by
    rw [norm_mul, show ‖v n‖ = 1 from norm_phase _, one_mul]
    exact prefix_le le_rfl r A
  have htail : ‖∑ i ∈ range n, (v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖ ≤
      (n : ℝ) * (2 * Real.pi * |β| * D) := by
    calc
      _ ≤ ∑ i ∈ range n, ‖(v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ range n, 2 * Real.pi * |β| * D := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul (phase_step i β) (prefix_le (by have := mem_range.mp hi; omega) r A)
          (norm_nonneg _) (by positivity)
      _ = _ := by simp
  rw [expand, habel]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ D + n * (2 * Real.pi * |β| * D) := add_le_add hfirst htail
    _ = _ := by dsimp [D]; ring

private theorem phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem phase_modulo {q : ℕ} (hq : 0 < q) (k a : ℕ) :
    phase ((k : ℝ) * ((a : ℝ) / q)) = phase (((k % q : ℕ) : ℝ) * ((a : ℝ) / q)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk : (k : ℝ) = ((k % q : ℕ) : ℝ) + q * ((k / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k q).symm
  have harg : (k : ℝ) * ((a : ℝ) / q) =
      ((k % q : ℕ) : ℝ) * ((a : ℝ) / q) + (((k / q * a : ℕ) : ℝ)) := by
    push_cast
    nth_rw 1 [hk]
    field_simp
  rw [harg, phase_add, phase_nat, mul_one]

/-- Logarithmic prime weight in one residue class for the initial segment 0 ≤ k < m. -/
def classMass (m q b : ℕ) : ℝ := ∑ k ∈ (range m).filter (fun k => k % q = b), primeWeight k

def classError (m q b : ℕ) : ℝ :=
  classMass m q b - if b.Coprime q then (m : ℝ) / q.totient else 0

/-- Exact expansion of the initial segment discrepancy at a rational center in progression errors. -/
theorem center_prefix_eq {q : ℕ} (hq : 0 < q) (a m : ℕ) :
    ∑ k ∈ range m, centerErrorTerm ((a : ℝ) / q) (unitMean q a) k =
      ∑ b ∈ range q, (classError m q b : ℂ) * phase ((b : ℝ) * ((a : ℝ) / q)) := by
  let e := fun k : ℕ => phase ((k : ℝ) * ((a : ℝ) / q))
  have masses : (∑ k ∈ range m, (primeWeight k : ℂ) * e k) =
      ∑ b ∈ range q, (classMass m q b : ℂ) * e b := by
    symm
    calc
      _ = ∑ b ∈ range q, ∑ k ∈ (range m).filter (fun k => k % q = b),
          (primeWeight k : ℂ) * e k := by
        refine sum_congr rfl fun b _ => ?_
        rw [classMass, Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun k hk => ?_
        have he : e k = e b := by
          dsimp [e]
          rw [phase_modulo hq k a, (mem_filter.mp hk).2]
        rw [he]
      _ = _ := sum_fiberwise_of_maps_to (fun k _ => mem_range.mpr (Nat.mod_lt k hq)) _
  have model : (m : ℂ) * unitMean q a =
      ∑ b ∈ range q, (↑(if b.Coprime q then (m : ℝ) / q.totient else 0) : ℂ) * e b := by
    calc
      _ = ((m : ℂ) / q.totient) * ∑ b ∈ (range q).filter (fun b => b.Coprime q), e b := by
        unfold unitMean
        dsimp [e]
        ring
      _ = _ := by
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun b _ => ?_
        by_cases h : b.Coprime q
        · rw [ite_eq_left h, ite_eq_left h, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
        · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero, zero_mul]
  change (∑ k ∈ range m, ((primeWeight k : ℂ) * e k - unitMean q a)) = _
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, masses, model, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sub_mul, classError, Complex.ofReal_sub]

/-- A useful bound even without a uniform prime number theorem in progressions. -/
theorem center_prefix_bound {q : ℕ} (hq : 0 < q) (a m : ℕ) :
    ‖∑ k ∈ range m, centerErrorTerm ((a : ℝ) / q) (unitMean q a) k‖ ≤
      ∑ b ∈ range q, |classError m q b| := by
  rw [center_prefix_eq hq]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro b _
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]

end

end GoldbachMajorArc

namespace GoldbachMajorArc

open Finset Filter MeasureTheory
open OAI.LargePrimeGaps

noncomputable section

/-- The character form of Siegel–Walfisz gives a uniform bound for a reduced class.
The second term pays for replacing the character by its primitive character. -/
theorem progression_error (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ q b : ℕ, 0 < q → (q : ℝ) ≤ (Real.log x) ^ B →
        b < q → b.Coprime q →
        |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q b - x / q.totient| ≤
          M * x * (Real.log x) ^ (-A) + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q := by
  obtain ⟨M, hM, x₀, hx₀, hχ⟩ := siegelWalfisz A B hA hB
  refine ⟨M, hM, x₀, hx₀, ?_⟩
  intro x hx q b hq hqlog hb hcop
  let : NeZero q := ⟨hq.ne'⟩
  have hchar (χ : DirichletCharacter ℂ q) :
      ‖primeCharacterError x χ‖ ≤
        M * x * (Real.log x) ^ (-A) + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q := by
    have hcond : (χ.conductor : ℝ) ≤ q := by
      exact_mod_cast Nat.le_of_dvd hq χ.conductor_dvd_level
    exact (primeCharacterError_le_primitive x hq χ).trans (add_le_add
      (hχ x hx χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero) (hcond.trans hqlog) χ.primitiveCharacter
        χ.primitiveCharacter_isPrimitive) (le_refl _))
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (endpointClassError_le_character_sum x hq hb hcop).trans
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q,
        (M * x * (Real.log x) ^ (-A) + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q) :=
      sum_le_sum fun χ _ => hchar χ
    _ = _ := by rw [sum_const, card_univ, hcard, nsmul_eq_mul, mul_comm]

private theorem primeWeight_le_mangoldt (k : ℕ) :
    primeWeight k ≤ ArithmeticFunction.vonMangoldt k := by
  by_cases hk : k.Prime
  · simp [primeWeight, hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
  · simp [primeWeight, hk]

private theorem classMass_succ (N q b : ℕ) :
    classMass (N + 1) q b =
      ∑ k ∈ (Ioc 0 N).filter (fun k => k % q = b), primeWeight k := by
  rw [classMass, Nat.range_succ_eq_Icc_zero, sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc]
  · simp [primeWeight]
  · exact Nat.zero_le _

/-- Restriction to one class can discard no more prime-power mass than ψ(N) − θ(N). -/
theorem prime_power_correction (N q b : ℕ) :
    |classMass (N + 1) q b - residuePrefix ArithmeticFunction.vonMangoldt N q b| ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  rw [classMass_succ, residuePrefix, residueSlice, abs_sub_comm, ← sum_sub_distrib,
    abs_of_nonneg (sum_nonneg fun k _ => sub_nonneg.mpr (primeWeight_le_mangoldt k))]
  have htotal : (∑ k ∈ Ioc 0 N, (ArithmeticFunction.vonMangoldt k - primeWeight k)) =
      Chebyshev.psi N - Chebyshev.theta N := by
    simp only [sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, sum_filter,
      primeWeight]
  rw [← htotal]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  exact fun k _ _ => sub_nonneg.mpr (primeWeight_le_mangoldt k)

/-- Siegel–Walfisz for the actual logarithmic prime weights, uniformly in reduced residue
classes. The additive terms account for nonprimitive characters and proper prime powers. -/
theorem prime_progression_error (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
      ∀ N q b : ℕ, x₀ ≤ N → 0 < q → (q : ℝ) ≤ (Real.log N) ^ B →
        b < q → b.Coprime q →
        |classMass (N + 1) q b - (N : ℝ) / q.totient| ≤
          M * N * (Real.log N) ^ (-A) + (Nat.log 2 N : ℝ) * Real.log q +
            2 * Real.sqrt N * Real.log N := by
  obtain ⟨M, hM, x₀, hx₀, h⟩ := progression_error A B hA hB
  refine ⟨M, hM, x₀, hx₀, ?_⟩
  intro N q b hN hq hlog hb hcop
  have he := h (N : ℝ) hN q b hq hlog hb hcop
  simp only [Nat.floor_natCast] at he
  have hpow := (prime_power_correction N q b).trans (Chebyshev.psi_sub_theta_le (hx₀.le.trans hN))
  exact (abs_sub_le _ (residuePrefix ArithmeticFunction.vonMangoldt N q b) _).trans
    ((add_le_add hpow he).trans_eq (add_comm _ _))

end
end GoldbachMajorArc

open Filter GoldbachMajorArc
open scoped Topology

private theorem logarithmicGrowth (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^k ≤ (n : ℝ)^s := by
  have h : Tendsto (fun n : ℕ => (Real.log n)^k / (n : ℝ)^s) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [(tendsto_order.mp h).2 1 zero_lt_one, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hp : (0 : ℝ) < n := by exact_mod_cast hn1
  simpa using (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hn.le

private theorem uniformAP (h b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q r : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log n)^h → r < q → r.Coprime q →
      |classMass (n+1) q r - (n : ℝ)/q.totient| ≤ C*(n:ℝ)/(Real.log n)^b := by
  obtain ⟨M,hM,x,hx,hs⟩ := prime_progression_error (b+1 : ℕ) (h+1 : ℕ) (by positivity) (by positivity)
  refine ⟨M+4, by linarith, ?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x,
    logarithmicGrowth (h+1+b) (s := 1) (by norm_num),
    logarithmicGrowth (b+1) (s := 1/2) (by norm_num)] with n hL hnx hnb hnroot q r hq hqh hr hcop
  change 1 ≤ Real.log n at hL
  change x ≤ (n : ℝ) at hnx
  have hn : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlog : 0 < Real.log n := by linarith
  have hQ : (q : ℝ) ≤ (Real.log n)^(h+1) := hqh.trans (by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL)
  have he := hs n q r hnx hq (by simpa only [Real.rpow_natCast] using hQ) hr hcop
  rw [Real.rpow_neg hlog.le, Real.rpow_natCast, ← div_eq_mul_inv] at he
  apply he.trans
  have main : M * n / (Real.log n)^(b+1) ≤ M*n/(Real.log n)^b := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL
  have hnat := Real.natLog_le_logb n 2
  simp only [Nat.cast_ofNat,Real.logb] at hnat
  have h2 := Real.log_two_gt_d9
  have hnlog : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := hnat.trans ((div_le_iff₀ (by linarith)).mpr
    (by nlinarith only [mul_nonneg hlog.le (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]))
  have hqlog := (Real.log_le_self (Nat.cast_nonneg q)).trans hqh
  have hq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have corr := mul_le_mul hnlog hqlog hq0 (by positivity)
  rw [Real.rpow_one] at hnb
  rw [← Real.sqrt_eq_rpow] at hnroot
  have ec : (Nat.log 2 n : ℝ)*Real.log q ≤ 2*n/(Real.log n)^b := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (2 * Real.log n * (Real.log n)^h) * (Real.log n)^b := mul_le_mul_of_nonneg_right corr (by positivity)
      _ = 2 * (Real.log n)^(h+1+b) := by simp only [pow_add,pow_one]; ring
      _ ≤ _ := by linarith
  have er : 2 * Real.sqrt n * Real.log n ≤ 2*n/(Real.log n)^b := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 2 * Real.sqrt n * (Real.log n)^(b+1) := by rw [pow_succ]; ring
      _ ≤ 2 * Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_left hnroot (by positivity)
      _ = _ := by nlinarith only [Real.sq_sqrt hn.le]
  calc
    _ ≤ M*n/(Real.log n)^b + 2*n/(Real.log n)^b + 2*n/(Real.log n)^b :=
      by linarith only [main, ec, er]
    _ = _ := by ring

theorem Conjectures.Goldbach.CosetLograngeAP :
    let F := fun n q r : ℕ => (Finset.range (n+1)).filter (fun k => k % q=r); let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0; let A := fun n q r : ℕ => ∑ k ∈ F n q r, w k; ∀ h b : ℕ, ∃ C : ℝ, 0<C ∧ ∃ X : ℕ, ∀ n≥X, ∀ q : ℕ, 0<q → (q:ℝ) ≤ (Real.log (n:ℝ))^h → ∀ r<q, r.Coprime q → |A n q r - (n:ℝ)/(q.totient:ℝ)| ≤ C*(n:ℝ)/(Real.log (n:ℝ))^b := by
  intro F w A h b
  obtain ⟨C,hC,he⟩ := uniformAP h b
  obtain ⟨X,hX⟩ := eventually_atTop.mp he
  exact ⟨C,hC,X,fun n hn q hq hqh r hr hc => hX n hn q r hq hqh hr hc⟩


/-!
Classical Chen (1973) switched-semiprime upper bound (K = 8).
Uses Selberg upper sieve, large sieve (from Conjectures.Goldbach.AnalyticLargeSieve),
and Siegel-Walfisz (from Conjectures.Goldbach.CosetLograngeAP).
-/

namespace ChenG3SwitchedUpper

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

noncomputable section

/-! ### Part A: Twin-prime constant and Selberg denominator lower bound -/

lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (A : Finset α) (g : α → β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ A.image g, f b ≤ ∑ a ∈ A, f (g a) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.image_insert, Finset.sum_insert has]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

lemma prod_one_le_real {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 1 ≤ f a) :
    1 ≤ ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : 1 ≤ ∏ x ∈ s, f x := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma prod_le_one_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    ∏ a ∈ s, f a ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
    have hs1 : ∏ x ∈ s, f x ≤ 1 := ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hf1 x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma prod_le_prod_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
    have hsg : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
         (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

def c2Factor (p : Nat.Primes) : ℝ :=
  if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1

lemma c2Factor_le_one (p : Nat.Primes) : c2Factor p ≤ 1 := by
  unfold c2Factor
  split_ifs
  · have : (0 : ℝ) ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

lemma c2Factor_pos (p : Nat.Primes) : 0 < c2Factor p := by
  unfold c2Factor
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp
    have hsq : (4 : ℝ) ≤ (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
    have hinv : 1 / (((p : ℕ) : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

lemma c2Factor_multipliable : Multipliable c2Factor := by
  let g (p : Nat.Primes) : ℝ := c2Factor p - 1
  have hsum_nat : Summable (fun n : ℕ => (4 : ℝ) / (n : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4).congr
      (fun n => by ring)
  have hsum_pr : Summable (fun p : Nat.Primes => (4 : ℝ) / ((p : ℕ) : ℝ) ^ 2) :=
    hsum_nat.comp_injective Subtype.coe_injective
  have hg : Summable g := hsum_pr.of_norm_bounded (fun p => by
    change |c2Factor p - 1| ≤ 4 / ((p : ℕ) : ℝ) ^ 2
    unfold c2Factor
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp
      have h1 : 0 ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
      have hsub : (1 : ℝ) - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 - 1 =
          -(1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by ring
      rw [hsub, abs_neg, abs_of_nonneg h1]
      have hsq : ((p : ℕ) : ℝ) ^ 2 / 4 ≤ (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    · simp only [sub_self, abs_zero]
      positivity)
  exact (Real.multipliable_one_add_of_summable hg).congr (fun p => by dsimp [g]; ring)

private lemma prod_one_sub_inv_sq (M : ℕ) (hM : 2 ≤ M) :
    ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    norm_num [Finset.Icc_self]
  | succ m hm ih =>
    have hcons : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotin : m + 1 ∉ Finset.Icc 2 m := by simp [Finset.mem_Icc]
    rw [hcons, Finset.prod_insert hnotin, ih]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hms : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hm0, hms]
    ring

lemma c2_pos :
    0 < ∏' p : Nat.Primes, if 2 < (p : ℕ) then (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) else 1 := by
  have hhas : HasProd c2Factor (∏' p : Nat.Primes, c2Factor p) := c2Factor_multipliable.hasProd
  have hge : (1 / 2 : ℝ) ≤ ∏' p : Nat.Primes, c2Factor p := by
    apply ge_of_tendsto hhas
    filter_upwards with S
    let fsup : Nat.Primes → ℕ := fun p => (p : ℕ) - 1
    let M : ℕ := max 2 (S.sup fsup)
    have hM2 : 2 ≤ M := le_max_left _ _
    let S3 : Finset Nat.Primes := S.filter (fun p : Nat.Primes => 2 < (p : ℕ))
    have hS_eq : ∏ p ∈ S, c2Factor p = ∏ p ∈ S3, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun p : Nat.Primes => 2 < (p : ℕ))]
      have h1 : ∏ p ∈ S.filter (fun p : Nat.Primes => ¬ 2 < (p : ℕ)), c2Factor p = 1 :=
        Finset.prod_eq_one (fun p hp => by
          have hp' : ¬ 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
          simp [c2Factor, hp'])
      rw [h1, mul_one]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
      simp [c2Factor, hp']
    rw [hS_eq]
    have hinj : Set.InjOn fsup (S3 : Set Nat.Primes) := by
      intro p hp q hq hpq
      have hp2 : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
      have hq2 : 2 < (q : ℕ) := (Finset.mem_filter.mp hq).2
      have hsub : (p : ℕ) - 1 = (q : ℕ) - 1 := hpq
      exact Subtype.ext (by omega)
    have himg : S3.image fsup ⊆ Finset.Icc 2 M := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hp2 : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
      have hle1 : fsup p ≤ S.sup fsup := Finset.le_sup hpS
      have hle : fsup p ≤ M := hle1.trans (le_max_right _ _)
      have hge2 : 2 ≤ fsup p := by dsimp [fsup]; omega
      exact Finset.mem_Icc.mpr ⟨hge2, hle⟩
    have hprod_eq : ∏ p ∈ S3, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) =
        ∏ k ∈ S3.image fsup, (1 - 1 / (k : ℝ) ^ 2) := by
      rw [Finset.prod_image hinj]
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
      dsimp [fsup]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hprod_eq]
    have hsub : ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) ≤
        ∏ k ∈ S3.image fsup, (1 - 1 / (k : ℝ) ^ 2) := by
      rw [← Finset.prod_sdiff himg]
      have hle1 : ∏ k ∈ Finset.Icc 2 M \ S3.image fsup, (1 - 1 / (k : ℝ) ^ 2) ≤ 1 := by
        apply prod_le_one_real
        · intro k hk
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).1
          have hsq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          have : 1 / (k : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
          linarith
        · intro k _
          have : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
          linarith
      have hpos_img : 0 ≤ ∏ k ∈ S3.image fsup, (1 - 1 / (k : ℝ) ^ 2) := by
        apply Finset.prod_nonneg
        intro k hk
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp (himg hk)).1
        have hsq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have : 1 / (k : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
        linarith
      nlinarith
    have hval := prod_one_sub_inv_sq M hM2
    have hhalf : (1 / 2 : ℝ) ≤ ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
      have hMp : (0 : ℝ) < M := by positivity
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact hhalf.trans (hval ▸ hsub)
  have hC2_eq : (∏' p : Nat.Primes, if 2 < (p : ℕ) then (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) else 1) =
      ∏' p : Nat.Primes, c2Factor p := rfl
  linarith

lemma exists_cutoff_c2_approx {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Y : ℕ, 2 ≤ Y ∧
      (1 - δ) / (∏' p : Nat.Primes, c2Factor p) ≤
        ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
  set C2 := ∏' p : Nat.Primes, c2Factor p
  have hC2 : 0 < C2 := c2_pos
  have hlt : C2 < C2 / (1 - δ) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hhas : Tendsto (fun S : Finset Nat.Primes => ∏ p ∈ S, c2Factor p) atTop (𝓝 C2) :=
    c2Factor_multipliable.hasProd
  obtain ⟨S₀, hS₀⟩ := (Filter.eventually_atTop.mp (hhas (Iio_mem_nhds hlt)))
  let fval : Nat.Primes → ℕ := fun p => (p : ℕ)
  let Y : ℕ := max 2 (S₀.sup fval)
  refine ⟨Y, le_max_left _ _, ?_⟩
  let gemb : {p : ℕ // p ∈ (Finset.Icc 3 Y).filter Nat.Prime} ↪ Nat.Primes :=
    ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : a = b := congrArg (fun p : Nat.Primes => (p : ℕ)) hab
      subst hab'
      rfl⟩
  let S_Y : Finset Nat.Primes := ((Finset.Icc 3 Y).filter Nat.Prime).attach.map gemb
  have hS_sub : S₀.filter (fun p : Nat.Primes => 2 < (p : ℕ)) ⊆ S_Y := by
    intro p hp
    have hpS : p ∈ S₀ := (Finset.mem_filter.mp hp).1
    have hp2 : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
    have hsup : fval p ≤ S₀.sup fval := Finset.le_sup hpS
    have hpY : (p : ℕ) ≤ Y := hsup.trans (le_max_right _ _)
    have hmem : (p : ℕ) ∈ (Finset.Icc 3 Y).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hpY⟩, p.2⟩
    exact Finset.mem_map.mpr ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hprod_SY : ∏ p ∈ S_Y, c2Factor p ≤ ∏ p ∈ S₀, c2Factor p := by
    have h1 : ∏ p ∈ S₀, c2Factor p =
        ∏ p ∈ S₀.filter (fun p : Nat.Primes => 2 < (p : ℕ)), c2Factor p := by
      rw [← Finset.prod_filter_mul_prod_filter_not S₀ (fun p : Nat.Primes => 2 < (p : ℕ))]
      have htriv : ∏ p ∈ S₀.filter (fun p : Nat.Primes => ¬ 2 < (p : ℕ)), c2Factor p = 1 :=
        Finset.prod_eq_one (fun p hp => by
          have hp' : ¬ 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
          simp [c2Factor, hp'])
      rw [htriv, mul_one]
    rw [h1, ← Finset.prod_sdiff hS_sub]
    have hle1 : ∏ p ∈ S_Y \ S₀.filter (fun p : Nat.Primes => 2 < (p : ℕ)), c2Factor p ≤ 1 :=
      prod_le_one_real _ _ (fun p _ => (c2Factor_pos p).le) (fun p _ => c2Factor_le_one p)
    have hpos : 0 ≤ ∏ p ∈ S₀.filter (fun p : Nat.Primes => 2 < (p : ℕ)), c2Factor p :=
      Finset.prod_nonneg (fun p _ => (c2Factor_pos p).le)
    nlinarith
  have hSY_val : ∏ p ∈ S_Y, c2Factor p =
      ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    dsimp [S_Y]
    rw [Finset.prod_map]
    conv_rhs => rw [← Finset.prod_attach ((Finset.Icc 3 Y).filter Nat.Prime)]
    apply Finset.prod_congr rfl
    rintro ⟨p, hp⟩ _
    have hp2 : 2 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    change c2Factor ⟨p, (Finset.mem_filter.mp hp).2⟩ = 1 - 1 / ((p : ℝ) - 1) ^ 2
    simp [c2Factor, hp2]
  have hle : ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ C2 / (1 - δ) := by
    rw [← hSY_val]
    exact hprod_SY.trans (hS₀ S₀ le_rfl).le
  have hpos_prod : 0 < ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : 2 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  have hle' : (1 - δ) * ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ C2 := by
    rw [le_div_iff₀ (by linarith)] at hle
    linarith
  rw [Finset.prod_inv_distrib, div_le_iff₀ hC2]
  calc 1 - δ
      = (1 - δ) * 1 := (mul_one _).symm
    _ = (1 - δ) * ((∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2))⁻¹) := by
        rw [mul_inv_cancel₀ hpos_prod.ne']
    _ = (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2))⁻¹ *
          ((1 - δ) * ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by ring
    _ ≤ (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2))⁻¹ * C2 := by
        gcongr

/-! ### Sieve weight psiSieve and Dset -/

def psiSieve (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)

def Dset (N R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ Nat.Coprime d N)

def selbergG (N R : ℕ) : ℝ :=
  ∑ m ∈ Dset N R, (psiSieve m)⁻¹

lemma mem_Dset_iff {N R d : ℕ} :
    d ∈ Dset N R ↔ 1 ≤ d ∧ d ≤ R ∧ Squarefree d ∧ Nat.Coprime d N := by
  simp [Dset, Finset.mem_filter, Finset.mem_Icc, and_assoc]

lemma one_mem_Dset {N R : ℕ} (hR : 1 ≤ R) : 1 ∈ Dset N R :=
  mem_Dset_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left N⟩

lemma dvd_mem_Dset {N R m d : ℕ} (hm : m ∈ Dset N R) (hd : d ∣ m) : d ∈ Dset N R := by
  obtain ⟨hm1, hmR, hmsq, hmcop⟩ := mem_Dset_iff.mp hm
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm1
  have hdR : d ≤ R := (Nat.le_of_dvd hm1 hd).trans hmR
  exact mem_Dset_iff.mpr ⟨hd0, hdR, hmsq.squarefree_of_dvd hd, hmcop.coprime_dvd_left hd⟩

lemma odd_prime_of_coprime_even {N d p : ℕ} (hN : Even N) (hcop : Nat.Coprime d N)
    (hp : p ∈ d.primeFactors) : 2 < p := by
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2N : 2 ∣ N := even_iff_two_dvd.mp hN
    have : 2 ∣ Nat.gcd d N := Nat.dvd_gcd hp_dvd h2N
    rw [hcop] at this
    omega
  have := hp_pr.two_le
  omega

lemma psiSieve_pos {N m : ℕ} (hN : Even N) (hcop : Nat.Coprime m N) : 0 < psiSieve m := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : 2 < p := odd_prime_of_coprime_even hN hcop hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  linarith

lemma one_le_psiSieve {N m : ℕ} (hN : Even N) (hcop : Nat.Coprime m N) : 1 ≤ psiSieve m := by
  apply prod_one_le_real
  intro p hp
  have hp2 : 2 < p := odd_prime_of_coprime_even hN hcop hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  linarith

lemma psiSieve_one : psiSieve 1 = 1 := by
  simp [psiSieve]

lemma psiSieve_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    psiSieve (a * b) = psiSieve a * psiSieve b := by
  unfold psiSieve
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma totient_eq_prod_sub_one_of_squarefree {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  have h1 := Nat.totient_eq_mul_prod_factors d
  have h2 : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hd0
  have hfact : ∀ p ∈ d.primeFactors, d.factorization p = 1 := fun p hp => by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < d.factorization p := (hp_pr.dvd_iff_one_le_factorization hd0).mp hp_dvd
    have hle : d.factorization p ≤ 1 := by
      by_contra hgt
      have h2le : 2 ≤ d.factorization p := by omega
      have hsq : p * p ∣ d := by
        rw [← sq]
        exact (pow_dvd_pow p h2le).trans (Nat.ordProj_dvd d p)
      exact hp_pr.ne_one (Nat.isUnit_iff.mp (hd p hsq))
    omega
  have hprod_p : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [h2]
    apply Finset.prod_congr rfl
    intro p hp
    rw [hfact p hp, pow_one]
  have hq := congrArg (fun x : ℚ => (x : ℝ)) h1
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at hq
  rw [hq, hprod_p, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp [hp0]

lemma psiSieve_le_totient {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    psiSieve d ≤ (d.totient : ℝ) := by
  unfold psiSieve
  rw [totient_eq_prod_sub_one_of_squarefree hd hd0]
  apply prod_le_prod_nonneg
  · intro p hp
    have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  · intro p _
    linarith

lemma one_le_selbergG {N R : ℕ} (hR : 1 ≤ R) : 1 ≤ selbergG N R := by
  unfold selbergG
  have h1 : 1 ∈ Dset N R := one_mem_Dset hR
  calc (1 : ℝ) = (psiSieve 1)⁻¹ := by simp [psiSieve_one]
    _ ≤ ∑ m ∈ Dset N R, (psiSieve m)⁻¹ := by
      apply Finset.single_le_sum (f := fun m => (psiSieve m)⁻¹) _ h1
      intro m _
      have : 0 ≤ psiSieve m := Finset.prod_nonneg (fun p hp => by
        have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith)
      positivity

lemma primeFactors_subset_sum_inv_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M : ℕ) :
    (∑ x ∈ (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ S), (x : ℝ)⁻¹) ≤
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ ∅) ⊆ {1} := by
      intro x hx
      obtain ⟨hxI, hpf⟩ := Finset.mem_filter.mp hx
      have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hxI).1; omega
      have hpf_empty : x.primeFactors = ∅ := Finset.subset_empty.mp hpf
      rw [Finset.mem_singleton]
      by_contra hne1
      obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hne1
      have : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hx0⟩
      rw [hpf_empty] at this
      exact Finset.notMem_empty _ this
    calc (∑ x ∈ (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ ∅), (x : ℝ)⁻¹)
        ≤ ∑ x ∈ ({1} : Finset ℕ), (x : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let K := Nat.log 2 M
    let A := (Finset.range (K + 1)).product ((Finset.Icc 1 M).filter (fun y => y.primeFactors ⊆ S))
    have hcover : (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ insert p S) ⊆
        A.image (fun ky => p ^ ky.1 * ky.2) := by
      intro x hx
      obtain ⟨hxI, hpf⟩ := Finset.mem_filter.mp hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hxI).1
      have hxM : x ≤ M := (Finset.mem_Icc.mp hxI).2
      let k := x.factorization p
      let y := x / p ^ k
      have hk_le : k ≤ K := by
        apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_pr.two_le k
          _ ≤ x := Nat.le_of_dvd hx1 (Nat.ordProj_dvd x p)
          _ ≤ M := hxM
      have hpk_dvd : p ^ k ∣ x := Nat.ordProj_dvd x p
      have hxy : p ^ k * y = x := Nat.mul_div_cancel' hpk_dvd
      have hy_pos : 1 ≤ y := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, mul_zero] at hxy
        omega)
      have hy_le : y ≤ M := (Nat.div_le_self x (p ^ k)).trans hxM
      have hyp : ¬ p ∣ y := Nat.not_dvd_ordCompl hp_pr (by omega)
      have hy_pf : y.primeFactors ⊆ S := by
        intro q hq
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        have hq_dvd : q ∣ y := Nat.dvd_of_mem_primeFactors hq
        have hq_x : q ∈ x.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd.trans (Nat.div_dvd_of_dvd hpk_dvd), by omega⟩
        rcases Finset.mem_insert.mp (hpf hq_x) with rfl | hqS
        · exact (hyp hq_dvd).elim
        · exact hqS
      refine Finset.mem_image.mpr ⟨(k, y), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_pos, hy_le⟩, hy_pf⟩⟩, hxy⟩
    have hsum_le : (∑ x ∈ (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ insert p S), (x : ℝ)⁻¹) ≤
        ∑ ky ∈ A, ((p ^ ky.1 * ky.2 : ℕ) : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)).trans
        (sum_image_le_of_nonneg A (fun ky => p ^ ky.1 * ky.2) (fun x : ℕ => (x : ℝ)⁻¹)
          (fun _ => by positivity))
    have hA_eq : (∑ ky ∈ A, ((p ^ ky.1 * ky.2 : ℕ) : ℝ)⁻¹) =
        (∑ k ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ k) *
          ∑ y ∈ (Finset.Icc 1 M).filter (fun y => y.primeFactors ⊆ S), (y : ℝ)⁻¹ := by
      dsimp [A]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      push_cast
      rw [mul_inv, inv_pow]
    have hpR : 1 < (p : ℝ) := by exact_mod_cast hp_pr.one_lt
    have hgeom : (∑ k ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ k) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have hne : ((p : ℝ)⁻¹) ≠ 1 := (inv_lt_one_of_one_lt₀ hpR).ne
      rw [geom_sum_eq hne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR)
      have hnum : 1 - ((p : ℝ)⁻¹) ^ (K + 1) ≤ 1 := by
        have : 0 ≤ ((p : ℝ)⁻¹) ^ (K + 1) := by positivity
        linarith
      calc (1 - ((p : ℝ)⁻¹) ^ (K + 1)) / (1 - (p : ℝ)⁻¹)
          ≤ 1 / (1 - (p : ℝ)⁻¹) := div_le_div_of_nonneg_right hnum hpos.le
        _ = (p : ℝ) / ((p : ℝ) - 1) := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          field_simp [hp0, (by linarith : (p : ℝ) - 1 ≠ 0)]
    have hih := ih hS' M
    calc (∑ x ∈ (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ insert p S), (x : ℝ)⁻¹)
        ≤ _ := hsum_le
      _ = _ := hA_eq
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) :=
        mul_le_mul hgeom hih (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)

lemma totient_div_self_eq_prod (d : ℕ) (hd : d ≠ 0) :
    (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h1 := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at h1
  have htot0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)).ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hprod0 : (∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    intro heq
    have : (1 : ℝ) = (p : ℝ)⁻¹ := by linarith
    have : (p : ℝ) = 1 := by
      have := congrArg Inv.inv this
      simpa using this.symm
    linarith
  have hrec : (∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp [hp0, (by linarith : (p : ℝ) - 1 ≠ 0)]
  rw [← hrec, h1]
  field_simp [hd0, hprod0]

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact squarefree_one
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right (fun q hq => (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq)))
    rw [Finset.prod_insert hpS]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hS'⟩

lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hne : ∏ q ∈ S, q ≠ 0 := (Finset.prod_pos (fun q hq => (hS' q hq).pos)).ne'
    rw [Finset.prod_insert hpS, Nat.primeFactors_mul hp.ne_zero hne, hp.primeFactors, ih hS',
      Finset.singleton_union]

private lemma gcd_mul_coprime_cancel {a b P : ℕ} (ha : a ∣ P) (hb : Nat.Coprime b P) :
    Nat.gcd (a * b) P = a := by
  apply Nat.dvd_antisymm
  · exact (hb.symm.coprime_dvd_left (Nat.gcd_dvd_right (a * b) P)).dvd_of_dvd_mul_right
      (Nat.gcd_dvd_left (a * b) P)
  · exact Nat.dvd_gcd (dvd_mul_right a b) ha

private lemma prod_dvd_of_nat_coprime {α : Type*} (s : Finset α) (f : α → ℕ) (n : ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ n) : (∏ a ∈ s, f a) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop_a : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right (fun b hb => hcop a (Finset.mem_insert_self a s) b
        (Finset.mem_insert_of_mem hb) (fun hab => has (hab ▸ hb)))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy) hxy) (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))

private lemma sum_inv_psiSieve_divisors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    ∑ d₁ ∈ (∏ p ∈ S, p).divisors, (psiSieve d₁)⁻¹ =
      ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hP_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS_pr p hp).pos)
  have hP_sq : Squarefree (∏ p ∈ S, p) := squarefree_prod_primes S hS_pr
  have hP_pf : (∏ p ∈ S, p).primeFactors = S := primeFactors_prod_primes S hS_pr
  have hbij : ∑ d₁ ∈ (∏ p ∈ S, p).divisors, (psiSieve d₁)⁻¹ =
      ∑ T ∈ S.powerset, ∏ p ∈ T, ((p : ℝ) - 2)⁻¹ := by
    refine Finset.sum_bij (fun d₁ _ => d₁.primeFactors) ?_ ?_ ?_ ?_
    · intro d₁ hd₁
      rw [Finset.mem_powerset, ← hP_pf]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd₁) hP_pos.ne'
    · intro a ha b hb hab
      have ha_sq := hP_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
      have hb_sq := hP_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
      rw [← Nat.prod_primeFactors_of_squarefree ha_sq,
          ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
    · intro T hT
      have hT' : T ⊆ S := Finset.mem_powerset.mp hT
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => hS_pr p (hT' hp)
      exact ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ id hT', hP_pos.ne'⟩,
        primeFactors_prod_primes T hT_pr⟩
    · intro d₁ _
      unfold psiSieve
      rw [Finset.prod_inv_distrib]
  rw [hbij, ← Finset.prod_one_add (f := fun p : ℕ => ((p : ℝ) - 2)⁻¹) S]
  apply Finset.prod_congr rfl
  intro p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
  have hne : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hne]; ring

private lemma selbergG_split_D1_D2 {N R Y : ℕ} (hN : Even N)
    (_hR : (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p) ≤ R) :
    (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      (∑ d₂ ∈ (Finset.Icc 1 (R / (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p))).filter
        (fun d => Squarefree d ∧ Nat.Coprime d (2 * N * (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p))),
        (psiSieve d₂)⁻¹) ≤
      selbergG N R := by
  set S_Y := (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  set P_Y := ∏ p ∈ S_Y, p
  set D2 := (Finset.Icc 1 (R / P_Y)).filter (fun d => Squarefree d ∧ Nat.Coprime d (2 * N * P_Y))
  have hS_Y_pr : ∀ p ∈ S_Y, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hS_Y_gt2 : ∀ p ∈ S_Y, p.Prime ∧ 2 < p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩
  have hPY_pos : 0 < P_Y := Finset.prod_pos (fun p hp => (hS_Y_pr p hp).pos)
  have hPY_sq : Squarefree P_Y := squarefree_prod_primes S_Y hS_Y_pr
  have hPY_cop : Nat.Coprime P_Y N :=
    Nat.Coprime.prod_left (fun p hp => (hS_Y_pr p hp).coprime_iff_not_dvd.mpr
      (Finset.mem_filter.mp hp).2.2)
  set D1 : Finset ℕ := P_Y.divisors
  have hD1_prod : ∑ d₁ ∈ D1, (psiSieve d₁)⁻¹ =
      ∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    sum_inv_psiSieve_divisors hS_Y_gt2
  rw [← hD1_prod, Finset.sum_mul_sum, ← Finset.sum_product']
  let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  have hmem : ∀ x ∈ D1 ×ˢ D2, f x ∈ Dset N R := by
    rintro ⟨d₁, d₂⟩ hx
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hx
    have hd₁_dvd : d₁ ∣ P_Y := Nat.dvd_of_mem_divisors hd₁
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_mem_divisors hd₁
    have hd₁_le : d₁ ≤ P_Y := Nat.le_of_dvd hPY_pos hd₁_dvd
    have hd₂_f := Finset.mem_filter.mp hd₂
    have hd₂_pos : 1 ≤ d₂ := (Finset.mem_Icc.mp hd₂_f.1).1
    have hd₂_M : d₂ ≤ R / P_Y := (Finset.mem_Icc.mp hd₂_f.1).2
    have hd₂_copN : Nat.Coprime d₂ N :=
      hd₂_f.2.2.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left N 2) P_Y)
    have hd₂_copPY : Nat.Coprime d₂ P_Y :=
      hd₂_f.2.2.coprime_dvd_right (dvd_mul_left P_Y (2 * N))
    have hcop12 : Nat.Coprime d₁ d₂ := hd₂_copPY.symm.coprime_dvd_left hd₁_dvd
    apply mem_Dset_iff.mpr
    refine ⟨Nat.mul_pos hd₁_pos hd₂_pos, ?_,
      (Nat.squarefree_mul hcop12).mpr ⟨hPY_sq.squarefree_of_dvd hd₁_dvd, hd₂_f.2.1⟩,
      Nat.Coprime.mul_left (hPY_cop.coprime_dvd_left hd₁_dvd) hd₂_copN⟩
    calc d₁ * d₂ ≤ P_Y * (R / P_Y) := Nat.mul_le_mul hd₁_le hd₂_M
      _ ≤ R := Nat.mul_div_le R P_Y
  have himg : (∑ x ∈ D1 ×ˢ D2, (psiSieve (f x))⁻¹) =
      ∑ m ∈ (D1 ×ˢ D2).image f, (psiSieve m)⁻¹ := by
    refine (Finset.sum_image (f := fun m => (psiSieve m)⁻¹) ?_).symm
    rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hab
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
    have ha₁_dvd : a₁ ∣ P_Y := Nat.dvd_of_mem_divisors ha₁
    have hb₁_dvd : b₁ ∣ P_Y := Nat.dvd_of_mem_divisors hb₁
    have ha₂_cop : Nat.Coprime a₂ P_Y :=
      ((Finset.mem_filter.mp ha₂).2.2).coprime_dvd_right (dvd_mul_left P_Y (2 * N))
    have hb₂_cop : Nat.Coprime b₂ P_Y :=
      ((Finset.mem_filter.mp hb₂).2.2).coprime_dvd_right (dvd_mul_left P_Y (2 * N))
    have hgcd_a : Nat.gcd (a₁ * a₂) P_Y = a₁ := gcd_mul_coprime_cancel ha₁_dvd ha₂_cop
    have hgcd_b : Nat.gcd (b₁ * b₂) P_Y = b₁ := gcd_mul_coprime_cancel hb₁_dvd hb₂_cop
    have h1 : a₁ = b₁ := by
      calc a₁ = Nat.gcd (a₁ * a₂) P_Y := hgcd_a.symm
        _ = Nat.gcd (b₁ * b₂) P_Y := by rw [show a₁ * a₂ = b₁ * b₂ from hab]
        _ = b₁ := hgcd_b
    have ha₁_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha₁
    have h2 : a₂ = b₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos (by simpa [f, h1] using hab)
    exact Prod.ext h1 h2
  calc ∑ x ∈ D1 ×ˢ D2, (psiSieve x.1)⁻¹ * (psiSieve x.2)⁻¹
      = ∑ x ∈ D1 ×ˢ D2, (psiSieve (f x))⁻¹ := by
        apply Finset.sum_congr rfl
        rintro ⟨d₁, d₂⟩ hx
        obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hx
        have hd₁_pos : d₁ ≠ 0 := (Nat.pos_of_mem_divisors hd₁).ne'
        have hd₂_pos : d₂ ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
          omega
        have hd₂_copPY : Nat.Coprime d₂ P_Y :=
          ((Finset.mem_filter.mp hd₂).2.2).coprime_dvd_right (dvd_mul_left P_Y (2 * N))
        have hcop12 : Nat.Coprime d₁ d₂ :=
          hd₂_copPY.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hd₁)
        rw [← mul_inv, psiSieve_mul_of_coprime hd₁_pos hd₂_pos hcop12]
    _ = ∑ m ∈ (D1 ×ˢ D2).image f, (psiSieve m)⁻¹ := himg
    _ ≤ ∑ m ∈ Dset N R, (psiSieve m)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
          exact hmem x hx
        · intro m hm _
          exact (inv_pos.mpr (psiSieve_pos hN (mem_Dset_iff.mp hm).2.2.2)).le

private lemma harmonic_le_prod_D2 {N M P_Y : ℕ} (hN : Even N) (hN0 : 0 < N) (hPY : 0 < P_Y) :
    let K := 2 * N * P_Y
    let D2 := (Finset.Icc 1 M).filter (fun d => Squarefree d ∧ Nat.Coprime d K)
    (harmonic M : ℝ) ≤
      (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) * ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ := by
  intro K D2
  have hK0 : K ≠ 0 := by positivity
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  let U := (Finset.Icc 1 M).filter (fun u => u.primeFactors ⊆ K.primeFactors)
  let D2_inner (d₂ : ℕ) := (Finset.Icc 1 M).filter (fun w => w.primeFactors ⊆ d₂.primeFactors)
  have hsplit_n : ∀ n ∈ Finset.Icc 1 M, ∃ u ∈ U, ∃ d₂ ∈ D2, ∃ w ∈ D2_inner d₂, n = u * (d₂ * w) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    let v : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ K), p ^ (n.factorization p)
    let u : ℕ := n / v
    have hv_dvd : v ∣ n := by
      apply prod_dvd_of_nat_coprime
      · intro p hp q hq hpq
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hpq).pow _ _
      · intro p _
        exact Nat.ordProj_dvd n p
    have huv : u * v = n := Nat.div_mul_cancel hv_dvd
    have hv1 : 1 ≤ v := Finset.prod_pos (fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _)
    have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at huv; omega)
    have huM : u ≤ M := (Nat.div_le_self n v).trans hnM
    have hvM : v ≤ M := (Nat.le_of_dvd hn1 hv_dvd).trans hnM
    have hv_copK : Nat.Coprime v K :=
      Nat.Coprime.prod_left (fun p hp =>
        ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
          (Finset.mem_filter.mp hp).2).pow_left _)
    have hu_pf : u.primeFactors ⊆ K.primeFactors := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_u : p ∣ u := Nat.dvd_of_mem_primeFactors hp
      have hp_dvd_n : p ∣ n := hp_dvd_u.trans (Nat.div_dvd_of_dvd hv_dvd)
      have hpk : p ∣ K := by
        by_contra hnot
        have hmem_f : p ∈ n.primeFactors.filter (fun p => ¬ p ∣ K) :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_n, by omega⟩, hnot⟩
        have hpow_dvd : p ^ (n.factorization p) ∣ v := Finset.dvd_prod_of_mem _ hmem_f
        have hu_cop : ¬ p ∣ u := by
          have hfact_v : v.factorization p = n.factorization p := by
            have h1 := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hv_dvd p
            have h2 : n.factorization p ≤ v.factorization p :=
              (hp_pr.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd
            omega
          have hfact_mul : (u * v).factorization p = u.factorization p + v.factorization p := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
          rw [huv] at hfact_mul
          have : u.factorization p = 0 := by omega
          exact fun h => by
            have := (hp_pr.dvd_iff_one_le_factorization (by omega)).mp h
            omega
        exact hu_cop hp_dvd_u
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpk, hK0⟩
    let d₂ := ∏ p ∈ v.primeFactors, p
    let w := v / d₂
    have hd₂_pr : ∀ p ∈ v.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hd₂_dvd : d₂ ∣ v := by
      apply prod_dvd_of_nat_coprime
      · intro p hp q hq hpq
        exact (Nat.coprime_primes (hd₂_pr p hp) (hd₂_pr q hq)).mpr hpq
      · intro p hp
        exact Nat.dvd_of_mem_primeFactors hp
    have hd₂w : d₂ * w = v := Nat.mul_div_cancel' hd₂_dvd
    have hd₂_pos : 1 ≤ d₂ := Finset.prod_pos (fun p hp => (hd₂_pr p hp).pos)
    have hd₂_le : d₂ ≤ M := (Nat.le_of_dvd hv1 hd₂_dvd).trans hvM
    have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd₂w; omega)
    have hw_le : w ≤ M := (Nat.div_le_self v d₂).trans hvM
    have hd₂_pf : d₂.primeFactors = v.primeFactors := primeFactors_prod_primes _ hd₂_pr
    have hw_pf : w.primeFactors ⊆ d₂.primeFactors := by
      rw [hd₂_pf]
      exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd₂_dvd) (by omega)
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huM⟩, hu_pf⟩,
      d₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₂_pos, hd₂_le⟩,
        squarefree_prod_primes _ hd₂_pr, hv_copK.coprime_dvd_left hd₂_dvd⟩,
      w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw_pos, hw_le⟩, hw_pf⟩, ?_⟩
    rw [hd₂w, huv]
  let Tset := U.sigma (fun _ => D2.sigma D2_inner)
  let mul3 : (Σ _ : ℕ, Σ d₂ : ℕ, ℕ) → ℕ := fun x => x.1 * (x.2.1 * x.2.2)
  have hcov : Finset.Icc 1 M ⊆ Tset.image mul3 := by
    intro n hn
    obtain ⟨u, hu, d₂, hd₂, w, hw, rfl⟩ := hsplit_n n hn
    exact Finset.mem_image.mpr ⟨⟨u, ⟨d₂, w⟩⟩, Finset.mem_sigma.mpr ⟨hu, Finset.mem_sigma.mpr ⟨hd₂, hw⟩⟩, rfl⟩
  have hsum1 : (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ≤
      (∑ u ∈ U, (u : ℝ)⁻¹) * ∑ d₂ ∈ D2, (d₂ : ℝ)⁻¹ * ∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹ := by
    calc (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹)
        ≤ ∑ n ∈ Tset.image mul3, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ Tset, (mul3 x : ℝ)⁻¹ :=
          sum_image_le_of_nonneg Tset mul3 (fun n : ℕ => (n : ℝ)⁻¹) (fun _ => by positivity)
      _ = (∑ u ∈ U, (u : ℝ)⁻¹) * ∑ d₂ ∈ D2, (d₂ : ℝ)⁻¹ * ∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹ := by
          dsimp [Tset, mul3]
          rw [Finset.sum_sigma, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_sigma, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d₂ _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          push_cast
          ring
  have hu_bound : (∑ u ∈ U, (u : ℝ)⁻¹) ≤ ∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    primeFactors_subset_sum_inv_le K.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) M
  have hd₂_bound : (∑ d₂ ∈ D2, (d₂ : ℝ)⁻¹ * ∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹) ≤
      ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ := by
    apply Finset.sum_le_sum
    intro d₂ hd₂
    have hd₂_f := Finset.mem_filter.mp hd₂
    have hd₂_pos : 1 ≤ d₂ := (Finset.mem_Icc.mp hd₂_f.1).1
    have hd₂_sq : Squarefree d₂ := hd₂_f.2.1
    have hw_bound : (∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹) ≤
        ∏ p ∈ d₂.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
      primeFactors_subset_sum_inv_le d₂.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) M
    have htot_eq : (d₂ : ℝ)⁻¹ * ∏ p ∈ d₂.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
        (d₂.totient : ℝ)⁻¹ := by
      rw [← totient_div_self_eq_prod d₂ (by omega)]
      have hd₂R : (d₂ : ℝ) ≠ 0 := by positivity
      field_simp [hd₂R]
    have hpsi_le : (d₂.totient : ℝ)⁻¹ ≤ (psiSieve d₂)⁻¹ := by
      have hd₂_copN : Nat.Coprime d₂ N :=
        hd₂_f.2.2.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left N 2) P_Y)
      exact inv_anti₀ (psiSieve_pos hN hd₂_copN) (psiSieve_le_totient hd₂_sq (by omega))
    calc (d₂ : ℝ)⁻¹ * ∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹
        ≤ (d₂ : ℝ)⁻¹ * ∏ p ∈ d₂.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hw_bound (by positivity)
      _ = (d₂.totient : ℝ)⁻¹ := htot_eq
      _ ≤ (psiSieve d₂)⁻¹ := hpsi_le
  exact hsum1.trans (mul_le_mul hu_bound hd₂_bound (Finset.sum_nonneg (fun _ _ => by positivity))
    (Finset.prod_nonneg (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity)))

lemma selbergG_lower_bound {N R Y : ℕ} (hN : Even N) (hN0 : 0 < N)
    (hR : (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p) ≤ R) :
    (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
        Real.log ((R : ℝ) / (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p : ℕ)) ≤
      selbergG N R := by
  let S_Y := (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  let P_Y := ∏ p ∈ S_Y, p
  have hS_Y_pr : ∀ p ∈ S_Y, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPY_pos : 0 < P_Y := Finset.prod_pos (fun p hp => (hS_Y_pr p hp).pos)
  have hPY_pf : P_Y.primeFactors = S_Y := primeFactors_prod_primes S_Y hS_Y_pr
  let M : ℕ := R / P_Y
  let K : ℕ := 2 * N * P_Y
  let D2 : Finset ℕ := (Finset.Icc 1 M).filter (fun d => Squarefree d ∧ Nat.Coprime d K)
  have hG_ge : (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) * (∑ d₂ ∈ D2, (psiSieve d₂)⁻¹) ≤
      selbergG N R := selbergG_split_D1_D2 hN hR
  have hharm_le : (harmonic M : ℝ) ≤
      (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) * ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ :=
    harmonic_le_prod_D2 hN hN0 hPY_pos
  have hK_pf : K.primeFactors = insert 2 (S_Y ∪ N.primeFactors.filter (2 < ·)) := by
    ext p
    simp only [K, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or, Finset.mem_insert,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hp_dvd, _⟩
      by_cases hp2 : p = 2
      · left; exact hp2
      · right
        have hp_gt2 : 2 < p := by have := hp.two_le; omega
        rcases hp.dvd_mul.mp hp_dvd with h2N | hPY
        · rcases hp.dvd_mul.mp h2N with h2 | hN_dvd
          · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
          · right; exact ⟨⟨hp, hN_dvd, hN0.ne'⟩, hp_gt2⟩
        · left
          have hmem : p ∈ P_Y.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hPY, hPY_pos.ne'⟩
          rw [hPY_pf] at hmem
          exact hmem
    · intro hcase
      rcases hcase with hp2 | hSY | ⟨⟨hp, hpN, _⟩, _⟩
      · rw [hp2]
        exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_mul_right 2 N) P_Y,
          ⟨⟨by decide, hN0.ne'⟩, hPY_pos.ne'⟩⟩
      · exact ⟨hS_Y_pr p hSY, (Finset.dvd_prod_of_mem (fun q : ℕ => q) hSY).trans (dvd_mul_left P_Y (2 * N)),
          ⟨⟨by decide, hN0.ne'⟩, hPY_pos.ne'⟩⟩
      · exact ⟨hp, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpN 2) P_Y,
          ⟨⟨by decide, hN0.ne'⟩, hPY_pos.ne'⟩⟩
  have h2_notin : 2 ∉ S_Y ∪ N.primeFactors.filter (2 < ·) := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, S_Y]
    rintro (⟨⟨h3, _⟩, _⟩ | ⟨_, h2⟩) <;> omega
  have hdisj : Disjoint S_Y (N.primeFactors.filter (2 < ·)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp1).2.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp2).1)
  have hK_prod : ∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      (2 : ℝ) * (∏ p ∈ S_Y, ((p : ℝ) / ((p : ℝ) - 1))) *
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [hK_pf, Finset.prod_insert h2_notin, Finset.prod_union hdisj]
    norm_num [mul_assoc]
  have hS_Y_split : ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ =
      (∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        ∏ p ∈ ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N), (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.Icc 3 Y).filter Nat.Prime) (fun p => ¬ p ∣ N)]
    have hS1 : ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => ¬ p ∣ N) = S_Y := by
      ext p; simp [S_Y, Finset.mem_filter, and_comm, and_assoc]
    have hS2 : ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => ¬ ¬ p ∣ N) =
        ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N) := by
      ext p; simp
    rw [hS1, hS2]
  have hS_Y_match : (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      (∏ p ∈ S_Y, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ =
      ∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    change (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (∏ p ∈ S_Y, (((p : ℝ) / ((p : ℝ) - 1))⁻¹)) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have h3 : (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 := by
      field_simp [h1]; ring
    rw [h3, inv_div, inv_div]
    field_simp [hp0, h1, h2]
  have hN_match : (∏ p ∈ ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
      (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1))) ≤
      (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
    let A_Y := ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N)
    let B_N := N.primeFactors.filter (2 < ·)
    have hsub : A_Y ⊆ B_N := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp2 := Finset.mem_filter.mp hp1.1
      have hp3 := (Finset.mem_Icc.mp hp2.1).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp2.2, hp1.2, hN0.ne'⟩, by omega⟩
    have hsplit_num : ∏ p ∈ B_N, (((p : ℝ) - 2) / ((p : ℝ) - 1)) =
        (∏ p ∈ B_N \ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
          ∏ p ∈ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1)) :=
      (Finset.prod_sdiff hsub).symm
    have hsplit_den : ∏ p ∈ B_N, ((p : ℝ) / ((p : ℝ) - 1)) =
        (∏ p ∈ B_N \ A_Y, ((p : ℝ) / ((p : ℝ) - 1))) *
          ∏ p ∈ A_Y, ((p : ℝ) / ((p : ℝ) - 1)) :=
      (Finset.prod_sdiff hsub).symm
    change (∏ p ∈ A_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        (∏ p ∈ B_N, (((p : ℝ) - 2) / ((p : ℝ) - 1))) ≤
      (∏ p ∈ B_N, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹
    rw [hsplit_num, hsplit_den, mul_inv]
    rw [← Finset.prod_inv_distrib (s := B_N \ A_Y), ← Finset.prod_inv_distrib (s := A_Y)]
    have hrearr : (∏ p ∈ A_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        ((∏ p ∈ B_N \ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
          ∏ p ∈ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) =
        (∏ p ∈ B_N \ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
          ((∏ p ∈ A_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
            ∏ p ∈ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) := by ring
    rw [hrearr, ← Finset.prod_mul_distrib]
    apply mul_le_mul
    · apply prod_le_prod_nonneg
      · intro p hp
        have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
        have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        positivity
      · intro p hp
        have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
        have hp0 : (0 : ℝ) < p := by linarith
        have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [inv_div, div_le_div_iff₀ h1 hp0]
        nlinarith
    · apply prod_le_prod_nonneg
      · intro p hp
        have hpA := Finset.mem_filter.mp hp
        have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA.1).1).1
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
        have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hlt : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
        have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith
        positivity
      · intro p hp
        have hpA := Finset.mem_filter.mp hp
        have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA.1).1).1
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have h3 : (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 := by
          field_simp [h1]; ring
        rw [h3, inv_div, inv_div]
        exact le_of_eq (by field_simp [hp0, h1, h2])
    · apply Finset.prod_nonneg
      intro p hp
      have hpA := Finset.mem_filter.mp hp
      have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA.1).1).1
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hlt : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith
      positivity
    · apply Finset.prod_nonneg
      intro p hp
      have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
  have hlog_harm : Real.log ((R : ℝ) / (P_Y : ℝ)) ≤ (harmonic M : ℝ) := by
    have hMPY : (R : ℝ) / (P_Y : ℝ) ≤ (M : ℝ) + 1 := by
      have h1 : R < P_Y * (M + 1) := by
        have hdiv := Nat.lt_div_mul_add hPY_pos (a := R)
        change R < R / P_Y * P_Y + P_Y at hdiv
        dsimp [M]
        nlinarith
      have h1r : (R : ℝ) < (P_Y : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast h1
      exact (div_le_iff₀ (by exact_mod_cast hPY_pos)).mpr (by linarith)
    have hlog1 := Real.log_le_log (div_pos (by exact_mod_cast (lt_of_lt_of_le hPY_pos hR))
      (by exact_mod_cast hPY_pos)) hMPY
    exact hlog1.trans (by simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic M)
  have hK_prod_pos : 0 < ∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hD2_ge : (harmonic M : ℝ) * (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ ≤
      ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hK_prod_pos).mpr (by simpa [mul_comm] using hharm_le)
  have hlog_nn : 0 ≤ Real.log ((R : ℝ) / (P_Y : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by exact_mod_cast hPY_pos)]
    simpa using (show (P_Y : ℝ) ≤ (R : ℝ) by exact_mod_cast hR)
  have hD1_nn : 0 ≤ ∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  have hSY_nn : 0 ≤ ∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
    rw [← hS_Y_match]
    refine mul_nonneg hD1_nn (inv_nonneg.mpr (Finset.prod_nonneg (fun p hp => by
      have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity)))
  have hstep1 : (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
      (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1))) ≤
      (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
    calc (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
          (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1)))
        = (1 / 2 : ℝ) * (∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
            ((∏ p ∈ ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N),
                (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
              (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1)))) := by
            rw [hS_Y_split]; ring
      _ ≤ (1 / 2 : ℝ) * (∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
            (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ :=
            mul_le_mul_of_nonneg_left hN_match (mul_nonneg (by norm_num) hSY_nn)
      _ = (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
            rw [hK_prod, ← hS_Y_match, mul_inv, mul_inv]
            ring
  have hstep2 : Real.log ((R : ℝ) / (P_Y : ℝ)) *
      (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ ≤ ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ :=
    (mul_le_mul_of_nonneg_right hlog_harm (inv_nonneg.mpr hK_prod_pos.le)).trans hD2_ge
  calc (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
        Real.log ((R : ℝ) / (P_Y : ℝ))
      ≤ ((∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹) *
          Real.log ((R : ℝ) / (P_Y : ℝ)) :=
        mul_le_mul_of_nonneg_right hstep1 hlog_nn
    _ = (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (Real.log ((R : ℝ) / (P_Y : ℝ)) * (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹) := by
        ring
    _ ≤ (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) * ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ :=
        mul_le_mul_of_nonneg_left hstep2 hD1_nn
    _ ≤ selbergG N R := hG_ge

/-! ### Part B: Optimal Selberg upper sieve identity and remainder bound -/

def lambda (N R d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * (d.totient : ℝ) / selbergG N R *
    ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹

lemma lambda_one {N R : ℕ} (hR : 1 ≤ R) : lambda N R 1 = 1 := by
  have hG : 1 ≤ selbergG N R := one_le_selbergG hR
  unfold lambda
  have hf : (Dset N R).filter (fun m => 1 ∣ m) = Dset N R := by
    ext m; simp
  rw [hf, ArithmeticFunction.moebius_apply_one, Nat.totient_one]
  change (1 : ℝ) * (1 : ℝ) / selbergG N R * selbergG N R = 1
  have hG0 : selbergG N R ≠ 0 := by linarith
  field_simp [hG0]

lemma sum_divisors_moebius_real (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)
  have hz := congrArg (fun f : ArithmeticFunction ℝ => f n) h
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y =>
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) x) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) y))] at hz
  have h1 : (1 : ArithmeticFunction ℝ) n = if n = 1 then 1 else 0 := by
    by_cases hn1 : n = 1
    · subst hn1; simp
    · simp [ArithmeticFunction.one_apply_ne hn1, hn1]
  rw [h1] at hz
  rw [← hz]
  apply Finset.sum_congr rfl
  intro d hd
  have hqd : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)).ne'
  simp [ArithmeticFunction.zeta_apply, hqd]

lemma sum_div_totient_eq_mu_div_psi {N R m : ℕ} (hN : Even N) (hR : 1 ≤ R)
    (hm : m ∈ Dset N R) :
    (∑ d ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d / (d.totient : ℝ)) =
      (ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m) := by
  have hG : 1 ≤ selbergG N R := one_le_selbergG hR
  have hG0 : selbergG N R ≠ 0 := by linarith
  have hm_pos : 1 ≤ m := (mem_Dset_iff.mp hm).1
  have hm_cop : Nat.Coprime m N := (mem_Dset_iff.mp hm).2.2.2
  have hpsi_pos : 0 < psiSieve m := psiSieve_pos hN hm_cop
  have hstep1 : (∑ d ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d / (d.totient : ℝ)) =
      (selbergG N R)⁻¹ * ∑ d ∈ (Dset N R).filter (fun d => m ∣ d),
        ∑ k ∈ (Dset N R).filter (fun k => d ∣ k), (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_pos : 1 ≤ d := (mem_Dset_iff.mp (Finset.mem_filter.mp hd).1).1
    have htot0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd_pos).ne'
    unfold lambda
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [htot0, hG0]
  rw [hstep1]
  have hswap : (∑ d ∈ (Dset N R).filter (fun d => m ∣ d),
      ∑ k ∈ (Dset N R).filter (fun k => d ∣ k), (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹) =
      ∑ k ∈ (Dset N R).filter (fun k => m ∣ k),
        (psiSieve k)⁻¹ * ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) := by
    let P1 := (Dset N R).filter (fun d => m ∣ d)
    let P2 := (Dset N R).filter (fun k => m ∣ k)
    have hleft : (∑ d ∈ P1, ∑ k ∈ (Dset N R).filter (fun k => d ∣ k),
        (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹) =
        ∑ d ∈ P1, ∑ k ∈ P2, if d ∣ k then (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hmd : m ∣ d := (Finset.mem_filter.mp hd).2
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [P2, Finset.mem_filter]
      exact ⟨fun ⟨hkD, hdk⟩ => ⟨⟨hkD, hmd.trans hdk⟩, hdk⟩, fun ⟨⟨hkD, _⟩, hdk⟩ => ⟨hkD, hdk⟩⟩
    have hright : (∑ k ∈ P2, (psiSieve k)⁻¹ *
        ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ)) =
        ∑ k ∈ P2, ∑ d ∈ P1, if d ∣ k then (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkD := (Finset.mem_filter.mp hk).1
      have hk_pos : 1 ≤ k := (mem_Dset_iff.mp hkD).1
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hf : P1.filter (fun d => d ∣ k) = k.divisors.filter (fun d => m ∣ d) := by
        ext d
        simp only [P1, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, hmd⟩, hdk⟩
          exact ⟨⟨hdk, by omega⟩, hmd⟩
        · rintro ⟨⟨hdk, _⟩, hmd⟩
          exact ⟨⟨dvd_mem_Dset hkD hdk, hmd⟩, hdk⟩
      rw [hf]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hleft, Finset.sum_comm, ← hright]
  rw [hswap]
  have hinner : ∀ k ∈ (Dset N R).filter (fun k => m ∣ k),
      (psiSieve k)⁻¹ * ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) =
      if k = m then (ArithmeticFunction.moebius m : ℝ) * (psiSieve m)⁻¹ else 0 := by
    intro k hk
    have hkD := (Finset.mem_filter.mp hk).1
    have hmk := (Finset.mem_filter.mp hk).2
    have hk_pos : 1 ≤ k := (mem_Dset_iff.mp hkD).1
    have hk_sq : Squarefree k := (mem_Dset_iff.mp hkD).2.2.1
    have hdiv_bij : ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) =
        ∑ e ∈ (k / m).divisors, (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius e : ℝ) := by
      refine Finset.sum_bij (fun d _ => d / m) ?_ ?_ ?_ ?_
      · intro d hd
        have hdm := (Finset.mem_filter.mp hd).2
        have hdk := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hdm hdk,
          (Nat.div_pos (Nat.le_of_dvd hk_pos hmk) hm_pos).ne'⟩
      · intro a ha b hb hab
        have ham := (Finset.mem_filter.mp ha).2
        have hbm := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' ham, ← Nat.mul_div_cancel' hbm, hab]
      · intro e he
        have he_dvd := Nat.dvd_of_mem_divisors he
        have hm_dvd_me : m ∣ m * e := dvd_mul_right m e
        have hme_dvd_k : m * e ∣ k := by
          have := Nat.mul_dvd_mul_left m he_dvd
          rwa [Nat.mul_div_cancel' hmk] at this
        exact ⟨m * e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hme_dvd_k, by omega⟩, hm_dvd_me⟩,
          Nat.mul_div_cancel_left e hm_pos⟩
      · intro d hd
        have hdm := (Finset.mem_filter.mp hd).2
        have hdk := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hmd_eq : m * (d / m) = d := Nat.mul_div_cancel' hdm
        have hcop_me : Nat.Coprime m (d / m) := by
          have hd_sq := hk_sq.squarefree_of_dvd hdk
          rw [← hmd_eq] at hd_sq
          exact Nat.coprime_of_squarefree_mul hd_sq
        conv_lhs => rw [← hmd_eq]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_me, Int.cast_mul]
    rw [hdiv_bij, ← Finset.mul_sum,
        sum_divisors_moebius_real (k / m) (Nat.div_pos (Nat.le_of_dvd hk_pos hmk) hm_pos)]
    have hkm_iff : k / m = 1 ↔ k = m := by
      constructor
      · intro h
        have := congrArg (m * ·) h
        simpa [Nat.mul_div_cancel' hmk] using this
      · rintro rfl
        exact Nat.div_self hm_pos
    simp only [hkm_iff]
    split_ifs with hkm
    · subst hkm; ring
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_filter.mpr ⟨hm, dvd_rfl⟩)]
  field_simp [hG0, hpsi_pos.ne']

lemma totient_lcm_mul_gcd_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ((Nat.lcm a b).totient : ℝ) * ((Nat.gcd a b).totient : ℝ) =
      (a.totient : ℝ) * (b.totient : ℝ) := by
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hgcd0 : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)).ne'
  have hlcm_sq : Squarefree (Nat.lcm a b) := by
    rw [Nat.squarefree_iff_factorization_le_one hlcm0]
    intro p
    by_cases hp : p.Prime
    · have ha1 := (Nat.squarefree_iff_factorization_le_one ha0).mp ha p
      have hb1 := (Nat.squarefree_iff_factorization_le_one hb0).mp hb p
      rw [Nat.factorization_lcm ha0 hb0]
      simp [max_le_iff, ha1, hb1]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hgcd_sq : Squarefree (Nat.gcd a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  rw [totient_eq_prod_sub_one_of_squarefree hlcm_sq hlcm0,
      totient_eq_prod_sub_one_of_squarefree hgcd_sq hgcd0,
      totient_eq_prod_sub_one_of_squarefree ha ha0,
      totient_eq_prod_sub_one_of_squarefree hb hb0]
  have hlcm_pf : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_union]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      rcases hp.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd_mul a b)) with ha_d | hb_d
      · left; exact ⟨hp, ha_d, ha0⟩
      · right; exact ⟨hp, hb_d, hb0⟩
    · rintro (⟨hp, ha_d, _⟩ | ⟨hp, hb_d, _⟩)
      · exact ⟨hp, ha_d.trans (Nat.dvd_lcm_left a b), hlcm0⟩
      · exact ⟨hp, hb_d.trans (Nat.dvd_lcm_right a b), hlcm0⟩
  have hgcd_pf : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_inter, Nat.dvd_gcd_iff]
    tauto
  rw [hlcm_pf, hgcd_pf, Finset.prod_union_inter]

lemma totient_eq_sum_psiSieve_divisors {g : ℕ} (hg : Squarefree g) (hg0 : g ≠ 0) :
    (g.totient : ℝ) = ∑ m ∈ g.divisors, psiSieve m := by
  rw [totient_eq_prod_sub_one_of_squarefree hg hg0]
  have hpa := Finset.prod_one_add (f := fun p : ℕ => (p : ℝ) - 2) g.primeFactors
  have heq : ∏ p ∈ g.primeFactors, ((p : ℝ) - 1) =
      ∏ p ∈ g.primeFactors, (1 + ((p : ℝ) - 2)) := by
    apply Finset.prod_congr rfl; intro p _; ring
  rw [heq, hpa]
  refine (Finset.sum_bij (fun m _ => m.primeFactors) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hm) hg0
  · intro a ha b hb hab
    have hasq := hg.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hbsq := hg.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    rw [← Nat.prod_primeFactors_of_squarefree hasq,
        ← Nat.prod_primeFactors_of_squarefree hbsq, hab]
  · intro T hT
    have hT' : T ⊆ g.primeFactors := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT' hp)
    refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_, hg0⟩, primeFactors_prod_primes T hT_pr⟩
    calc ∏ p ∈ T, p ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ id hT'
      _ = g := Nat.prod_primeFactors_of_squarefree hg
  · intro m _
    rfl

lemma selberg_main_form {N R : ℕ} (hN : Even N) (hR : 1 ≤ R) :
    (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) =
      (selbergG N R)⁻¹ := by
  have hG : 1 ≤ selbergG N R := one_le_selbergG hR
  have hG0 : selbergG N R ≠ 0 := by linarith
  have hrew : ∀ d₁ ∈ Dset N R, ∀ d₂ ∈ Dset N R,
      lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ) =
      ∑ m ∈ (Nat.gcd d₁ d₂).divisors,
        psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ)) := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := mem_Dset_iff.mp hd₁
    have h2 := mem_Dset_iff.mp hd₂
    have ht1 : (d₁.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h1.1).ne'
    have ht2 : (d₂.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h2.1).ne'
    have htlcm : ((Nat.lcm d₁ d₂).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)))).ne'
    have hg_sq : Squarefree (Nat.gcd d₁ d₂) := h1.2.2.1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hg0 : Nat.gcd d₁ d₂ ≠ 0 := (Nat.gcd_pos_of_pos_left d₂ h1.1).ne'
    have htot := totient_lcm_mul_gcd_of_squarefree h1.2.2.1 h2.2.2.1 (by omega) (by omega)
    have hsum_g : ((Nat.gcd d₁ d₂).totient : ℝ) = ∑ m ∈ (Nat.gcd d₁ d₂).divisors, psiSieve m :=
      totient_eq_sum_psiSieve_divisors hg_sq hg0
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← hsum_g]
    have hdiv_eq : ((Nat.gcd d₁ d₂).totient : ℝ) / ((d₁.totient : ℝ) * (d₂.totient : ℝ)) =
        ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ := by
      rw [← htot]
      field_simp [htlcm, (by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hg0)).ne' :
        ((Nat.gcd d₁ d₂).totient : ℝ) ≠ 0)]
    calc lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)
        = lambda N R d₁ * lambda N R d₂ * ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ = lambda N R d₁ * lambda N R d₂ *
            (((Nat.gcd d₁ d₂).totient : ℝ) / ((d₁.totient : ℝ) * (d₂.totient : ℝ))) := by
          rw [hdiv_eq]
      _ = ((Nat.gcd d₁ d₂).totient : ℝ) * (lambda N R d₁ / (d₁.totient : ℝ)) *
            (lambda N R d₂ / (d₂.totient : ℝ)) := by
          field_simp [ht1, ht2]
  have h1 : (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) =
      ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R, ∑ m ∈ Dset N R,
        if m ∣ d₁ ∧ m ∣ d₂ then
          psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ))
        else 0 := by
    apply Finset.sum_congr rfl
    intro d₁ hd₁
    apply Finset.sum_congr rfl
    intro d₂ hd₂
    rw [hrew d₁ hd₁ d₂ hd₂, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hd₁_pos : 1 ≤ d₁ := (mem_Dset_iff.mp hd₁).1
    have hg0 : Nat.gcd d₁ d₂ ≠ 0 := (Nat.gcd_pos_of_pos_left d₂ hd₁_pos).ne'
    constructor
    · rintro ⟨⟨hm1, hm2⟩, _⟩
      exact ⟨dvd_mem_Dset hd₁ hm1, hm1, hm2⟩
    · rintro ⟨_, hm1, hm2⟩
      exact ⟨⟨hm1, hm2⟩, hg0⟩
  have h2 : (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R, ∑ m ∈ Dset N R,
        if m ∣ d₁ ∧ m ∣ d₂ then
          psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ))
        else 0) =
      ∑ m ∈ Dset N R, psiSieve m *
        (∑ d₁ ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d₁ / (d₁.totient : ℝ)) *
        (∑ d₂ ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d₂ / (d₂.totient : ℝ)) := by
    have hinner_swap : ∀ d₁ ∈ Dset N R,
        (∑ d₂ ∈ Dset N R, ∑ m ∈ Dset N R,
          if m ∣ d₁ ∧ m ∣ d₂ then
            psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ))
          else 0) =
        ∑ m ∈ Dset N R, ∑ d₂ ∈ Dset N R,
          if m ∣ d₁ ∧ m ∣ d₂ then
            psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ))
          else 0 := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hinner_swap, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    conv_rhs =>
      arg 1
      rw [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d₁ _
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d₂ _
    by_cases hm1 : m ∣ d₁ <;> by_cases hm2 : m ∣ d₂ <;> simp [hm1, hm2, mul_assoc, mul_comm]
  rw [h1, h2]
  calc ∑ m ∈ Dset N R, psiSieve m *
          (∑ d₁ ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d₁ / (d₁.totient : ℝ)) *
          (∑ d₂ ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d₂ / (d₂.totient : ℝ))
      = ∑ m ∈ Dset N R, psiSieve m *
          ((ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m)) *
          ((ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m)) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [sum_div_totient_eq_mu_div_psi hN hR hm]
    _ = (selbergG N R)⁻¹ ^ 2 * ∑ m ∈ Dset N R, (psiSieve m)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm_sq : Squarefree m := (mem_Dset_iff.mp hm).2.2.1
        have hm_cop : Nat.Coprime m N := (mem_Dset_iff.mp hm).2.2.2
        have hpsi0 : psiSieve m ≠ 0 := (psiSieve_pos hN hm_cop).ne'
        have hmu_sq : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hm_sq]
          have h1z : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors m) ^ 2 = 1 := by
            rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors m) with h | h <;>
              rw [h] <;> norm_num
          exact_mod_cast h1z
        calc psiSieve m * ((ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m)) *
              ((ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m))
            = (ArithmeticFunction.moebius m : ℝ) ^ 2 * ((selbergG N R)⁻¹ ^ 2 * (psiSieve m)⁻¹) := by
              field_simp [hG0, hpsi0]
          _ = _ := by rw [hmu_sq, one_mul]
    _ = (selbergG N R)⁻¹ := by
        change (selbergG N R)⁻¹ ^ 2 * selbergG N R = (selbergG N R)⁻¹
        field_simp [hG0]

lemma abs_lambda_le_one {N R d : ℕ} (hN : Even N) (hR : 1 ≤ R) (hd : d ∈ Dset N R) :
    |lambda N R d| ≤ 1 := by
  have hG : 1 ≤ selbergG N R := one_le_selbergG hR
  have hG0 : selbergG N R ≠ 0 := by linarith
  have hd_mem := mem_Dset_iff.mp hd
  have hd_pos : 1 ≤ d := hd_mem.1
  have hd_sq : Squarefree d := hd_mem.2.2.1
  have hd_cop : Nat.Coprime d N := hd_mem.2.2.2
  have hpsi_d_pos : 0 < psiSieve d := psiSieve_pos hN hd_cop
  have htot_abs : |(d.totient : ℝ)| = d.totient := abs_of_nonneg (Nat.cast_nonneg _)
  have hG_abs : |selbergG N R| = selbergG N R := abs_of_pos (by linarith : 0 < selbergG N R)
  unfold lambda
  rw [abs_mul, abs_div, abs_mul, htot_abs, hG_abs]
  have hmu_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have hsum_nn : 0 ≤ ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹ :=
    Finset.sum_nonneg (fun m hm =>
      (inv_pos.mpr (psiSieve_pos hN (mem_Dset_iff.mp (Finset.mem_filter.mp hm).1).2.2.2)).le)
  rw [abs_of_nonneg hsum_nn]
  have htot_div_psi : (d.totient : ℝ) / psiSieve d = ∑ a ∈ d.divisors, (psiSieve a)⁻¹ := by
    rw [totient_eq_prod_sub_one_of_squarefree hd_sq (by omega)]
    unfold psiSieve
    rw [← Finset.prod_div_distrib]
    have hprod_eq : ∏ p ∈ d.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) - 2)⁻¹) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : 2 < p := odd_prime_of_coprime_even hN hd_cop hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hprod_eq, Finset.prod_one_add]
    refine (Finset.sum_bij (fun a _ => a.primeFactors) ?_ ?_ ?_ ?_).symm
    · intro a ha
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) (by omega)
    · intro a ha b hb hab
      have hasq := hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
      have hbsq := hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
      rw [← Nat.prod_primeFactors_of_squarefree hasq,
          ← Nat.prod_primeFactors_of_squarefree hbsq, hab]
    · intro T hT
      have hT' : T ⊆ d.primeFactors := Finset.mem_powerset.mp hT
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT' hp)
      refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_, by omega⟩, primeFactors_prod_primes T hT_pr⟩
      calc ∏ p ∈ T, p ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ id hT'
        _ = d := Nat.prod_primeFactors_of_squarefree hd_sq
    · intro a _
      rw [Finset.prod_inv_distrib]
  let Kset := (Dset N (R / d)).filter (fun k => Nat.Coprime k d)
  have hsub_sum : ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹ =
      (psiSieve d)⁻¹ * ∑ k ∈ Kset, (psiSieve k)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      have hmD := (Finset.mem_filter.mp hm).1
      have hdm := (Finset.mem_filter.mp hm).2
      have hm_mem := mem_Dset_iff.mp hmD
      have hdk : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hk_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm_mem.1 hdm) hd_pos
      have hk_le : m / d ≤ R / d := Nat.div_le_div_right hm_mem.2.1
      have hk_sq : Squarefree (m / d) := hm_mem.2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hdm)
      have hk_copN : Nat.Coprime (m / d) N := hm_mem.2.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hdm)
      have hk_copd : Nat.Coprime (m / d) d := by
        have hsq' := hm_mem.2.2.1
        rw [← hdk] at hsq'
        exact (Nat.coprime_of_squarefree_mul hsq').symm
      exact Finset.mem_filter.mpr ⟨mem_Dset_iff.mpr ⟨hk_pos, hk_le, hk_sq, hk_copN⟩, hk_copd⟩
    · intro a ha b hb hab
      have hda := (Finset.mem_filter.mp ha).2
      have hdb := (Finset.mem_filter.mp hb).2
      rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
    · intro k hk
      have hkD := (Finset.mem_filter.mp hk).1
      have hk_copd := (Finset.mem_filter.mp hk).2
      have hk_mem := mem_Dset_iff.mp hkD
      have hm_pos : 1 ≤ d * k := Nat.mul_pos hd_pos hk_mem.1
      have hm_le : d * k ≤ R := (Nat.mul_le_mul_left d hk_mem.2.1).trans (Nat.mul_div_le R d)
      have hm_sq : Squarefree (d * k) := (Nat.squarefree_mul hk_copd.symm).mpr ⟨hd_sq, hk_mem.2.2.1⟩
      have hm_copN : Nat.Coprime (d * k) N := Nat.Coprime.mul_left hd_cop hk_mem.2.2.2
      exact ⟨d * k, Finset.mem_filter.mpr ⟨mem_Dset_iff.mpr ⟨hm_pos, hm_le, hm_sq, hm_copN⟩,
        dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hd_pos⟩
    · intro m hm
      have hmD := (Finset.mem_filter.mp hm).1
      have hdm := (Finset.mem_filter.mp hm).2
      have hm_mem := mem_Dset_iff.mp hmD
      have hdk : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hk_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm_mem.1 hdm) hd_pos
      have hk_copd : Nat.Coprime (m / d) d := by
        have hsq' := hm_mem.2.2.1
        rw [← hdk] at hsq'
        exact (Nat.coprime_of_squarefree_mul hsq').symm
      conv_lhs => rw [← hdk]
      rw [psiSieve_mul_of_coprime (by omega) (by omega) hk_copd.symm, mul_inv]
  have hprod_le_G : (∑ a ∈ d.divisors, (psiSieve a)⁻¹) * (∑ k ∈ Kset, (psiSieve k)⁻¹) ≤
      selbergG N R := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
    have hmem : ∀ x ∈ d.divisors ×ˢ Kset, f x ∈ Dset N R := by
      rintro ⟨a, k⟩ hx
      obtain ⟨ha, hk⟩ := Finset.mem_product.mp hx
      have ha_dvd : a ∣ d := Nat.dvd_of_mem_divisors ha
      have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
      have ha_le : a ≤ d := Nat.le_of_dvd hd_pos ha_dvd
      have hk_f := Finset.mem_filter.mp hk
      have hk_mem := mem_Dset_iff.mp hk_f.1
      have hcop_ak : Nat.Coprime a k := hk_f.2.symm.coprime_dvd_left ha_dvd
      apply mem_Dset_iff.mpr
      refine ⟨Nat.mul_pos ha_pos hk_mem.1, ?_,
        (Nat.squarefree_mul hcop_ak).mpr ⟨hd_sq.squarefree_of_dvd ha_dvd, hk_mem.2.2.1⟩,
        Nat.Coprime.mul_left (hd_cop.coprime_dvd_left ha_dvd) hk_mem.2.2.2⟩
      calc a * k ≤ d * (R / d) := Nat.mul_le_mul ha_le hk_mem.2.1
        _ ≤ R := Nat.mul_div_le R d
    have himg : (∑ x ∈ d.divisors ×ˢ Kset, (psiSieve (f x))⁻¹) =
        ∑ m ∈ (d.divisors ×ˢ Kset).image f, (psiSieve m)⁻¹ := by
      refine (Finset.sum_image (f := fun m => (psiSieve m)⁻¹) ?_).symm
      rintro ⟨a₁, k₁⟩ ha ⟨a₂, k₂⟩ hb hab
      obtain ⟨ha₁, hk₁⟩ := Finset.mem_product.mp ha
      obtain ⟨ha₂, hk₂⟩ := Finset.mem_product.mp hb
      have h1_dvd : a₁ ∣ d := Nat.dvd_of_mem_divisors ha₁
      have h2_dvd : a₂ ∣ d := Nat.dvd_of_mem_divisors ha₂
      have hcop1 : Nat.Coprime k₁ d := (Finset.mem_filter.mp hk₁).2
      have hcop2 : Nat.Coprime k₂ d := (Finset.mem_filter.mp hk₂).2
      have hg1 : Nat.gcd (a₁ * k₁) d = a₁ := gcd_mul_coprime_cancel h1_dvd hcop1
      have hg2 : Nat.gcd (a₂ * k₂) d = a₂ := gcd_mul_coprime_cancel h2_dvd hcop2
      have ha_eq : a₁ = a₂ := by
        calc a₁ = Nat.gcd (a₁ * k₁) d := hg1.symm
          _ = Nat.gcd (a₂ * k₂) d := by rw [show a₁ * k₁ = a₂ * k₂ from hab]
          _ = a₂ := hg2
      have ha₁_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha₁
      have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos (by simpa [f, ha_eq] using hab)
      exact Prod.ext ha_eq hk_eq
    calc ∑ x ∈ d.divisors ×ˢ Kset, (psiSieve (x.1 : ℕ))⁻¹ * (psiSieve x.2)⁻¹
        = ∑ x ∈ d.divisors ×ˢ Kset, (psiSieve (f x))⁻¹ := by
          apply Finset.sum_congr rfl
          rintro ⟨a, k⟩ hx
          obtain ⟨ha, hk⟩ := Finset.mem_product.mp hx
          have ha_pos : a ≠ 0 := (Nat.pos_of_mem_divisors ha).ne'
          have hk_pos : k ≠ 0 := by
            have := (mem_Dset_iff.mp (Finset.mem_filter.mp hk).1).1
            omega
          have hcop : Nat.Coprime a k :=
            (Finset.mem_filter.mp hk).2.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)
          rw [← mul_inv, psiSieve_mul_of_coprime ha_pos hk_pos hcop]
      _ = ∑ m ∈ (d.divisors ×ˢ Kset).image f, (psiSieve m)⁻¹ := himg
      _ ≤ ∑ m ∈ Dset N R, (psiSieve m)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
            exact hmem x hx
          · intro m hm _
            exact (inv_pos.mpr (psiSieve_pos hN (mem_Dset_iff.mp hm).2.2.2)).le
  calc |(ArithmeticFunction.moebius d : ℝ)| * (d.totient : ℝ) / selbergG N R *
        ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹
      ≤ 1 * (d.totient : ℝ) / selbergG N R *
          ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹ := by
        gcongr
    _ = (selbergG N R)⁻¹ * ((∑ a ∈ d.divisors, (psiSieve a)⁻¹) * ∑ k ∈ Kset, (psiSieve k)⁻¹) := by
        rw [hsub_sum, ← htot_div_psi]
        field_simp [hG0, hpsi_d_pos.ne']
    _ ≤ (selbergG N R)⁻¹ * selbergG N R := by
        gcongr
    _ = 1 := inv_mul_cancel₀ hG0

lemma lcm_pair_card_le_three_pow {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    ((d.divisors ×ˢ d.divisors).filter (fun x => Nat.lcm x.1 x.2 = d)).card ≤
      3 ^ d.primeFactors.card := by
  let S := d.primeFactors
  let f : (ℕ × ℕ) → (S → Fin 3) := fun x p =>
    if (p : ℕ) ∣ x.1 then (if (p : ℕ) ∣ x.2 then 2 else 1) else 0
  have hinj : Set.InjOn f
      (((d.divisors ×ˢ d.divisors).filter (fun x => Nat.lcm x.1 x.2 = d)) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hab
    have ha_mem := Finset.mem_filter.mp ha
    have hb_mem := Finset.mem_filter.mp hb
    have ha1_d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp ha_mem.1).1
    have ha2_d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp ha_mem.1).2
    have hb1_d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hb_mem.1).1
    have hb2_d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hb_mem.1).2
    have eq_of_dvd : ∀ x y : ℕ, x ∣ d → y ∣ d → (∀ p ∈ S, p ∣ x ↔ p ∣ y) → x = y := by
      intro x y hx hy hiff
      have hx0 : x ≠ 0 := (Nat.pos_of_dvd_of_pos hx (Nat.pos_of_ne_zero hd0)).ne'
      have hy0 : y ≠ 0 := (Nat.pos_of_dvd_of_pos hy (Nat.pos_of_ne_zero hd0)).ne'
      have hxsq := hd.squarefree_of_dvd hx
      have hysq := hd.squarefree_of_dvd hy
      rw [← Nat.prod_primeFactors_of_squarefree hxsq, ← Nat.prod_primeFactors_of_squarefree hysq]
      congr 1
      ext p
      simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hpx, _⟩
        exact ⟨hp, (hiff p (Nat.mem_primeFactors.mpr ⟨hp, hpx.trans hx, hd0⟩)).mp hpx, hy0⟩
      · rintro ⟨hp, hpy, _⟩
        exact ⟨hp, (hiff p (Nat.mem_primeFactors.mpr ⟨hp, hpy.trans hy, hd0⟩)).mpr hpy, hx0⟩
    have h1 : a₁ = b₁ := eq_of_dvd a₁ b₁ ha1_d hb1_d (fun p hp => by
      have hval := congrArg Fin.val (congrFun hab ⟨p, hp⟩)
      dsimp [f] at hval
      by_cases ha1 : p ∣ a₁ <;> by_cases hb1 : p ∣ b₁ <;>
        by_cases ha2 : p ∣ a₂ <;> by_cases hb2 : p ∣ b₂ <;>
        simp [ha1, hb1, ha2, hb2] at hval <;> omega)
    have h2 : a₂ = b₂ := eq_of_dvd a₂ b₂ ha2_d hb2_d (fun p hp => by
      have hval := congrArg Fin.val (congrFun hab ⟨p, hp⟩)
      have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have ha_lcm : p ∣ Nat.lcm a₁ a₂ := ha_mem.2.symm ▸ hp_dvd
      have hb_lcm : p ∣ Nat.lcm b₁ b₂ := hb_mem.2.symm ▸ hp_dvd
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have ha12 : p ∣ a₁ ∨ p ∣ a₂ := hp_pr.dvd_mul.mp (ha_lcm.trans (Nat.lcm_dvd_mul a₁ a₂))
      have hb12 : p ∣ b₁ ∨ p ∣ b₂ := hp_pr.dvd_mul.mp (hb_lcm.trans (Nat.lcm_dvd_mul b₁ b₂))
      dsimp [f] at hval
      by_cases ha1 : p ∣ a₁ <;> by_cases hb1 : p ∣ b₁ <;>
        by_cases ha2 : p ∣ a₂ <;> by_cases hb2 : p ∣ b₂ <;>
        simp [ha1, hb1, ha2, hb2] at hval <;> omega)
    exact Prod.ext h1 h2
  calc ((d.divisors ×ˢ d.divisors).filter (fun x => Nat.lcm x.1 x.2 = d)).card
      ≤ (Finset.univ : Finset (S → Fin 3)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = 3 ^ S.card := by simp

def DsetSquare (N R : ℕ) : Finset ℕ :=
  (Dset N (R ^ 2)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ R)

def pairRem (B : Finset (ℕ × ℕ)) (N d : ℕ) : ℝ :=
  ((B.filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card : ℝ) -
    (B.card : ℝ) / (d.totient : ℝ)

lemma selberg_upper_sieve {N R : ℕ} (hN : Even N) (hR : 1 ≤ R) (B : Finset (ℕ × ℕ)) :
    (∑ x ∈ B, (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N), lambda N R d) ^ 2) ≤
      (B.card : ℝ) / selbergG N R +
        ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem B N d| := by
  have hexp : (∑ x ∈ B, (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N), lambda N R d) ^ 2) =
      ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ *
          ((B.filter (fun x => Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N)).card : ℝ) := by
    have hsq : ∀ x ∈ B,
        (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N), lambda N R d) ^ 2 =
        ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
          if Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N then lambda N R d₁ * lambda N R d₂ else 0 := by
      intro x _
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₂ _
      have hlcm_iff : Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N ↔
          Nat.ModEq d₁ (x.1 * x.2) N ∧ Nat.ModEq d₂ (x.1 * x.2) N := by
        rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff]
        simp only [Int.modEq_iff_dvd, Int.ofNat_dvd_left, Nat.lcm_dvd_iff]
      by_cases h1 : Nat.ModEq d₁ (x.1 * x.2) N <;> by_cases h2 : Nat.ModEq d₂ (x.1 * x.2) N <;>
        simp [hlcm_iff, h1, h2]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    have hswap2 : ∀ d₁ ∈ Dset N R,
        (∑ x ∈ B, ∑ d₂ ∈ Dset N R,
          if Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N then lambda N R d₁ * lambda N R d₂ else 0) =
        ∑ d₂ ∈ Dset N R, ∑ x ∈ B,
          if Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N then lambda N R d₁ * lambda N R d₂ else 0 :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hswap2]
    apply Finset.sum_congr rfl
    intro d₁ _
    apply Finset.sum_congr rfl
    intro d₂ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexp]
  have hsplit : (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ *
          ((B.filter (fun x => Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N)).card : ℝ)) =
      (B.card : ℝ) * (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
      ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d₂ _
    unfold pairRem
    ring
  rw [hsplit, selberg_main_form hN hR, ← div_eq_mul_inv]
  have hlcm_mem : ∀ d₁ ∈ Dset N R, ∀ d₂ ∈ Dset N R, Nat.lcm d₁ d₂ ∈ DsetSquare N R := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := mem_Dset_iff.mp hd₁
    have h2 := mem_Dset_iff.mp hd₂
    have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlcm_ne : Nat.lcm d₁ d₂ ≠ 0 := by omega
    have hlcm_le : Nat.lcm d₁ d₂ ≤ R ^ 2 := by
      calc Nat.lcm d₁ d₂ ≤ d₁ * d₂ := Nat.lcm_le_mul (by omega) (by omega)
        _ ≤ R * R := Nat.mul_le_mul h1.2.1 h2.2.1
        _ = R ^ 2 := (sq R).symm
    have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
      rw [Nat.squarefree_iff_factorization_le_one hlcm_ne]
      intro p
      by_cases hp : p.Prime
      · rw [Nat.factorization_lcm (by omega) (by omega)]
        simp [max_le_iff, (Nat.squarefree_iff_factorization_le_one (by omega)).mp h1.2.2.1 p,
          (Nat.squarefree_iff_factorization_le_one (by omega)).mp h2.2.2.1 p]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hlcm_cop : Nat.Coprime (Nat.lcm d₁ d₂) N :=
      (Nat.Coprime.mul_left h1.2.2.2 h2.2.2.2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
    refine Finset.mem_filter.mpr ⟨mem_Dset_iff.mpr ⟨hlcm_pos, hlcm_le, hlcm_sq, hlcm_cop⟩, ?_⟩
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    rcases hp_pr.dvd_mul.mp (hp_dvd.trans (Nat.lcm_dvd_mul d₁ d₂)) with h | h
    · exact (Nat.le_of_dvd h1.1 h).trans h1.2.1
    · exact (Nat.le_of_dvd h2.1 h).trans h2.2.1
  have herr_le : ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
          lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂) ≤
      ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem B N d| := by
    calc ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
            lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂)
        ≤ ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R, |pairRem B N (Nat.lcm d₁ d₂)| := by
          apply Finset.sum_le_sum
          intro d₁ hd₁
          apply Finset.sum_le_sum
          intro d₂ hd₂
          calc lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂)
              ≤ |lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂)| := le_abs_self _
            _ = |lambda N R d₁| * |lambda N R d₂| * |pairRem B N (Nat.lcm d₁ d₂)| := by
                rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 * |pairRem B N (Nat.lcm d₁ d₂)| := by
                gcongr
                · exact abs_lambda_le_one hN hR hd₁
                · exact abs_lambda_le_one hN hR hd₂
            _ = |pairRem B N (Nat.lcm d₁ d₂)| := by ring
      _ = ∑ x ∈ (Dset N R) ×ˢ (Dset N R), |pairRem B N (Nat.lcm x.1 x.2)| :=
          (Finset.sum_product' _ _ _).symm
      _ = ∑ d ∈ DsetSquare N R,
            ∑ x ∈ ((Dset N R) ×ˢ (Dset N R)).filter (fun x => Nat.lcm x.1 x.2 = d),
              |pairRem B N d| := by
          symm
          calc ∑ d ∈ DsetSquare N R,
                ∑ x ∈ ((Dset N R) ×ˢ (Dset N R)).filter (fun x => Nat.lcm x.1 x.2 = d),
                  |pairRem B N d|
              = ∑ d ∈ DsetSquare N R, ∑ x ∈ (Dset N R) ×ˢ (Dset N R),
                  if Nat.lcm x.1 x.2 = d then |pairRem B N d| else 0 := by
                apply Finset.sum_congr rfl
                intro d _
                exact Finset.sum_filter _ _
            _ = ∑ x ∈ (Dset N R) ×ˢ (Dset N R), ∑ d ∈ DsetSquare N R,
                  if Nat.lcm x.1 x.2 = d then |pairRem B N d| else 0 := Finset.sum_comm
            _ = ∑ x ∈ (Dset N R) ×ˢ (Dset N R), |pairRem B N (Nat.lcm x.1 x.2)| := by
                apply Finset.sum_congr rfl
                intro x hx
                have hmem := hlcm_mem x.1 (Finset.mem_product.mp hx).1 x.2 (Finset.mem_product.mp hx).2
                have hite : (∑ d ∈ DsetSquare N R,
                    if Nat.lcm x.1 x.2 = d then |pairRem B N d| else 0) =
                    if Nat.lcm x.1 x.2 ∈ DsetSquare N R then |pairRem B N (Nat.lcm x.1 x.2)| else 0 := by
                  simp only [Finset.sum_ite_eq]
                rw [hite]
                simp only [hmem, ite_true]
      _ ≤ ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem B N d| := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have hd_mem := mem_Dset_iff.mp (Finset.mem_filter.mp hd).1
          have hd0 : d ≠ 0 := by have := hd_mem.1; omega
          have hsub : ((Dset N R) ×ˢ (Dset N R)).filter (fun x => Nat.lcm x.1 x.2 = d) ⊆
              (d.divisors ×ˢ d.divisors).filter (fun x => Nat.lcm x.1 x.2 = d) := by
            intro x hx
            have hxf := Finset.mem_filter.mp hx
            have hlcm : Nat.lcm x.1 x.2 = d := hxf.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
              Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_left x.1 x.2, hd0⟩,
              Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right x.1 x.2, hd0⟩⟩, hlcm⟩
          have hle := (Finset.card_le_card hsub).trans (lcm_pair_card_le_three_pow hd_mem.2.2.1 hd0)
          exact_mod_cast hle
  linarith

/-! ### Part C: Geometric blocks, coprimality, and Selberg sieve reduction -/

def targetSet (N : ℕ) (τ ε : ℝ) : Finset ℕ :=
  (Finset.Ico (2 : ℕ) N).filter (fun p : ℕ =>
    p.Prime ∧ (p : ℝ) < (1 - ε) * (N : ℝ) ∧
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (N : ℝ) ^ τ ≤ (r : ℝ) ∧
        Nat.Coprime (r * q) N ∧ N - p = r * q)

def Rlevel (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ)⌋₊

def blockStart (N : ℕ) (τ ρ : ℝ) (j : ℕ) : ℝ :=
  (N : ℝ) ^ τ * ρ ^ j

def numBlocks (N : ℕ) (τ ρ : ℝ) : ℕ :=
  ⌊((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ⌋₊ + 1

def Iblock (N : ℕ) (τ ρ : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter (fun r => r.Prime ∧ blockStart N τ ρ j ≤ (r : ℝ) ∧
    (r : ℝ) < ρ * blockStart N τ ρ j)

def Jblock (N : ℕ) (τ ρ : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter (fun q => q.Prime ∧ blockStart N τ ρ j < (q : ℝ) ∧
    (q : ℝ) ≤ (N : ℝ) / blockStart N τ ρ j)

def Bblock (N : ℕ) (τ ρ : ℝ) (j : ℕ) : Finset (ℕ × ℕ) :=
  (Iblock N τ ρ j) ×ˢ (Jblock N τ ρ j)

lemma blockStart_pos {N : ℕ} (hN : 1 ≤ N) {τ ρ : ℝ} (hρ : 1 < ρ) (j : ℕ) :
    0 < blockStart N τ ρ j := by
  unfold blockStart
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

lemma blockStart_succ (N : ℕ) (τ ρ : ℝ) (j : ℕ) :
    blockStart N τ ρ (j + 1) = ρ * blockStart N τ ρ j := by
  unfold blockStart
  rw [pow_succ']
  ring

lemma blockStart_mono {N : ℕ} (_hN : 1 ≤ N) {τ ρ : ℝ} (hρ : 1 ≤ ρ) {a b : ℕ} (hab : a ≤ b) :
    blockStart N τ ρ a ≤ blockStart N τ ρ b := by
  unfold blockStart
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast Nat.zero_le N
  have hNpow : 0 ≤ (N : ℝ) ^ τ := Real.rpow_nonneg hN0 τ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ hab) hNpow

lemma blockStart_ge_rpow {N : ℕ} (hN : 1 ≤ N) {τ ρ : ℝ} (hρ : 1 ≤ ρ) (j : ℕ) :
    (N : ℝ) ^ τ ≤ blockStart N τ ρ j := by
  simpa [blockStart] using blockStart_mono hN hρ (Nat.zero_le j)

lemma blockStart_numBlocks_gt_sqrt {N : ℕ} (hN : 2 ≤ N) {τ ρ : ℝ} (hρ : 1 < ρ) :
    Real.sqrt (N : ℝ) < blockStart N τ ρ (numBlocks N τ ρ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hρ0 : 0 < ρ := by linarith
  have hM : ((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ < (numBlocks N τ ρ : ℝ) := by
    unfold numBlocks
    exact_mod_cast Nat.lt_floor_add_one (((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ)
  have hmul : (1 / 2 - τ) * Real.log (N : ℝ) < (numBlocks N τ ρ : ℝ) * Real.log ρ :=
    (div_lt_iff₀ hlogρ).mp hM
  have hadd : (1 / 2 : ℝ) * Real.log (N : ℝ) <
      τ * Real.log (N : ℝ) + (numBlocks N τ ρ : ℝ) * Real.log ρ := by linarith
  have hexp := Real.exp_lt_exp.mpr hadd
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (N : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0, mul_comm]
  have hblk : blockStart N τ ρ (numBlocks N τ ρ) =
      Real.exp (τ * Real.log (N : ℝ) + (numBlocks N τ ρ : ℝ) * Real.log ρ) := by
    unfold blockStart
    rw [Real.exp_add, Real.rpow_def_of_pos hN0, mul_comm τ _, ← Real.rpow_natCast ρ,
      Real.rpow_def_of_pos hρ0, mul_comm (numBlocks N τ ρ : ℝ) _]
  rw [hsqrt, hblk]
  exact hexp

lemma blockStart_pred_numBlocks_le_sqrt {N : ℕ} (hN : 2 ≤ N) {τ ρ : ℝ}
    (hτ1 : τ < 1 / 2) (hρ : 1 < ρ) :
    blockStart N τ ρ (numBlocks N τ ρ - 1) ≤ Real.sqrt (N : ℝ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hρ0 : 0 < ρ := by linarith
  have hnum_nn : 0 ≤ ((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ := by
    have : 0 ≤ 1 / 2 - τ := by linarith
    positivity
  have hfloor : ((numBlocks N τ ρ - 1 : ℕ) : ℝ) ≤
      ((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ := by
    have heq : numBlocks N τ ρ - 1 = ⌊((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ⌋₊ := by
      unfold numBlocks; omega
    rw [heq]
    exact Nat.floor_le hnum_nn
  have hmul : ((numBlocks N τ ρ - 1 : ℕ) : ℝ) * Real.log ρ ≤ (1 / 2 - τ) * Real.log (N : ℝ) :=
    (le_div_iff₀ hlogρ).mp hfloor
  have hadd : τ * Real.log (N : ℝ) + ((numBlocks N τ ρ - 1 : ℕ) : ℝ) * Real.log ρ ≤
      (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
  have hexp := Real.exp_le_exp.mpr hadd
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (N : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0, mul_comm]
  have hblk : blockStart N τ ρ (numBlocks N τ ρ - 1) =
      Real.exp (τ * Real.log (N : ℝ) + ((numBlocks N τ ρ - 1 : ℕ) : ℝ) * Real.log ρ) := by
    unfold blockStart
    rw [Real.exp_add, Real.rpow_def_of_pos hN0, mul_comm τ _, ← Real.rpow_natCast ρ,
      Real.rpow_def_of_pos hρ0, mul_comm ((numBlocks N τ ρ - 1 : ℕ) : ℝ) _]
  rw [hsqrt, hblk]
  exact hexp

lemma blockStart_lt_sqrt_of_lt {N : ℕ} (hN : 2 ≤ N) {τ ρ : ℝ} (hτ1 : τ < 1 / 2)
    (hρ : 1 < ρ) {j : ℕ} (hj : j < numBlocks N τ ρ) :
    blockStart N τ ρ j ≤ Real.sqrt (N : ℝ) :=
  (blockStart_mono (by omega) hρ.le (Nat.le_pred_of_lt hj)).trans
    (blockStart_pred_numBlocks_le_sqrt hN hτ1 hρ)

lemma exists_block_of_r {N : ℕ} (hN : 2 ≤ N) {τ ρ r : ℝ} (hρ : 1 < ρ)
    (hr1 : (N : ℝ) ^ τ ≤ r) (hr2 : r < Real.sqrt (N : ℝ)) :
    ∃ j < numBlocks N τ ρ, blockStart N τ ρ j ≤ r ∧ r < ρ * blockStart N τ ρ j := by
  let P : ℕ → Prop := fun m => r < blockStart N τ ρ (m + 1)
  have hex : ∃ m, P m := by
    refine ⟨numBlocks N τ ρ - 1, ?_⟩
    have hm1 : (numBlocks N τ ρ - 1) + 1 = numBlocks N τ ρ := by
      unfold numBlocks; omega
    dsimp [P]
    rw [hm1]
    exact hr2.trans (blockStart_numBlocks_gt_sqrt hN hρ)
  classical
  let j := Nat.find hex
  have hj_spec : r < blockStart N τ ρ (j + 1) := Nat.find_spec hex
  have hj_le : j ≤ numBlocks N τ ρ - 1 := Nat.find_min' hex (by
    have hm1 : (numBlocks N τ ρ - 1) + 1 = numBlocks N τ ρ := by
      unfold numBlocks; omega
    dsimp [P]
    rw [hm1]
    exact hr2.trans (blockStart_numBlocks_gt_sqrt hN hρ))
  have hj_lt : j < numBlocks N τ ρ := by
    have hpos : 0 < numBlocks N τ ρ := by unfold numBlocks; omega
    omega
  refine ⟨j, hj_lt, ?_, by rwa [← blockStart_succ]⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · rw [hj0]
    simpa [blockStart] using hr1
  · have hj1 : j - 1 < j := Nat.sub_lt hjpos Nat.one_pos
    have hnot : ¬ r < blockStart N τ ρ ((j - 1) + 1) := Nat.find_min hex hj1
    have heq : (j - 1) + 1 = j := Nat.sub_add_cancel hjpos
    rw [heq] at hnot
    exact not_lt.mp hnot

lemma coprime_Iblock_DsetSquare {N R : ℕ} {τ ρ : ℝ} (hN : 1 ≤ N) (hρ : 1 ≤ ρ)
    (hRN : (R : ℝ) < (N : ℝ) ^ τ) {j d r : ℕ}
    (hr : r ∈ Iblock N τ ρ j) (hd : d ∈ DsetSquare N R) :
    Nat.Coprime r d := by
  have hr_f := Finset.mem_filter.mp hr
  have hr_pr : r.Prime := hr_f.2.1
  have hr_ge : (N : ℝ) ^ τ ≤ (r : ℝ) := (blockStart_ge_rpow hN hρ j).trans hr_f.2.2.1
  have hd_f := Finset.mem_filter.mp hd
  have hd_mem := mem_Dset_iff.mp hd_f.1
  have hd0 : d ≠ 0 := by have := hd_mem.1; omega
  rw [hr_pr.coprime_iff_not_dvd]
  intro hrd
  have hr_pf : r ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hrd, hd0⟩
  have hr_le : r ≤ R := hd_f.2 r hr_pf
  have hr_leR : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr_le
  linarith

lemma coprime_Jblock_DsetSquare {N R : ℕ} {τ ρ : ℝ} (hN : 1 ≤ N) (hρ : 1 ≤ ρ)
    (hRN : (R : ℝ) < (N : ℝ) ^ τ) {j d q : ℕ}
    (hq : q ∈ Jblock N τ ρ j) (hd : d ∈ DsetSquare N R) :
    Nat.Coprime q d := by
  have hq_f := Finset.mem_filter.mp hq
  have hq_pr : q.Prime := hq_f.2.1
  have hq_ge : (N : ℝ) ^ τ ≤ (q : ℝ) := (blockStart_ge_rpow hN hρ j).trans hq_f.2.2.1.le
  have hd_f := Finset.mem_filter.mp hd
  have hd_mem := mem_Dset_iff.mp hd_f.1
  have hd0 : d ≠ 0 := by have := hd_mem.1; omega
  rw [hq_pr.coprime_iff_not_dvd]
  intro hqd
  have hq_pf : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hqd, hd0⟩
  have hq_le : q ≤ R := hd_f.2 q hq_pf
  have hq_leR : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hq_le
  linarith

lemma target_exists_block {N : ℕ} (hN2 : 2 ≤ N) {τ ε ρ : ℝ} (hρ : 1 < ρ)
    {p : ℕ} (hp : p ∈ targetSet N τ ε) :
    ∃ j < numBlocks N τ ρ, ∃ x : ℕ × ℕ, x ∈ Bblock N τ ρ j ∧ N - p = x.1 * x.2 := by
  have hpf := Finset.mem_filter.mp hp
  have hp_lt : p < N := (Finset.mem_Ico.mp hpf.1).2
  have hp_ge2 : 2 ≤ p := (Finset.mem_Ico.mp hpf.1).1
  rcases hpf.2.2.2 with ⟨r, q, hr_pr, hq_pr, hrq, hr_tau, _, hsub⟩
  have hrq_lt_N : r * q < N := by omega
  have hr_sq_lt : (r : ℝ) ^ 2 < (N : ℝ) := by
    have hnat : r * r < N := (Nat.mul_lt_mul_of_pos_left hrq hr_pr.pos).trans hrq_lt_N
    have hrR : (r : ℝ) * (r : ℝ) < (N : ℝ) := by exact_mod_cast hnat
    linarith [sq (r : ℝ)]
  have hr_lt_sqrt : (r : ℝ) < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg r)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hr_sq_lt
  obtain ⟨j, hj, hr_lo, hr_hi⟩ := exists_block_of_r hN2 hρ hr_tau hr_lt_sqrt
  have hq_lo : blockStart N τ ρ j < (q : ℝ) := by
    have : (r : ℝ) < (q : ℝ) := by exact_mod_cast hrq
    linarith
  have hblk_pos : 0 < blockStart N τ ρ j := blockStart_pos (by omega) hρ j
  have hq_hi : (q : ℝ) ≤ (N : ℝ) / blockStart N τ ρ j := by
    have hrq_le : (r : ℝ) * (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrq_lt_N.le
    have hmul_le : blockStart N τ ρ j * (q : ℝ) ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_right hr_lo (Nat.cast_nonneg q)).trans hrq_le
    exact (le_div_iff₀ hblk_pos).mpr (by linarith)
  have hr_ge2 : 2 ≤ r := hr_pr.two_le
  have hq_ge2 : 2 ≤ q := hq_pr.two_le
  have hr_lt_N : r < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right r hq_pr.pos) hrq_lt_N
  have hq_lt_N : q < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left q hr_pr.pos) hrq_lt_N
  refine ⟨j, hj, (r, q), Finset.mem_product.mpr ⟨?_, ?_⟩, hsub⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr_ge2, hr_lt_N⟩, hr_pr, hr_lo, hr_hi⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ge2, hq_lt_N⟩, hq_pr, hq_lo, hq_hi⟩

lemma targetSet_sieve_upper {N R : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hR : 1 ≤ R)
    {τ ε ρ : ℝ} (hρ : 1 < ρ) :
    ((targetSet N τ ε).card : ℝ) ≤
      (R : ℝ) +
      ∑ j ∈ Finset.range (numBlocks N τ ρ),
        (((Bblock N τ ρ j).card : ℝ) / selbergG N R +
          ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d|) := by
  classical
  let S_le := (targetSet N τ ε).filter (fun p => p ≤ R)
  let S_gt := (targetSet N τ ε).filter (fun p => R < p)
  have hsplit : (targetSet N τ ε).card = S_le.card + S_gt.card := by
    have hnot : (targetSet N τ ε).filter (fun p => ¬ p ≤ R) = S_gt := by
      ext p; simp [S_gt, Finset.mem_filter, not_le]
    rw [← hnot]
    exact (Finset.card_filter_add_card_filter_not (s := targetSet N τ ε) (p := fun p : ℕ => p ≤ R)).symm
  have hle_R : S_le.card ≤ R := by
    have hsub : S_le ⊆ Finset.Icc 1 R := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp_ge2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp1.1).1).1
      exact Finset.mem_Icc.mpr ⟨by omega, hp1.2⟩
    simpa [Nat.card_Icc] using (Finset.card_le_card hsub)
  let jOf : ℕ → ℕ := fun p =>
    if hp : p ∈ targetSet N τ ε then (target_exists_block hN2 hρ hp).choose else 0
  let pairOf : ℕ → ℕ × ℕ := fun p =>
    if hp : p ∈ targetSet N τ ε then
      ((target_exists_block hN2 hρ hp).choose_spec.2).choose
    else (0, 0)
  have hjOf_spec : ∀ p (hp : p ∈ targetSet N τ ε),
      jOf p < numBlocks N τ ρ ∧ pairOf p ∈ Bblock N τ ρ (jOf p) ∧
        N - p = (pairOf p).1 * (pairOf p).2 := by
    intro p hp
    dsimp [jOf, pairOf]
    simp only [hp, dite_true]
    have h1 := (target_exists_block hN2 hρ hp).choose_spec
    have h2 := h1.2.choose_spec
    exact ⟨h1.1, h2.1, h2.2⟩
  have hfib : S_gt.card = ∑ j ∈ Finset.range (numBlocks N τ ρ),
      (S_gt.filter (fun p => jOf p = j)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    have hpT : p ∈ targetSet N τ ε := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_coe, Finset.mem_range]
    exact (hjOf_spec p hpT).1
  have hblock_le : ∀ j ∈ Finset.range (numBlocks N τ ρ),
      ((S_gt.filter (fun p => jOf p = j)).card : ℝ) ≤
        ((Bblock N τ ρ j).card : ℝ) / selbergG N R +
          ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d| := by
    intro j _
    let Fj := S_gt.filter (fun p => jOf p = j)
    have hmaps : ∀ p ∈ Fj, pairOf p ∈ Bblock N τ ρ j := by
      intro p hp
      have hp_gt := (Finset.mem_filter.mp hp).1
      have hp_j : jOf p = j := (Finset.mem_filter.mp hp).2
      have hpT : p ∈ targetSet N τ ε := (Finset.mem_filter.mp hp_gt).1
      have hs := (hjOf_spec p hpT).2.1
      rwa [hp_j] at hs
    have hinj : Set.InjOn pairOf (Fj : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ hpair
      have hp₁T := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
      have hp₂T := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
      have hp₁_lt : p₁ < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp₁T).1).2
      have hp₂_lt : p₂ < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp₂T).1).2
      have hsub1 := (hjOf_spec p₁ hp₁T).2.2
      have hsub2 := (hjOf_spec p₂ hp₂T).2.2
      rw [hpair] at hsub1
      omega
    have hone : ∀ p ∈ Fj,
        (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d ((pairOf p).1 * (pairOf p).2) N),
          lambda N R d) ^ 2 = 1 := by
      intro p hp
      have hp_gt := (Finset.mem_filter.mp hp).1
      have hpT := (Finset.mem_filter.mp hp_gt).1
      have hpR : R < p := (Finset.mem_filter.mp hp_gt).2
      have hp_pr : p.Prime := (Finset.mem_filter.mp hpT).2.1
      have hp_lt : p < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hpT).1).2
      have hsub := (hjOf_spec p hpT).2.2
      have hfilt : (Dset N R).filter (fun d => Nat.ModEq d ((pairOf p).1 * (pairOf p).2) N) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hmod⟩
          have hd_mem := mem_Dset_iff.mp hd
          have hd_leR : d ≤ R := hd_mem.2.1
          have hd_dvd_Z : (d : ℤ) ∣ (N : ℤ) - ((pairOf p).1 * (pairOf p).2 : ℕ) := by
            rw [← Int.natCast_modEq_iff] at hmod
            exact Int.modEq_iff_dvd.mp hmod
          have hNp : (N : ℤ) - ((pairOf p).1 * (pairOf p).2 : ℕ) = (p : ℤ) := by omega
          rw [hNp, Int.ofNat_dvd] at hd_dvd_Z
          rcases hp_pr.eq_one_or_self_of_dvd d hd_dvd_Z with rfl | rfl
          · rfl
          · omega
        · rintro rfl
          exact ⟨one_mem_Dset hR, Nat.modEq_one⟩
      rw [hfilt, Finset.sum_singleton, lambda_one hR, one_pow]
    have hcard_sum : (Fj.card : ℝ) =
        ∑ p ∈ Fj, (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d ((pairOf p).1 * (pairOf p).2) N),
          lambda N R d) ^ 2 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro p hp
      simp [hone p hp]
    have himg : (∑ p ∈ Fj, (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d ((pairOf p).1 * (pairOf p).2) N),
          lambda N R d) ^ 2) =
        ∑ x ∈ Fj.image pairOf, (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N),
          lambda N R d) ^ 2 :=
      (Finset.sum_image
        (f := fun x : ℕ × ℕ =>
          (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N), lambda N R d) ^ 2)
        (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)).symm
    have hsub_sum : (∑ x ∈ Fj.image pairOf,
          (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N), lambda N R d) ^ 2) ≤
        ∑ x ∈ Bblock N τ ρ j,
          (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N), lambda N R d) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact hmaps p hp
      · intro _ _ _; exact sq_nonneg _
    rw [hcard_sum, himg]
    exact hsub_sum.trans (selberg_upper_sieve hN hR (Bblock N τ ρ j))
  calc ((targetSet N τ ε).card : ℝ)
      = (S_le.card : ℝ) + (S_gt.card : ℝ) := by exact_mod_cast hsplit
    _ ≤ (R : ℝ) + ∑ j ∈ Finset.range (numBlocks N τ ρ),
          ((S_gt.filter (fun p => jOf p = j)).card : ℝ) := by
        have h1 : (S_le.card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle_R
        have h2 : (S_gt.card : ℝ) = ∑ j ∈ Finset.range (numBlocks N τ ρ),
            ((S_gt.filter (fun p => jOf p = j)).card : ℝ) := by
          exact_mod_cast hfib
        linarith
    _ ≤ (R : ℝ) + ∑ j ∈ Finset.range (numBlocks N τ ρ),
          (((Bblock N τ ρ j).card : ℝ) / selbergG N R +
            ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d|) := by
        gcongr with j hj
        exact hblock_le j hj

/-! ### Part D: PNT from Siegel-Walfisz and Riemann sum bound -/

lemma primeCharacterPrefix_one (x : ℝ) :
    OAI.LargePrimeGaps.primeCharacterPrefix x (1 : DirichletCharacter ℂ 1) =
      ((Chebyshev.psi x : ℝ) : ℂ) := by
  unfold OAI.LargePrimeGaps.primeCharacterPrefix Chebyshev.psi
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hn1 : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [hn1, map_one, one_mul]

lemma log_le_c_mul_rpow_eighth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hy0
  rw [Real.log_rpow hx0] at hlog
  linarith

lemma theta_sub_id_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 4 < x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨M, hM, x₀, _, hx₀⟩ := OAI.LargePrimeGaps.siegelWalfisz 2 1 (by norm_num) (by norm_num)
  refine ⟨M + 1, by linarith, max x₀ (max (Real.exp 2) (1024 ^ 8 : ℝ)), ?_, ?_⟩
  · have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (3 : ℝ) ≤ 1 + 2 + 2 ^ 2 / 2 := by norm_num
      have h2 := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    exact lt_of_lt_of_le hexp2 (le_trans (le_max_left _ _) (le_max_right _ _))
  · intro x hx
    have hx_sw : x₀ ≤ x := (le_max_left _ _).trans hx
    have hx_exp : Real.exp 2 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hx_1024 : (1024 : ℝ) ^ 8 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hx1 : (1 : ℝ) ≤ x := by
      have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      linarith
    have hlog2 : (2 : ℝ) ≤ Real.log x := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hx_exp
    have hlog_pos : 0 < Real.log x := by linarith
    have hd1 : (1 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by simpa using (show (1 : ℝ) ≤ Real.log x by linarith)
    have hsw := hx₀ x hx_sw 1 Nat.one_pos hd1 (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.isPrimitive_one_level_one
    have herr_eq : OAI.LargePrimeGaps.primeCharacterError x (1 : DirichletCharacter ℂ 1) =
        ((Chebyshev.psi x - x : ℝ) : ℂ) := by
      unfold OAI.LargePrimeGaps.primeCharacterError
      rw [primeCharacterPrefix_one]
      simp only [ite_true]
      push_cast
      ring
    rw [herr_eq, Complex.norm_real, Real.norm_eq_abs] at hsw
    have hsw' : |Chebyshev.psi x - x| ≤ M * x / (Real.log x) ^ 2 := by
      have hrpow : (Real.log x) ^ (-2 : ℝ) = ((Real.log x) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hlog_pos.le, Real.rpow_two]
      rw [hrpow, ← div_eq_mul_inv] at hsw
      exact hsw
    have hpt : |Chebyshev.psi x - Chebyshev.theta x| ≤ 2 * Real.sqrt x * Real.log x :=
      Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
    have hlog_pow3 : (Real.log x) ^ 3 ≤ 512 * x ^ (3 / 8 : ℝ) := by
      have h1 := log_le_c_mul_rpow_eighth hx1
      have h2 : (Real.log x) ^ 3 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlog_pos.le h1 3
      have h3 : (x ^ (1 / 8 : ℝ)) ^ 3 = x ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      linarith [show (8 * x ^ (1 / 8 : ℝ)) ^ 3 = 512 * (x ^ (1 / 8 : ℝ)) ^ 3 by ring]
    have h1024_rpow : (1024 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
      have h0 := Real.rpow_le_rpow (by positivity) hx_1024 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (1024 : ℝ) 8, ← Real.rpow_mul (by positivity)] at h0
      norm_num at h0
      exact h0
    have hsqrt_log3 : 2 * Real.sqrt x * (Real.log x) ^ 3 ≤ x := by
      have hx0 : 0 ≤ x := by linarith
      have hsqrt_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      have h78 : x ^ (1 / 2 : ℝ) * x ^ (3 / 8 : ℝ) = x ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]
        norm_num
      have h88 : x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x := by
        rw [← Real.rpow_add (by linarith)]
        norm_num
      calc 2 * Real.sqrt x * (Real.log x) ^ 3
          ≤ 2 * Real.sqrt x * (512 * x ^ (3 / 8 : ℝ)) := by gcongr
        _ = 1024 * (x ^ (1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) := by rw [hsqrt_eq]; ring
        _ = 1024 * x ^ (7 / 8 : ℝ) := by rw [h78]
        _ ≤ x ^ (1 / 8 : ℝ) * x ^ (7 / 8 : ℝ) := by gcongr
        _ = x := by rw [mul_comm, h88]
    have hpt_div : 2 * Real.sqrt x * Real.log x ≤ x / (Real.log x) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hlog_pos 2)]
      linarith [show 2 * Real.sqrt x * Real.log x * (Real.log x) ^ 2 =
        2 * Real.sqrt x * (Real.log x) ^ 3 by ring]
    calc |Chebyshev.theta x - x|
        = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by ring_nf
      _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
      _ ≤ M * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := add_le_add hsw' (hpt.trans hpt_div)
      _ = (M + 1) * x / (Real.log x) ^ 2 := by ring

lemma log_le_two_sqrt {L : ℝ} (hL : 0 < L) : Real.log L ≤ 2 * Real.sqrt L := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have h := Real.log_le_sub_one_of_pos hs
  have hsq : Real.log L = 2 * Real.log (Real.sqrt L) := by
    conv_lhs => rw [← Real.sq_sqrt hL.le]
    rw [Real.log_pow]
    ring
  linarith

lemma prime_count_le_of_theta {C x₀ δ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) :
    ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x →
      (((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ (1 + δ) * x / Real.log x := by
  let δ' := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  let L₀ : ℝ := max 100 (max ((16 / δ') ^ 2) (max (10 / δ') (10 * C / δ')))
  refine ⟨max x₀ (Real.exp L₀), le_max_left _ _, ?_⟩
  intro x hx
  have hx_0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp L₀ ≤ x := (le_max_right _ _).trans hx
  have hL0_pos : (0 : ℝ) < L₀ := by
    have : (100 : ℝ) ≤ L₀ := le_max_left _ _
    linarith
  have hL_ge : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) hx_exp
  have hL_100 : (100 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := by linarith
  have hL_sq : (16 / δ') ^ 2 ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_10δ : 10 / δ' ≤ Real.log x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
  have hL_C : 10 * C / δ' ≤ Real.log x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
  let y : ℝ := x / (Real.log x) ^ 2
  have hy_pos : 0 < y := by positivity
  have hlog_y : Real.log y = Real.log x - 2 * Real.log (Real.log x) := by
    dsimp [y]
    rw [Real.log_div hx_pos.ne' (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
    ring
  have hsqrtL : 16 / δ' ≤ Real.sqrt (Real.log x) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 / δ')]
    exact Real.sqrt_le_sqrt hL_sq
  have h2logL : 2 * Real.log (Real.log x) ≤ (δ' / 4) * Real.log x := by
    have h1 := log_le_two_sqrt hL_pos
    have hs_nn : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
    have h2 : (16 / δ') * Real.sqrt (Real.log x) ≤ (Real.sqrt (Real.log x)) ^ 2 := by
      nlinarith [hs_nn]
    rw [Real.sq_sqrt hL_pos.le] at h2
    have h3 : 4 * Real.sqrt (Real.log x) ≤ (δ' / 4) * Real.log x := by
      have : (0 : ℝ) < δ' / 4 := by linarith
      calc 4 * Real.sqrt (Real.log x)
          = (δ' / 4) * ((16 / δ') * Real.sqrt (Real.log x)) := by field_simp [hδ'0.ne']; ring
        _ ≤ (δ' / 4) * Real.log x := mul_le_mul_of_nonneg_left h2 this.le
    linarith
  have hlog_y_lb : (1 - δ' / 4) * Real.log x ≤ Real.log y := by linarith
  have h1d4_pos : 0 < 1 - δ' / 4 := by linarith
  have hlog_y_pos : 0 < Real.log y := lt_of_lt_of_le (mul_pos h1d4_pos hL_pos) hlog_y_lb
  have hθx : Chebyshev.theta x ≤ x * (1 + C / (Real.log x) ^ 2) := by
    have h := (abs_le.mp (hθ x hx_0)).2
    linarith [show x * (1 + C / (Real.log x) ^ 2) = x + C * x / (Real.log x) ^ 2 by ring]
  let P_all := (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime
  let P_lo := P_all.filter (fun p : ℕ => (p : ℝ) ≤ y)
  let P_hi := P_all.filter (fun p : ℕ => y < (p : ℝ))
  have hcard_split : P_all.card = P_lo.card + P_hi.card := by
    have hnot : P_all.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y) = P_hi := by
      ext p; simp [P_hi, Finset.mem_filter, not_le]
    rw [← hnot]
    exact (Finset.card_filter_add_card_filter_not (s := P_all) (p := fun p : ℕ => (p : ℝ) ≤ y)).symm
  have hlo_le : (P_lo.card : ℝ) ≤ y := by
    have hsub : P_lo ⊆ Finset.Ioc 0 ⌊y⌋₊ := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 : 0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1.1).1).1
      exact Finset.mem_Ioc.mpr ⟨hp0, Nat.le_floor hp1.2⟩
    calc (P_lo.card : ℝ) ≤ ((Finset.Ioc 0 ⌊y⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊y⌋₊ : ℝ) := by simp [Nat.card_Ioc]
      _ ≤ y := Nat.floor_le hy_pos.le
  have hhi_le : (P_hi.card : ℝ) * Real.log y ≤ Chebyshev.theta x := by
    calc (P_hi.card : ℝ) * Real.log y
        = ∑ _ ∈ P_hi, Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P_hi, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact Real.log_le_log hy_pos (Finset.mem_filter.mp hp).2.le
      _ ≤ ∑ p ∈ P_all, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      _ = Chebyshev.theta x := rfl
  have hhi_div : (P_hi.card : ℝ) ≤ Chebyshev.theta x / Real.log y :=
    (le_div_iff₀ hlog_y_pos).mpr hhi_le
  have hhi_bound : (P_hi.card : ℝ) ≤ (x / Real.log x) * ((1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
    have hdiv : Chebyshev.theta x / Real.log y ≤
        (x * (1 + C / (Real.log x) ^ 2)) / ((1 - δ' / 4) * Real.log x) :=
      div_le_div₀ (by positivity) hθx (mul_pos h1d4_pos hL_pos) hlog_y_lb
    calc (P_hi.card : ℝ) ≤ Chebyshev.theta x / Real.log y := hhi_div
      _ ≤ (x * (1 + C / (Real.log x) ^ 2)) / ((1 - δ' / 4) * Real.log x) := hdiv
      _ = (x / Real.log x) * ((1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
          field_simp [hL_pos.ne', h1d4_pos.ne']
  have hcoeff1 : (1 : ℝ) / Real.log x ≤ δ' / 10 := by
    rw [div_le_iff₀ hL_pos]
    have : 10 / δ' * δ' ≤ Real.log x * δ' := mul_le_mul_of_nonneg_right hL_10δ hδ'0.le
    rw [div_mul_cancel₀ _ hδ'0.ne'] at this
    linarith
  have hcoeff2 : C / (Real.log x) ^ 2 ≤ δ' / 100 := by
    have h1 : C ≤ (δ' / 10) * Real.log x := by
      have := mul_le_mul_of_nonneg_right hL_C hδ'0.le
      rw [div_mul_cancel₀ _ hδ'0.ne'] at this
      linarith
    have h2 : C ≤ (δ' / 100) * (Real.log x) ^ 2 := by
      have : (δ' / 10) * Real.log x ≤ (δ' / 100) * (Real.log x) * Real.log x := by
        nlinarith [hδ'0, hL_100]
      nlinarith [sq (Real.log x)]
    exact (div_le_iff₀ (pow_pos hL_pos 2)).mpr h2
  have hcoeff3 : (1 : ℝ) / Real.log x + (1 + C / (Real.log x) ^ 2) / (1 - δ' / 4) ≤ 1 + δ := by
    have hnum : 1 + C / (Real.log x) ^ 2 ≤ 1 + δ' / 100 := by linarith
    have hdiv : (1 + δ' / 100) ≤ (1 + δ' / 2) * (1 - δ' / 4) := by nlinarith [sq_nonneg δ', hδ'1]
    have hdiv2 : (1 + C / (Real.log x) ^ 2) / (1 - δ' / 4) ≤ 1 + δ' / 2 :=
      (div_le_iff₀ h1d4_pos).mpr (hnum.trans hdiv)
    have hδ'le : δ' ≤ δ := min_le_left _ _
    linarith
  calc ((P_all.card : ℝ))
      = (P_lo.card : ℝ) + (P_hi.card : ℝ) := by exact_mod_cast hcard_split
    _ ≤ y + (x / Real.log x) * ((1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
        exact add_le_add hlo_le hhi_bound
    _ = (x / Real.log x) * (1 / Real.log x + (1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
        dsimp [y]; ring
    _ ≤ (x / Real.log x) * (1 + δ) :=
        mul_le_mul_of_nonneg_left hcoeff3 (div_nonneg hx_pos.le hL_pos.le)
    _ = (1 + δ) * x / Real.log x := by ring

lemma Jblock_card_le {C x₀ δ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) :
    ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ (N j : ℕ) (τ ρ : ℝ),
      1 ≤ N → 1 < ρ → x₁ ≤ (N : ℝ) / blockStart N τ ρ j →
      ((Jblock N τ ρ j).card : ℝ) ≤
        (1 + δ) * ((N : ℝ) / blockStart N τ ρ j) / Real.log ((N : ℝ) / blockStart N τ ρ j) := by
  obtain ⟨x₁, hx₁, hbound⟩ := prime_count_le_of_theta hC hx₀ hθ hδ
  refine ⟨x₁, hx₁, fun N j τ ρ hN hρ hxj => ?_⟩
  let x : ℝ := (N : ℝ) / blockStart N τ ρ j
  have hsub : Jblock N τ ρ j ⊆ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro q hq
    have hqf := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqf.2.1.pos, Nat.le_floor hqf.2.2.2⟩, hqf.2.1⟩
  have hcard : ((Jblock N τ ρ j).card : ℝ) ≤
      (((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (hbound x hxj)

lemma Iblock_card_le {C x₀ δ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) :
    ∃ a₁ : ℝ, x₀ ≤ a₁ ∧ ∀ (ρ : ℝ), 1 < ρ → ρ ≤ 2 →
      ∃ a₂ : ℝ, a₁ ≤ a₂ ∧ ∀ (N j : ℕ) (τ : ℝ),
        1 ≤ N → a₂ ≤ blockStart N τ ρ j →
        ((Iblock N τ ρ j).card : ℝ) ≤
          (1 + δ) * (ρ - 1) * blockStart N τ ρ j / Real.log (blockStart N τ ρ j) := by
  refine ⟨max x₀ (Real.exp 4), le_max_left _ _, fun ρ hρ1 hρ2 => ?_⟩
  let γ : ℝ := ρ - 1
  have hγ : 0 < γ := by linarith
  let L₁ : ℝ := max 10 (max (12 * C / (δ * γ)) (Real.sqrt (16 / (δ * γ))))
  let a₂ : ℝ := max x₀ (max (Real.exp L₁) ((16 / (δ * γ)) ^ 2))
  refine ⟨a₂, ?_, fun N j τ hN ha => ?_⟩
  · have h10 : (4 : ℝ) ≤ L₁ := le_trans (by norm_num) (le_max_left _ _)
    exact max_le_max_left x₀ ((Real.exp_le_exp.mpr h10).trans (le_max_left _ _))
  · let a : ℝ := blockStart N τ ρ j
    let b : ℝ := ρ * a
    have ha_x0 : x₀ ≤ a := (le_max_left _ _).trans ha
    have ha_exp : Real.exp L₁ ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    have ha_sq : (16 / (δ * γ)) ^ 2 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    have ha_gt4 : 4 < a := lt_of_lt_of_le hx₀ ha_x0
    have hb_x0 : x₀ ≤ b := ha_x0.trans (le_mul_of_one_le_left (by linarith) hρ1.le)
    have hL_ge : L₁ ≤ Real.log a := by
      rw [← Real.log_exp L₁]
      exact Real.log_le_log (Real.exp_pos L₁) ha_exp
    have hL_10 : (10 : ℝ) ≤ Real.log a := (le_max_left _ _).trans hL_ge
    have hL_pos : 0 < Real.log a := by linarith
    have hlog_le : Real.log a ≤ Real.log b :=
      Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hρ1.le)
    have hL_C : 12 * C / (δ * γ) ≤ Real.log a :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
    have hsub_card : (Iblock N τ ρ j).card ≤
        ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card + 1 := by
      let S1 := (Iblock N τ ρ j).filter (fun r => r ≤ ⌊a⌋₊)
      let S2 := (Iblock N τ ρ j).filter (fun r => ⌊a⌋₊ < r)
      have hs : (Iblock N τ ρ j).card = S1.card + S2.card := by
        have hnot : (Iblock N τ ρ j).filter (fun r : ℕ => ¬ r ≤ ⌊a⌋₊) = S2 := by
          ext r; simp [S2, Finset.mem_filter, not_le]
        rw [← hnot]
        exact (Finset.card_filter_add_card_filter_not (s := Iblock N τ ρ j) (p := fun r : ℕ => r ≤ ⌊a⌋₊)).symm
      have hS1 : S1.card ≤ 1 := by
        have hsub1 : S1 ⊆ {⌊a⌋₊} := by
          intro r hr
          have hr1 := Finset.mem_filter.mp hr
          have hra : a ≤ (r : ℝ) := (Finset.mem_filter.mp hr1.1).2.2.1
          have hrfl : ⌊a⌋₊ ≤ r := Nat.floor_le_of_le hra
          exact Finset.mem_singleton.mpr (by omega)
        simpa using Finset.card_le_card hsub1
      have hS2 : S2.card ≤ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card := by
        apply Finset.card_le_card
        intro r hr
        have hr1 := Finset.mem_filter.mp hr
        have hrf := Finset.mem_filter.mp hr1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr1.2, Nat.le_floor hrf.2.2.2.le⟩, hrf.2.1⟩
      omega
    have htheta_diff : ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ)) * Real.log a ≤
        Chebyshev.theta b - Chebyshev.theta a := by
      have hIoc_sub : Finset.Ioc 0 ⌊a⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ :=
        Finset.Ioc_subset_Ioc_right (Nat.floor_mono (le_mul_of_one_le_left (by linarith) hρ1.le))
      have hsum_split : Chebyshev.theta b =
          Chebyshev.theta a + ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
        unfold Chebyshev.theta
        have hpart : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
            ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime) ∪ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
          have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono (le_mul_of_one_le_left (by linarith) hρ1.le)
          constructor
          · rintro ⟨⟨hp0, hpb⟩, hp⟩
            by_cases hpa : p ≤ ⌊a⌋₊
            · left; exact ⟨⟨hp0, hpa⟩, hp⟩
            · right; exact ⟨⟨not_le.mp hpa, hpb⟩, hp⟩
          · rintro (⟨⟨hp0, hpa⟩, hp⟩ | ⟨⟨hpa, hpb⟩, hp⟩)
            · exact ⟨⟨hp0, hpa.trans hfl⟩, hp⟩
            · exact ⟨⟨by omega, hpb⟩, hp⟩
        have hdisj : Disjoint ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime)
            ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
          omega
        rw [hpart, Finset.sum_union hdisj]
      rw [hsum_split]
      have hle_sum : ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ)) * Real.log a ≤
          ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        have hp_gt : ⌊a⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp_a : a < (p : ℝ) := (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast hp_gt)
        exact Real.log_le_log (by linarith) hp_a.le
      linarith
    have hθa : a - C * a / (Real.log a) ^ 2 ≤ Chebyshev.theta a := by
      have h := (abs_le.mp (hθ a ha_x0)).1
      linarith
    have hθb : Chebyshev.theta b ≤ b + C * b / (Real.log b) ^ 2 := by
      have h := (abs_le.mp (hθ b hb_x0)).2
      linarith
    have hθ_err : Chebyshev.theta b - Chebyshev.theta a ≤
        γ * a + 3 * C * a / (Real.log a) ^ 2 := by
      have hb2a : b ≤ 2 * a := by
        dsimp [b]
        nlinarith [hρ2, show 0 ≤ a by linarith]
      have hdivb : C * b / (Real.log b) ^ 2 ≤ C * (2 * a) / (Real.log a) ^ 2 := by
        apply div_le_div₀ (by positivity) (by gcongr) (pow_pos hL_pos 2)
        exact pow_le_pow_left₀ hL_pos.le hlog_le 2
      have hba : b - a = γ * a := by dsimp [b, γ]; ring
      have hsum_err : C * (2 * a) / (Real.log a) ^ 2 + C * a / (Real.log a) ^ 2 =
          3 * C * a / (Real.log a) ^ 2 := by ring
      linarith
    have h3C : 3 * C / Real.log a ≤ (δ / 2) * γ := by
      have h1 : 12 * C ≤ (δ * γ) * Real.log a := by
        have hmul := mul_le_mul_of_nonneg_right hL_C (by positivity : 0 ≤ δ * γ)
        rw [div_mul_cancel₀ _ (mul_ne_zero hδ.ne' hγ.ne')] at hmul
        linarith
      have h2 : 3 * C ≤ (δ / 2 * γ) * Real.log a := by linarith
      exact (div_le_iff₀ hL_pos).mpr h2
    have hone : Real.log a ≤ (δ / 2) * γ * a := by
      have hsqrt_a : 16 / (δ * γ) ≤ Real.sqrt a := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 / (δ * γ))]
        exact Real.sqrt_le_sqrt ha_sq
      have hlog_a : Real.log a ≤ 2 * Real.sqrt a := log_le_two_sqrt (by linarith)
      have h2 : (16 / (δ * γ)) * Real.sqrt a ≤ (Real.sqrt a) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by linarith)] at h2
      have h3 : 2 * Real.sqrt a ≤ (δ / 2 * γ) * a := by
        have : (0 : ℝ) < δ * γ := by positivity
        calc 2 * Real.sqrt a
            = (δ * γ / 8) * ((16 / (δ * γ)) * Real.sqrt a) := by
              field_simp [this.ne']; ring
          _ ≤ (δ * γ / 8) * a := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (δ / 2 * γ) * a := by nlinarith [show 0 ≤ δ * γ * a by positivity]
      linarith
    have hcard_R : ((Iblock N τ ρ j).card : ℝ) ≤
        ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card + 1 := by exact_mod_cast hsub_card
    have hcard_mul : ((Iblock N τ ρ j).card : ℝ) * Real.log a ≤
        (1 + δ) * γ * a := by
      calc ((Iblock N τ ρ j).card : ℝ) * Real.log a
          ≤ ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) + 1) * Real.log a := by
            gcongr
        _ = ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ)) * Real.log a + Real.log a := by
            ring
        _ ≤ (γ * a + 3 * C * a / (Real.log a) ^ 2) + (δ / 2) * γ * a := by
            exact add_le_add (htheta_diff.trans hθ_err) hone
        _ = γ * a + (3 * C / Real.log a) * (a / Real.log a) + (δ / 2) * γ * a := by
            field_simp [hL_pos.ne']
        _ ≤ γ * a + ((δ / 2) * γ) * a + (δ / 2) * γ * a := by
            have ha_div : a / Real.log a ≤ a := by
              exact div_le_self (by linarith) (by linarith)
            gcongr
        _ = (1 + δ) * γ * a := by ring
    exact (le_div_iff₀ hL_pos).mpr hcard_mul

lemma diff_div_le_log_ratio_diff {L a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ L / 2) :
    (b - a) / (b * (L - b)) ≤
      (L⁻¹ * Real.log (b / (L - b))) - (L⁻¹ * Real.log (a / (L - a))) := by
  let F : ℝ → ℝ := fun t => L⁻¹ * Real.log (t / (L - t))
  have hL : 0 < L := by linarith
  have hF_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt F (1 / (t * (L - t))) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hLt : 0 < L - t := by linarith [ht.2, hb]
    have hquot : HasDerivAt (fun x => x / (L - x))
        ((1 * (L - t) - t * (0 - 1)) / (L - t) ^ 2) t :=
      (hasDerivAt_id t).div ((hasDerivAt_const t L).sub (hasDerivAt_id t)) hLt.ne'
    have hquot' : HasDerivAt (fun x => x / (L - x)) (L / (L - t) ^ 2) t := by
      convert hquot using 1; ring
    have hlog : HasDerivAt (Real.log ∘ fun x => x / (L - x))
        ((t / (L - t))⁻¹ * (L / (L - t) ^ 2)) t :=
      (Real.hasDerivAt_log (div_pos ht0 hLt).ne').comp t hquot'
    have hlog' : HasDerivAt (fun x => Real.log (x / (L - x)))
        ((t / (L - t))⁻¹ * (L / (L - t) ^ 2)) t := hlog
    have hmul := (hlog'.const_mul L⁻¹)
    convert hmul using 1
    field_simp [ht0.ne', hLt.ne', hL.ne']
  have hcont : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t => 1 / (t * (L - t))) hab hcont
    (fun t ht => hF_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc0 : 0 < c := ha.trans hc.1
  have hLc : 0 < L - c := by linarith [hc.2, hb]
  have hLb : 0 < L - b := by linarith [hb]
  have hprod_le : c * (L - c) ≤ b * (L - b) := by
    have hsub : b * (L - b) - c * (L - c) = (b - c) * (L - b - c) := by ring
    have h1 : 0 ≤ b - c := by linarith [hc.2]
    have h2 : 0 ≤ L - b - c := by linarith [hc.2, hb]
    linarith [mul_nonneg h1 h2]
  have hinv_le : 1 / (b * (L - b)) ≤ 1 / (c * (L - c)) :=
    one_div_le_one_div_of_le (mul_pos hc0 hLc) hprod_le
  have hba_pos : 0 < b - a := by linarith
  calc (b - a) / (b * (L - b))
      = (1 / (b * (L - b))) * (b - a) := by ring
    _ ≤ (1 / (c * (L - c))) * (b - a) := mul_le_mul_of_nonneg_right hinv_le hba_pos.le
    _ = ((F b - F a) / (b - a)) * (b - a) := by rw [← hslope]
    _ = F b - F a := div_mul_cancel₀ _ hba_pos.ne'

lemma Bblock_sum_card_le {C x₀ δ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) {τ ρ : ℝ} (hτ0 : 1 / 3 < τ) (hτ1 : τ < 1 / 2) (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      ∑ j ∈ Finset.range (numBlocks N τ ρ), ((Bblock N τ ρ j).card : ℝ) ≤
        (1 + δ) ^ 3 * ρ * ((N : ℝ) / Real.log (N : ℝ)) * Real.log ((1 - τ) / τ) := by
  obtain ⟨xJ, hxJ, hJ⟩ := Jblock_card_le hC hx₀ hθ hδ
  obtain ⟨a₁, _, hI_fn⟩ := Iblock_card_le hC hx₀ hθ hδ
  obtain ⟨aI, _, hI⟩ := hI_fn ρ hρ1 hρ2
  have hlog_ratio_pos : 0 < Real.log ((1 - τ) / τ) := by
    apply Real.log_pos
    rw [one_lt_div (by linarith)]
    linarith
  let T : ℝ := max (max xJ aI) (Real.exp 4)
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) (le_max_right _ _)
  let L_j0 : ℝ := Real.log ρ / (τ * (1 - τ) * δ * Real.log ((1 - τ) / τ))
  let N_real : ℝ := max (T ^ (1 / τ)) (max (Real.exp L_j0) (Real.exp 4))
  refine ⟨Nat.ceil N_real + 2, by omega, fun N hN => ?_⟩
  have hN_ge : N_real ≤ (N : ℝ) := (Nat.le_ceil N_real).trans (by exact_mod_cast (by omega : Nat.ceil N_real ≤ N))
  have hN_T : T ^ (1 / τ) ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
  have hN_L0 : Real.exp L_j0 ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_e4 : Real.exp 4 ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_pow_T : T ≤ (N : ℝ) ^ τ := by
    have := Real.rpow_le_rpow (by positivity) hN_T (by linarith : 0 ≤ τ)
    rwa [← Real.rpow_mul hT_pos.le, one_div_mul_cancel (by linarith : τ ≠ 0), Real.rpow_one] at this
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL_j0 : L_j0 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp L_j0]
    exact Real.log_le_log (Real.exp_pos L_j0) hN_L0
  have hterm_j : ∀ j ∈ Finset.range (numBlocks N τ ρ),
      ((Bblock N τ ρ j).card : ℝ) ≤
        (1 + δ) ^ 2 * ρ * (N : ℝ) *
          (Real.log ρ / (Real.log (blockStart N τ ρ j) *
            (Real.log (N : ℝ) - Real.log (blockStart N τ ρ j)))) := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    let a := blockStart N τ ρ j
    have ha_ge : (N : ℝ) ^ τ ≤ a := blockStart_ge_rpow (by omega) hρ1.le j
    have ha_le_sqrt : a ≤ Real.sqrt (N : ℝ) := blockStart_lt_sqrt_of_lt hN2 hτ1 hρ1 hj_lt
    have ha_pos : 0 < a := blockStart_pos (by omega) hρ1 j
    have ha_I : aI ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans (hN_pow_T.trans ha_ge)
    have hNa_ge : (N : ℝ) ^ τ ≤ (N : ℝ) / a := by
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) / Real.sqrt (N : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hN_pos), Real.mul_self_sqrt hN_pos.le]
      have ha_div : Real.sqrt (N : ℝ) ≤ (N : ℝ) / a :=
        hsqrt_le.trans (div_le_div_of_nonneg_left hN_pos.le ha_pos ha_le_sqrt)
      have htau_le : (N : ℝ) ^ τ ≤ Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      exact htau_le.trans ha_div
    have hNa_J : xJ ≤ (N : ℝ) / a :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (hN_pow_T.trans hNa_ge)
    have hI_j := hI N j τ (by omega) ha_I
    have hJ_j := hJ N j τ ρ (by omega) hρ1 hNa_J
    have ha_gt1 : 1 < a := by
      have he4 : Real.exp 4 ≤ a := (le_max_right _ _).trans (hN_pow_T.trans ha_ge)
      have : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    have hNa_gt1 : 1 < (N : ℝ) / a := by
      have he4 : Real.exp 4 ≤ (N : ℝ) / a := (le_max_right _ _).trans (hN_pow_T.trans hNa_ge)
      have : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    have hlog_a_pos : 0 < Real.log a := Real.log_pos ha_gt1
    have hlog_Na_pos : 0 < Real.log ((N : ℝ) / a) := Real.log_pos hNa_gt1
    have hlog_Na_eq : Real.log ((N : ℝ) / a) = Real.log (N : ℝ) - Real.log a :=
      Real.log_div hN_pos.ne' ha_pos.ne'
    have hρ_log : ρ - 1 ≤ ρ * Real.log ρ := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < ρ)
      have hmul := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ ρ)
      rwa [mul_sub, mul_one, mul_inv_cancel₀ (by linarith : ρ ≠ 0)] at hmul
    have hcard_mul : ((Bblock N τ ρ j).card : ℝ) =
        ((Iblock N τ ρ j).card : ℝ) * ((Jblock N τ ρ j).card : ℝ) := by
      unfold Bblock
      rw [Finset.card_product, Nat.cast_mul]
    rw [hcard_mul]
    calc ((Iblock N τ ρ j).card : ℝ) * ((Jblock N τ ρ j).card : ℝ)
        ≤ ((1 + δ) * (ρ - 1) * a / Real.log a) *
            ((1 + δ) * ((N : ℝ) / a) / Real.log ((N : ℝ) / a)) :=
          mul_le_mul hI_j hJ_j (Nat.cast_nonneg _) (by positivity)
      _ = (1 + δ) ^ 2 * (ρ - 1) * (N : ℝ) / (Real.log a * (Real.log (N : ℝ) - Real.log a)) := by
          rw [hlog_Na_eq]
          have hlog_diff_ne : Real.log (N : ℝ) - Real.log a ≠ 0 := by linarith [hlog_Na_eq, hlog_Na_pos]
          field_simp [ha_pos.ne', hlog_a_pos.ne', hlog_diff_ne]
      _ ≤ (1 + δ) ^ 2 * (ρ * Real.log ρ) * (N : ℝ) /
            (Real.log a * (Real.log (N : ℝ) - Real.log a)) := by
          have hlog_diff_pos : 0 < Real.log (N : ℝ) - Real.log a := by linarith [hlog_Na_eq, hlog_Na_pos]
          have hmul_pos : 0 ≤ Real.log a * (Real.log (N : ℝ) - Real.log a) :=
            mul_nonneg hlog_a_pos.le hlog_diff_pos.le
          gcongr
      _ = (1 + δ) ^ 2 * ρ * (N : ℝ) *
            (Real.log ρ / (Real.log a * (Real.log (N : ℝ) - Real.log a))) := by ring
  let t : ℕ → ℝ := fun j => Real.log (blockStart N τ ρ j)
  have ht_eq : ∀ j : ℕ, t j = τ * Real.log (N : ℝ) + (j : ℝ) * Real.log ρ := by
    intro j
    unfold t blockStart
    rw [Real.log_mul (Real.rpow_pos_of_pos hN_pos τ).ne' (pow_pos (by linarith) j).ne',
      Real.log_rpow hN_pos, Real.log_pow]
  let M := numBlocks N τ ρ
  have hM_pos : 0 < M := by unfold M numBlocks; omega
  have hsum_split : ∑ j ∈ Finset.range M,
        (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) =
      (Real.log ρ / (t 0 * (Real.log (N : ℝ) - t 0))) +
        ∑ j ∈ Finset.Ico 1 M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) := by
    have h0 : 0 ∈ Finset.range M := Finset.mem_range.mpr hM_pos
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  let F : ℝ → ℝ := fun u => (Real.log (N : ℝ))⁻¹ * Real.log (u / (Real.log (N : ℝ) - u))
  have ht_pos : ∀ j : ℕ, 0 < t j := by
    intro j
    rw [ht_eq j]
    have hlogρ : 0 ≤ Real.log ρ := (Real.log_pos hρ1).le
    have : 0 < τ * Real.log (N : ℝ) := mul_pos (by linarith) hL_pos
    linarith [mul_nonneg (Nat.cast_nonneg j) hlogρ]
  have ht_half : ∀ j < M, t j ≤ Real.log (N : ℝ) / 2 := by
    intro j hj
    have hle := blockStart_lt_sqrt_of_lt hN2 hτ1 hρ1 hj
    have hlog_le := Real.log_le_log (blockStart_pos (by omega) hρ1 j) hle
    rw [Real.sqrt_eq_rpow, Real.log_rpow hN_pos] at hlog_le
    change t j ≤ Real.log (N : ℝ) / 2
    linarith
  have htail_le : ∑ j ∈ Finset.Ico 1 M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) ≤
      (Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ) := by
    have hstep : ∀ j ∈ Finset.Ico 1 M,
        Real.log ρ / (t j * (Real.log (N : ℝ) - t j)) ≤ F (t j) - F (t (j - 1)) := by
      intro j hj
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hjM := (Finset.mem_Ico.mp hj).2
      have hdiff : t j - t (j - 1) = Real.log ρ := by
        rw [ht_eq j, ht_eq (j - 1)]
        have hjcast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hj1).symm
        rw [hjcast]; ring
      have hlt : t (j - 1) < t j := by
        linarith [Real.log_pos hρ1]
      rw [← hdiff]
      exact diff_div_le_log_ratio_diff (ht_pos (j - 1)) hlt (ht_half j hjM)
    have hsum1 : ∑ j ∈ Finset.Ico 1 M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) ≤
        ∑ j ∈ Finset.Ico 1 M, (F (t j) - F (t (j - 1))) :=
      Finset.sum_le_sum hstep
    have htele : ∑ j ∈ Finset.Ico 1 M, (F (t j) - F (t (j - 1))) = F (t (M - 1)) - F (t 0) := by
      have hbij : ∑ j ∈ Finset.Ico 1 M, (F (t j) - F (t (j - 1))) =
          ∑ k ∈ Finset.range (M - 1), (F (t (k + 1)) - F (t k)) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range]; have := (Finset.mem_Ico.mp hj).1; have := (Finset.mem_Ico.mp hj).2; omega
        · intro a ha b hb hab; have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega
        · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1]
      rw [hbij, Finset.sum_range_sub (fun k => F (t k)) (M - 1)]
    have hFM_le : F (t (M - 1)) ≤ 0 := by
      have htM : t (M - 1) ≤ Real.log (N : ℝ) / 2 := ht_half (M - 1) (Nat.sub_lt hM_pos Nat.one_pos)
      have htM_pos : 0 < t (M - 1) := ht_pos (M - 1)
      have hLM_pos : 0 < Real.log (N : ℝ) - t (M - 1) := by linarith
      have hle1 : t (M - 1) / (Real.log (N : ℝ) - t (M - 1)) ≤ 1 := by
        rw [div_le_one hLM_pos]; linarith
      have hlog_le0 : Real.log (t (M - 1) / (Real.log (N : ℝ) - t (M - 1))) ≤ 0 :=
        Real.log_nonpos (div_pos htM_pos hLM_pos).le hle1
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hL_pos.le) hlog_le0
    have hF0_eq : - F (t 0) = (Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ) := by
      dsimp [F]
      have ht0 : t 0 = τ * Real.log (N : ℝ) := by rw [ht_eq 0]; simp
      rw [ht0]
      have hrat : (τ * Real.log (N : ℝ)) / (Real.log (N : ℝ) - τ * Real.log (N : ℝ)) =
          ((1 - τ) / τ)⁻¹ := by
        field_simp [hL_pos.ne', (by linarith : τ ≠ 0), (by linarith : 1 - τ ≠ 0)]
      rw [hrat, Real.log_inv]
      ring
    linarith
  have hj0_le : Real.log ρ / (t 0 * (Real.log (N : ℝ) - t 0)) ≤
      δ * ((Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ)) := by
    have ht0 : t 0 = τ * Real.log (N : ℝ) := by rw [ht_eq 0]; simp
    rw [ht0]
    have htau_pos : 0 < τ := by linarith
    have htau1_pos : 0 < 1 - τ := by linarith
    have hL_j0_den : 0 < τ * (1 - τ) * δ * Real.log ((1 - τ) / τ) := by positivity
    have hL_j0_mul : Real.log ρ ≤ (δ * Real.log ((1 - τ) / τ)) * (τ * (1 - τ) * Real.log (N : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hL_j0 hL_j0_den.le
      dsimp [L_j0] at hmul
      rw [div_mul_cancel₀ _ hL_j0_den.ne'] at hmul
      linarith
    have hden : 0 < τ * Real.log (N : ℝ) * (Real.log (N : ℝ) - τ * Real.log (N : ℝ)) := by
      have : 0 < Real.log (N : ℝ) - τ * Real.log (N : ℝ) := by
        have := mul_pos htau1_pos hL_pos
        linarith
      positivity
    rw [div_le_iff₀ hden]
    calc Real.log ρ
        ≤ (δ * Real.log ((1 - τ) / τ)) * (τ * (1 - τ) * Real.log (N : ℝ)) := hL_j0_mul
      _ = δ * ((Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ)) *
            (τ * Real.log (N : ℝ) * (Real.log (N : ℝ) - τ * Real.log (N : ℝ))) := by
          field_simp [hL_pos.ne']
  have hsum_t_le : ∑ j ∈ Finset.range M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) ≤
      (1 + δ) * ((Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ)) := by
    rw [hsum_split]
    linarith
  calc ∑ j ∈ Finset.range M, ((Bblock N τ ρ j).card : ℝ)
      ≤ ∑ j ∈ Finset.range M,
          (1 + δ) ^ 2 * ρ * (N : ℝ) * (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hterm_j j hj
    _ = (1 + δ) ^ 2 * ρ * (N : ℝ) *
          ∑ j ∈ Finset.range M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 + δ) ^ 2 * ρ * (N : ℝ) *
          ((1 + δ) * ((Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ))) := by
        apply mul_le_mul_of_nonneg_left hsum_t_le (by positivity)
    _ = (1 + δ) ^ 3 * ρ * ((N : ℝ) / Real.log (N : ℝ)) * Real.log ((1 - τ) / τ) := by
        ring

/-! ### Part E: Remainder bound via Cauchy-Schwarz, Siegel-Walfisz, and Large Sieve -/

lemma prod_succ_div_eq_add_one (k : ℕ) :
    (∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1))) = (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm]
    push_cast
    ring

lemma div_totient_le_log_add_one {f : ℕ} (hf : 1 ≤ f) :
    (f : ℝ) / (f.totient : ℝ) ≤ (Nat.log 2 f + 1 : ℝ) := by
  rw [totient_div_self_eq_prod f (by omega)]
  let S := f.primeFactors
  let k := S.card
  let e := S.orderIsoOfFin rfl
  have he_pr : ∀ i : Fin k, (e i : ℕ).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).2
  have he_ge : ∀ i : Fin k, i.1 + 2 ≤ (e i : ℕ) := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact (he_pr ⟨0, hi⟩).two_le
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_lt hi
      have hlt : (e ⟨m, hm⟩ : ℕ) < (e ⟨m + 1, hi⟩ : ℕ) :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have ihm : m + 2 ≤ (e ⟨m, hm⟩ : ℕ) := ih hm
      dsimp only at hlt ⊢
      omega
  have hprod_eq : (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) =
      ∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1)) := by
    rw [← Finset.prod_coe_sort S (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    exact (Equiv.prod_comp e.toEquiv (fun x : S => ((x : ℕ) : ℝ) / (((x : ℕ) : ℝ) - 1))).symm
  have hprod_le : (∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1))) ≤
      ∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) := by
    apply prod_le_prod_nonneg Finset.univ
    · intro i _
      have hi2 : (2 : ℝ) ≤ (e i : ℕ) := by exact_mod_cast (he_pr i).two_le
      have h1 : (0 : ℝ) < ((e i : ℕ) : ℝ) - 1 := by linarith
      positivity
    · intro i _
      have hge : (i.1 : ℝ) + 2 ≤ ((e i : ℕ) : ℝ) := by exact_mod_cast he_ge i
      have h1 : (0 : ℝ) < ((e i : ℕ) : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  have h2pow : 2 ^ k ≤ f := by
    calc 2 ^ k = ∏ _ ∈ S, 2 := by simp [k]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ f := Nat.le_of_dvd hf (Nat.prod_primeFactors_dvd f)
  have hk_log : k ≤ Nat.log 2 f := Nat.le_log_of_pow_le Nat.one_lt_two h2pow
  have hk_R : (k : ℝ) + 1 ≤ (Nat.log 2 f : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hk_log 1
  calc (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)))
      = ∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1)) := hprod_eq
    _ ≤ ∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) := hprod_le
    _ = (k : ℝ) + 1 := prod_succ_div_eq_add_one k
    _ ≤ (Nat.log 2 f + 1 : ℝ) := hk_R

lemma card_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    d.divisors.card = 2 ^ d.primeFactors.card := by
  rw [← Finset.card_powerset d.primeFactors]
  refine Finset.card_bij (fun a _ => a.primeFactors) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) hd0)
  · intro a ha b hb hab
    have hasq := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hbsq := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    rw [← Nat.prod_primeFactors_of_squarefree hasq, ← Nat.prod_primeFactors_of_squarefree hbsq, hab]
  · intro T hT
    have hT' := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT' hp)
    refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_, hd0⟩, primeFactors_prod_primes T hT_pr⟩
    calc ∏ p ∈ T, p ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ id hT'
      _ = d := Nat.prod_primeFactors_of_squarefree hd

lemma harmonic_nonneg (D : ℕ) : 0 ≤ (harmonic D : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  exact Finset.sum_nonneg (fun k _ => by simp only [Rat.cast_inv, Rat.cast_natCast]; positivity)

lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_sq (by linarith)] at h

lemma sum_two_pow_omega_div_le (D k : ℕ) :
    ∀ S : Finset ℕ, S ⊆ (Finset.Icc 1 D).filter Squarefree →
      ∑ d ∈ S, (((2 ^ k : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) ≤ (harmonic D : ℝ) ^ (2 ^ k) := by
  induction k with
  | zero =>
    intro S hS
    simp only [pow_zero, Nat.cast_one, one_pow, one_div, pow_one]
    calc ∑ d ∈ S, (d : ℝ)⁻¹
        ≤ ∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact hS.trans (Finset.filter_subset _ _)
          · intro _ _ _; positivity
      _ = (harmonic D : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          simp only [Rat.cast_inv, Rat.cast_natCast]
  | succ k ih =>
    intro S hS
    let T := (Finset.Icc 1 D).filter Squarefree
    have hST : S ⊆ T := hS
    let r : ℕ := 2 ^ k
    have hih : ∑ a ∈ T, ((r : ℝ) ^ a.primeFactors.card / (a : ℝ)) ≤ (harmonic D : ℝ) ^ r :=
      ih T Subset.rfl
    have hinner : ∀ d ∈ T,
        (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
          ∑ a ∈ d.divisors, ((r : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
            ((r : ℝ) ^ (d / a).primeFactors.card / ((d / a : ℕ) : ℝ)) := by
      intro d hd
      have hd_f := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_f.1).1
      have hd_sq : Squarefree d := hd_f.2
      have hterm : ∀ a ∈ d.divisors,
          ((r : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
            ((r : ℝ) ^ (d / a).primeFactors.card / ((d / a : ℕ) : ℝ)) =
          (r : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
        intro a ha
        have had : a ∣ d := Nat.dvd_of_mem_divisors ha
        have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
        have hb_pos : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd hd1 had) ha_pos
        have hab_eq : a * (d / a) = d := Nat.mul_div_cancel' had
        have hcop : Nat.Coprime a (d / a) := by
          have hsq' := hd_sq
          rw [← hab_eq] at hsq'
          exact Nat.coprime_of_squarefree_mul hsq'
        have hpf : d.primeFactors = a.primeFactors ∪ (d / a).primeFactors := by
          conv_lhs => rw [← hab_eq]
          exact Nat.primeFactors_mul (Nat.ne_of_gt ha_pos) (Nat.ne_of_gt hb_pos)
        have hdisj : Disjoint a.primeFactors (d / a).primeFactors := hcop.disjoint_primeFactors
        have hcard : d.primeFactors.card = a.primeFactors.card + (d / a).primeFactors.card := by
          rw [hpf, Finset.card_union_of_disjoint hdisj]
        have haR : (a : ℝ) ≠ 0 := by positivity
        have hbR : ((d / a : ℕ) : ℝ) ≠ 0 := by positivity
        have hdR : (d : ℝ) = (a : ℝ) * ((d / a : ℕ) : ℝ) := by exact_mod_cast hab_eq.symm
        rw [hcard, pow_add, hdR]
        field_simp [haR, hbR]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          card_divisors_of_squarefree hd_sq (by omega), Nat.cast_pow, Nat.cast_ofNat]
      have h2r : (2 : ℝ) ^ (k + 1) = 2 * (r : ℝ) := by
        dsimp [r]; push_cast; ring
      push_cast
      rw [h2r, mul_pow]
      ring
    let P := T.sigma (fun d => d.divisors)
    let g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hg_maps : ∀ x ∈ P, g x ∈ T ×ˢ T := by
      rintro ⟨d, a⟩ hx
      have hdT := (Finset.mem_sigma.mp hx).1
      have haD := (Finset.mem_sigma.mp hx).2
      have hd_f := Finset.mem_filter.mp hdT
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_f.1).1
      have hdD : d ≤ D := (Finset.mem_Icc.mp hd_f.1).2
      have had : a ∣ d := Nat.dvd_of_mem_divisors haD
      have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors haD
      have hb1 : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd hd1 had) ha1
      exact Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, (Nat.le_of_dvd hd1 had).trans hdD⟩,
          hd_f.2.squarefree_of_dvd had⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, (Nat.div_le_self d a).trans hdD⟩,
          hd_f.2.squarefree_of_dvd (Nat.div_dvd_of_dvd had)⟩⟩
    have hg_inj : Set.InjOn g (P : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨d₁, a₁⟩ hx₁ ⟨d₂, a₂⟩ hx₂ heq
      have h1 : a₁ = a₂ := congrArg Prod.fst heq
      have h2 : d₁ / a₁ = d₂ / a₂ := congrArg Prod.snd heq
      have ha1 : a₁ ∣ d₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁).2
      have ha2 : a₂ ∣ d₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂).2
      rw [h1] at h2
      have hd_eq : d₁ = d₂ := by
        calc d₁ = a₁ * (d₁ / a₁) := (Nat.mul_div_cancel' ha1).symm
          _ = a₂ * (d₁ / a₂) := by rw [h1]
          _ = a₂ * (d₂ / a₂) := by rw [h2]
          _ = d₂ := Nat.mul_div_cancel' ha2
      subst hd_eq h1
      rfl
    have hprod_sum : (∑ x ∈ P, ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
          ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ))) ≤
        (∑ a ∈ T, ((r : ℝ) ^ a.primeFactors.card / (a : ℝ))) *
          (∑ b ∈ T, ((r : ℝ) ^ b.primeFactors.card / (b : ℝ))) := by
      have himg : (∑ x ∈ P, ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
            ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ))) =
          ∑ y ∈ P.image g, ((r : ℝ) ^ y.1.primeFactors.card / (y.1 : ℝ)) *
            ((r : ℝ) ^ y.2.primeFactors.card / (y.2 : ℝ)) :=
        (Finset.sum_image (f := fun y : ℕ × ℕ => ((r : ℝ) ^ y.1.primeFactors.card / (y.1 : ℝ)) *
          ((r : ℝ) ^ y.2.primeFactors.card / (y.2 : ℝ))) hg_inj).symm
      rw [himg, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hg_maps x hx
      · intro y _ _
        exact mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))
          (div_nonneg (by positivity) (Nat.cast_nonneg _))
    have hS_le_T : ∑ d ∈ S, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) ≤
        ∑ d ∈ T, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hST
      intro _ _ _; positivity
    have hT_eq : ∑ d ∈ T, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
        ∑ x ∈ P, ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
          ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ)) := by
      rw [Finset.sum_congr rfl hinner]
      exact (Finset.sum_sigma (s := T) (t := fun d => d.divisors)
        (f := fun x => ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
          ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ)))).symm
    have hharm_nn : 0 ≤ (harmonic D : ℝ) := harmonic_nonneg D
    calc ∑ d ∈ S, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ))
        ≤ ∑ d ∈ T, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) := hS_le_T
      _ = ∑ x ∈ P, ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
            ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ)) := hT_eq
      _ ≤ (∑ a ∈ T, ((r : ℝ) ^ a.primeFactors.card / (a : ℝ))) *
            (∑ b ∈ T, ((r : ℝ) ^ b.primeFactors.card / (b : ℝ))) := hprod_sum
      _ ≤ (harmonic D : ℝ) ^ r * (harmonic D : ℝ) ^ r :=
            mul_le_mul hih hih (Finset.sum_nonneg (fun _ _ =>
              div_nonneg (by positivity) (Nat.cast_nonneg _))) (pow_nonneg hharm_nn r)
      _ = (harmonic D : ℝ) ^ (2 ^ (k + 1)) := by
            rw [← pow_add, show r + r = 2 ^ (k + 1) by dsimp [r]; ring]

lemma sum_inv_totient_le (D : ℕ) (S : Finset ℕ) (hS : S ⊆ (Finset.Icc 1 D).filter Squarefree) :
    ∑ d ∈ S, (d.totient : ℝ)⁻¹ ≤ (harmonic D : ℝ) ^ 2 := by
  have hle : ∑ d ∈ S, (d.totient : ℝ)⁻¹ ≤
      ∑ d ∈ S, (((2 ^ 1 : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdf := Finset.mem_filter.mp (hS hd)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdf.1).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdiv : (d.totient : ℝ)⁻¹ =
        (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← totient_div_self_eq_prod d (by omega)]
      field_simp [hdR.ne', (by exact_mod_cast (Nat.totient_pos.mpr hd1).ne' : (d.totient : ℝ) ≠ 0)]
    rw [hdiv, div_eq_mul_inv, mul_comm _ (d : ℝ)⁻¹]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ _ ∈ d.primeFactors, (2 : ℝ) := by
          apply prod_le_prod_nonneg
          · intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
          · intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [div_le_iff₀ h1]
            linarith
      _ = ((2 ^ 1 : ℕ) : ℝ) ^ d.primeFactors.card := by simp
  simpa using hle.trans (sum_two_pow_omega_div_le D 1 S hS)

lemma sum_nine_pow_div_totient_le {N R : ℕ} (hN : Even N) :
    ∑ d ∈ DsetSquare N R, (9 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) ≤
      (harmonic (R ^ 2) : ℝ) ^ 16 := by
  have hsub : DsetSquare N R ⊆ (Finset.Icc 1 (R ^ 2)).filter Squarefree := by
    intro d hd
    have hmem := mem_Dset_iff.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩, hmem.2.2.1⟩
  have hle : ∑ d ∈ DsetSquare N R, (9 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) ≤
      ∑ d ∈ DsetSquare N R, (((2 ^ 4 : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
    apply Finset.sum_le_sum
    intro d hd
    have hmem := mem_Dset_iff.mp (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := hmem.1
    have hd_cop : Nat.Coprime d N := hmem.2.2.2
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdiv : (d.totient : ℝ)⁻¹ =
        (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← totient_div_self_eq_prod d (by omega)]
      field_simp [hdR.ne', (by exact_mod_cast (Nat.totient_pos.mpr hd1).ne' : (d.totient : ℝ) ≠ 0)]
    rw [div_eq_mul_inv, hdiv, ← mul_assoc, mul_comm ((9 : ℝ) ^ d.primeFactors.card) (d : ℝ)⁻¹,
        mul_assoc, div_eq_mul_inv ((((2 ^ 4 : ℕ) : ℝ) ^ d.primeFactors.card)) (d : ℝ),
        mul_comm _ (d : ℝ)⁻¹]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.prod_const (b := (9 : ℝ)), ← Finset.prod_mul_distrib]
    calc ∏ p ∈ d.primeFactors, (9 : ℝ) * ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ _ ∈ d.primeFactors, (16 : ℝ) := by
          apply prod_le_prod_nonneg
          · intro p hp
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast odd_prime_of_coprime_even hN hd_cop hp
            have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
          · intro p hp
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast odd_prime_of_coprime_even hN hd_cop hp
            have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [mul_div_assoc', div_le_iff₀ h1]
            linarith
      _ = ((2 ^ 4 : ℕ) : ℝ) ^ d.primeFactors.card := by
          rw [Finset.prod_const]
          norm_num
  simpa using hle.trans (sum_two_pow_omega_div_le (R ^ 2) 4 (DsetSquare N R) hsub)

lemma harmonic_le_log_add_one {D : ℕ} (hD : 1 ≤ D) :
    (harmonic D : ℝ) ≤ Real.log (D : ℝ) + 1 := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  have h1 : 1 ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨le_rfl, hD⟩
  rw [← Finset.add_sum_erase _ _ h1]
  have her : (Finset.Icc 1 D).erase 1 = Finset.Icc 2 D := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [her, Nat.cast_one, inv_one]
  have hstep : ∀ k ∈ Finset.Icc 2 D,
      (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
    have hpos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) (by linarith)
    have hlog := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : 1 - ((k : ℝ) / ((k : ℝ) - 1))⁻¹ = (k : ℝ)⁻¹ := by
      have hne1 : (k : ℝ) ≠ 0 := by linarith
      have hne2 : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    rw [hinv, Real.log_div (by linarith) (by linarith), ← hkm] at hlog
    exact hlog
  have hsum_le : ∑ k ∈ Finset.Icc 2 D, (k : ℝ)⁻¹ ≤
      ∑ k ∈ Finset.Icc 2 D, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum hstep
  have htele : ∑ k ∈ Finset.Icc 2 D, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
      Real.log (D : ℝ) := by
    rcases Nat.eq_or_lt_of_le hD with rfl | hD2
    · simp
    · have hbij : ∑ k ∈ Finset.Icc 2 D, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
          ∑ m ∈ Finset.range (D - 1), (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega
        · intro a ha b hb hab; have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
        · intro m hm; rw [Finset.mem_range] at hm; exact ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega]
      rw [hbij, Finset.sum_range_sub (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ)) (D - 1),
          show D - 1 + 1 = D by omega]
      simp
  linarith

lemma abs_pairRem_Bblock_le {N R j : ℕ} (hN : 2 ≤ N) (_hR : 1 ≤ R)
    (hD_sqrt : (R : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ))
    {τ ρ : ℝ} (hτ1 : τ < 1 / 2) (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2)
    (hRN : (R : ℝ) < (N : ℝ) ^ τ) (hj : j < numBlocks N τ ρ)
    {d : ℕ} (hd : d ∈ DsetSquare N R) :
    |pairRem (Bblock N τ ρ j) N d| ≤ 4 * (N : ℝ) / (d.totient : ℝ) := by
  have hd_mem := mem_Dset_iff.mp (Finset.mem_filter.mp hd).1
  have hd1 : 1 ≤ d := hd_mem.1
  have hdR2 : d ≤ R ^ 2 := hd_mem.2.1
  have hd_pos : 0 < d := hd1
  have htot_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
  let a := blockStart N τ ρ j
  have ha_pos : 0 < a := blockStart_pos (by omega) hρ1 j
  have ha_sqrt : a ≤ Real.sqrt (N : ℝ) := blockStart_lt_sqrt_of_lt hN hτ1 hρ1 hj
  have hI_le : ((Iblock N τ ρ j).card : ℝ) ≤ 2 * a := by
    have hsub : Iblock N τ ρ j ⊆ Finset.Icc 1 ⌊2 * a⌋₊ := by
      intro r hr
      have hrf := Finset.mem_filter.mp hr
      have hr_le : (r : ℝ) ≤ 2 * a := hrf.2.2.2.le.trans (mul_le_mul_of_nonneg_right hρ2 ha_pos.le)
      exact Finset.mem_Icc.mpr ⟨hrf.2.1.pos, Nat.le_floor hr_le⟩
    calc ((Iblock N τ ρ j).card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * a⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * a⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ 2 * a := Nat.floor_le (by positivity)
  have hJ_le : ((Jblock N τ ρ j).card : ℝ) ≤ (N : ℝ) / a := by
    have hsub : Jblock N τ ρ j ⊆ Finset.Icc 1 ⌊(N : ℝ) / a⌋₊ := by
      intro q hq
      have hqf := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨hqf.2.1.pos, Nat.le_floor hqf.2.2.2⟩
    calc ((Jblock N τ ρ j).card : ℝ) ≤ ((Finset.Icc 1 ⌊(N : ℝ) / a⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊(N : ℝ) / a⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ (N : ℝ) / a := Nat.floor_le (by positivity)
  have hB_le : ((Bblock N τ ρ j).card : ℝ) ≤ 2 * (N : ℝ) := by
    unfold Bblock
    rw [Finset.card_product, Nat.cast_mul]
    calc ((Iblock N τ ρ j).card : ℝ) * ((Jblock N τ ρ j).card : ℝ)
        ≤ (2 * a) * ((N : ℝ) / a) := mul_le_mul hI_le hJ_le (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (N : ℝ) := by field_simp [ha_pos.ne']
  have hJr_le : ∀ r ∈ Iblock N τ ρ j,
      (((Jblock N τ ρ j).filter (fun q => Nat.ModEq d (r * q) N)).card : ℝ) ≤
        (N : ℝ) / (a * (d : ℝ)) + 1 := by
    intro r hr
    let Jr := (Jblock N τ ρ j).filter (fun q => Nat.ModEq d (r * q) N)
    let U := ⌊(N : ℝ) / a⌋₊
    have hcop_rd : Nat.Coprime r d := coprime_Iblock_DsetSquare (by omega) hρ1.le hRN hr hd
    have hmaps : ∀ q ∈ Jr, q / d ∈ Finset.range (U / d + 1) := by
      intro q hq
      have hqJ := (Finset.mem_filter.mp hq).1
      have hqU : q ≤ U := Nat.le_floor (Finset.mem_filter.mp hqJ).2.2.2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hqU))
    have hinj : Set.InjOn (fun q : ℕ => q / d) (Jr : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ hdiv
      have hm1 : Nat.ModEq d (r * q₁) N := (Finset.mem_filter.mp hq₁).2
      have hm2 : Nat.ModEq d (r * q₂) N := (Finset.mem_filter.mp hq₂).2
      have hmul : Nat.ModEq d (r * q₁) (r * q₂) := hm1.trans hm2.symm
      have hq12 : Nat.ModEq d q₁ q₂ := by
        rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at hmul ⊢
        have hcop_Z : IsCoprime (d : ℤ) (r : ℤ) := hcop_rd.symm.isCoprime
        have hdvd_mul : (d : ℤ) ∣ (r : ℤ) * ((q₂ : ℤ) - (q₁ : ℤ)) := by
          simpa [mul_sub, Int.cast_mul] using hmul
        exact hcop_Z.dvd_of_dvd_mul_left hdvd_mul
      have hmod_eq : q₁ % d = q₂ % d := hq12
      dsimp only at hdiv
      have h1 := Nat.div_add_mod q₁ d
      have h2 := Nat.div_add_mod q₂ d
      rw [hdiv, hmod_eq] at h1
      omega
    have hcard : Jr.card ≤ U / d + 1 := by
      calc Jr.card ≤ (Finset.range (U / d + 1)).card :=
            Finset.card_le_card_of_injOn (fun q => q / d) hmaps hinj
        _ = U / d + 1 := Finset.card_range _
    have hU_le : (U : ℝ) ≤ (N : ℝ) / a := Nat.floor_le (by positivity)
    have hdiv_le : ((U / d : ℕ) : ℝ) ≤ (N : ℝ) / (a * (d : ℝ)) := by
      have h1 : ((U / d : ℕ) : ℝ) ≤ (U : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self U d
      have h2 : (U : ℝ) / (d : ℝ) ≤ ((N : ℝ) / a) / (d : ℝ) :=
        div_le_div_of_nonneg_right hU_le (by positivity)
      rw [div_div] at h2
      exact h1.trans h2
    calc (Jr.card : ℝ) ≤ ((U / d + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ((U / d : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (N : ℝ) / (a * (d : ℝ)) + 1 := by linarith [hdiv_le]
  have hfib_B : (((Bblock N τ ρ j).filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card : ℝ) =
      ∑ r ∈ Iblock N τ ρ j, (((Jblock N τ ρ j).filter (fun q => Nat.ModEq d (r * q) N)).card : ℝ) := by
    have hnat : ((Bblock N τ ρ j).filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card =
        ∑ r ∈ Iblock N τ ρ j, ((Jblock N τ ρ j).filter (fun q => Nat.ModEq d (r * q) N)).card := by
      unfold Bblock
      let emb : ℕ → (ℕ ↪ ℕ × ℕ) := fun r => ⟨fun q => (r, q), fun _ _ h => (Prod.mk.inj h).2⟩
      have heq : (Iblock N τ ρ j ×ˢ Jblock N τ ρ j).filter (fun x => Nat.ModEq d (x.1 * x.2) N) =
          (Iblock N τ ρ j).biUnion (fun r =>
            ((Jblock N τ ρ j).filter (fun q => Nat.ModEq d (r * q) N)).map (emb r)) := by
        ext ⟨r, q⟩
        simp only [emb, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hr, hq⟩, hm⟩
          exact ⟨r, hr, q, ⟨hq, hm⟩, rfl⟩
        · rintro ⟨r', hr', q', ⟨hq', hm'⟩, heq'⟩
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          exact ⟨⟨hr', hq'⟩, hm'⟩
      rw [heq, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro r _
        rw [Finset.card_map]
      · intro r₁ _ r₂ _ hne
        simp only [emb, Function.onFun, Finset.disjoint_left, Finset.mem_map]
        rintro ⟨r, q⟩ ⟨_, _, hq1⟩ ⟨_, _, hq2⟩
        have e1 : r₁ = r := (Prod.mk.inj hq1).1
        have e2 : r₂ = r := (Prod.mk.inj hq2).1
        exact hne (e1.trans e2.symm)
    exact_mod_cast hnat
  have hcount_le : (((Bblock N τ ρ j).filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card : ℝ) ≤
      4 * (N : ℝ) / (d.totient : ℝ) := by
    have had_le_N : a * (d : ℝ) ≤ (N : ℝ) := by
      have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt (N : ℝ) :=
        (show (d : ℝ) ≤ (R : ℝ) ^ 2 by exact_mod_cast hdR2).trans hD_sqrt
      calc a * (d : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul ha_sqrt hd_le_sqrt (by positivity) (Real.sqrt_nonneg _)
        _ = (N : ℝ) := Real.mul_self_sqrt (by positivity)
    have ha_le_Nd : a ≤ (N : ℝ) / (d : ℝ) := (le_div_iff₀ (by positivity)).mpr had_le_N
    have htot_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
    calc (((Bblock N τ ρ j).filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card : ℝ)
        = ∑ r ∈ Iblock N τ ρ j,
            (((Jblock N τ ρ j).filter (fun q => Nat.ModEq d (r * q) N)).card : ℝ) := hfib_B
      _ ≤ ∑ _ ∈ Iblock N τ ρ j, ((N : ℝ) / (a * (d : ℝ)) + 1) := Finset.sum_le_sum hJr_le
      _ = ((Iblock N τ ρ j).card : ℝ) * ((N : ℝ) / (a * (d : ℝ)) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * a) * ((N : ℝ) / (a * (d : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_right hI_le (by positivity)
      _ = 2 * (N : ℝ) / (d : ℝ) + 2 * a := by field_simp [ha_pos.ne', (by positivity : (d : ℝ) ≠ 0)]
      _ ≤ 2 * (N : ℝ) / (d : ℝ) + 2 * ((N : ℝ) / (d : ℝ)) := by linarith
      _ = 4 * (N : ℝ) / (d : ℝ) := by ring
      _ ≤ 4 * (N : ℝ) / (d.totient : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) htot_pos htot_le
  have hBdiv : ((Bblock N τ ρ j).card : ℝ) / (d.totient : ℝ) ≤ 4 * (N : ℝ) / (d.totient : ℝ) := by
    calc ((Bblock N τ ρ j).card : ℝ) / (d.totient : ℝ)
        ≤ (2 * (N : ℝ)) / (d.totient : ℝ) := div_le_div_of_nonneg_right hB_le htot_pos.le
      _ ≤ (4 * (N : ℝ)) / (d.totient : ℝ) := by gcongr; norm_num
  unfold pairRem
  rw [abs_le]
  constructor
  · have h0 : (0 : ℝ) ≤ (((Bblock N τ ρ j).filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  · have h0 : (0 : ℝ) ≤ ((Bblock N τ ρ j).card : ℝ) / (d.totient : ℝ) := by positivity
    linarith

lemma selberg_rem_cs {N R j : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hR : 1 ≤ R)
    (hD_sqrt : (R : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ))
    {τ ρ : ℝ} (hτ1 : τ < 1 / 2) (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2)
    (hRN : (R : ℝ) < (N : ℝ) ^ τ) (hj : j < numBlocks N τ ρ) :
    (∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d|) ^ 2 ≤
      (4 * (N : ℝ) * (harmonic (R ^ 2) : ℝ) ^ 16) *
        ∑ d ∈ DsetSquare N R, |pairRem (Bblock N τ ρ j) N d| := by
  let B := Bblock N τ ρ j
  have hsq : ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem B N d| =
      ∑ d ∈ DsetSquare N R,
        ((3 : ℝ) ^ d.primeFactors.card * Real.sqrt |pairRem B N d|) * Real.sqrt |pairRem B N d| := by
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  rw [hsq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (DsetSquare N R)
    (fun d => (3 : ℝ) ^ d.primeFactors.card * Real.sqrt |pairRem B N d|)
    (fun d => Real.sqrt |pairRem B N d|)
  have hleft : ∑ d ∈ DsetSquare N R,
        ((3 : ℝ) ^ d.primeFactors.card * Real.sqrt |pairRem B N d|) ^ 2 ≤
      4 * (N : ℝ) * (harmonic (R ^ 2) : ℝ) ^ 16 := by
    calc ∑ d ∈ DsetSquare N R, ((3 : ℝ) ^ d.primeFactors.card * Real.sqrt |pairRem B N d|) ^ 2
        = ∑ d ∈ DsetSquare N R, (9 : ℝ) ^ d.primeFactors.card * |pairRem B N d| := by
          apply Finset.sum_congr rfl
          intro d _
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_mul, mul_comm d.primeFactors.card 2,
              pow_mul]
          norm_num
      _ ≤ ∑ d ∈ DsetSquare N R, (9 : ℝ) ^ d.primeFactors.card * (4 * (N : ℝ) / (d.totient : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          exact mul_le_mul_of_nonneg_left
            (abs_pairRem_Bblock_le hN2 hR hD_sqrt hτ1 hρ1 hρ2 hRN hj hd) (by positivity)
      _ = (4 * (N : ℝ)) * ∑ d ∈ DsetSquare N R, (9 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
      _ ≤ (4 * (N : ℝ)) * (harmonic (R ^ 2) : ℝ) ^ 16 :=
          mul_le_mul_of_nonneg_left (sum_nine_pow_div_totient_le hN) (by positivity)
  have hright : ∑ d ∈ DsetSquare N R, (Real.sqrt |pairRem B N d|) ^ 2 =
      ∑ d ∈ DsetSquare N R, |pairRem B N d| := by
    apply Finset.sum_congr rfl
    intro d _
    exact Real.sq_sqrt (abs_nonneg _)
  rw [hright] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hleft (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

lemma sum_union_le_sum_add_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

lemma sum_biUnion_le_sum_nonneg {α β : Type*} [DecidableEq α] (s : Finset β) (t : β → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ b ∈ s, ∑ x ∈ t b, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hbs]
    have h1 := sum_union_le_sum_add_of_nonneg (t b) (s.biUnion t) f hf
    linarith

lemma norm_dirichletChar_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · let u : (ZMod q)ˣ := ha.unit
    have hpow : (χ a) ^ Fintype.card (ZMod q)ˣ = 1 := by
      have ha_eq : (u : ZMod q) = a := ha.unit_spec
      have hu_pow : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [← ha_eq, ← map_pow, hu_pow, map_one]
    have hnorm_pow : ‖χ a‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnorm_pow.le
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    norm_num

lemma pairRem_Bblock_le_sum_prim {N R j : ℕ} (hN_ge : 1 ≤ N) {τ ρ : ℝ} (hρ : 1 ≤ ρ)
    (hRN : (R : ℝ) < (N : ℝ) ^ τ) {d : ℕ} (hd : d ∈ DsetSquare N R) :
    |pairRem (Bblock N τ ρ j) N d| ≤
      (d.totient : ℝ)⁻¹ *
        ∑ f ∈ d.divisors.filter (2 ≤ ·),
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ := by
  have hd_mem := mem_Dset_iff.mp (Finset.mem_filter.mp hd).1
  have hd1 : 1 ≤ d := hd_mem.1
  have : NeZero d := ⟨by omega⟩
  have hcop_Nd : Nat.Coprime N d := hd_mem.2.2.2.symm
  have hunit_N : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcop_Nd
  have htot_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
  have htot0 : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
  have hsum_orth :
      (((Bblock N τ ρ j).filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card : ℂ) * (d.totient : ℂ) =
        ∑ χ : DirichletCharacter ℂ d,
          χ (N : ZMod d)⁻¹ * (∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)) *
            (∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)) := by
    have hpair : ∀ x ∈ Bblock N τ ρ j,
        (if Nat.ModEq d (x.1 * x.2) N then (d.totient : ℂ) else 0) =
          ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ ((x.1 : ZMod d) * (x.2 : ZMod d)) := by
      intro x _
      have hmod_iff : Nat.ModEq d (x.1 * x.2) N ↔ (N : ZMod d) = (x.1 : ZMod d) * (x.2 : ZMod d) := by
        rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit_N ((x.1 : ZMod d) * (x.2 : ZMod d))]
      by_cases h : Nat.ModEq d (x.1 * x.2) N
      · have h' := hmod_iff.mp h
        simp only [h, h', ite_true]
      · have h' : (N : ZMod d) ≠ (x.1 : ZMod d) * (x.2 : ZMod d) := fun eq => h (hmod_iff.mpr eq)
        simp only [h, h', ite_false]
    calc (((Bblock N τ ρ j).filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card : ℂ) * (d.totient : ℂ)
        = ∑ x ∈ Bblock N τ ρ j, if Nat.ModEq d (x.1 * x.2) N then (d.totient : ℂ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ Bblock N τ ρ j,
            ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ ((x.1 : ZMod d) * (x.2 : ZMod d)) :=
          Finset.sum_congr rfl hpair
      _ = ∑ χ : DirichletCharacter ℂ d,
            ∑ x ∈ Bblock N τ ρ j, χ (N : ZMod d)⁻¹ * χ ((x.1 : ZMod d) * (x.2 : ZMod d)) :=
          Finset.sum_comm
      _ = ∑ χ : DirichletCharacter ℂ d,
            χ (N : ZMod d)⁻¹ * (∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)) *
              (∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)) := by
          apply Finset.sum_congr rfl
          intro χ _
          unfold Bblock
          rw [Finset.sum_product (s := Iblock N τ ρ j) (t := Jblock N τ ρ j)]
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          dsimp only
          rw [map_mul]
  have hχ1 : (1 : DirichletCharacter ℂ d) (N : ZMod d)⁻¹ *
      (∑ r ∈ Iblock N τ ρ j, (1 : DirichletCharacter ℂ d) (r : ZMod d)) *
      (∑ q ∈ Jblock N τ ρ j, (1 : DirichletCharacter ℂ d) (q : ZMod d)) =
      ((Bblock N τ ρ j).card : ℂ) := by
    have hNinv : (1 : DirichletCharacter ℂ d) (N : ZMod d)⁻¹ = 1 := by
      rw [← hunit_N.unit_spec, ZMod.inv_coe_unit]
      exact MulChar.one_apply (hunit_N.unit⁻¹).isUnit
    have hI1 : (∑ r ∈ Iblock N τ ρ j, (1 : DirichletCharacter ℂ d) (r : ZMod d)) =
        ((Iblock N τ ρ j).card : ℂ) := by
      have hterm : ∀ r ∈ Iblock N τ ρ j, (1 : DirichletCharacter ℂ d) (r : ZMod d) = 1 :=
        fun r hr => MulChar.one_apply ((ZMod.isUnit_iff_coprime r d).mpr
          (coprime_Iblock_DsetSquare hN_ge hρ hRN hr hd))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hJ1 : (∑ q ∈ Jblock N τ ρ j, (1 : DirichletCharacter ℂ d) (q : ZMod d)) =
        ((Jblock N τ ρ j).card : ℂ) := by
      have hterm : ∀ q ∈ Jblock N τ ρ j, (1 : DirichletCharacter ℂ d) (q : ZMod d) = 1 :=
        fun q hq => MulChar.one_apply ((ZMod.isUnit_iff_coprime q d).mpr
          (coprime_Jblock_DsetSquare hN_ge hρ hRN hq hd))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hNinv, hI1, hJ1, one_mul]
    unfold Bblock
    rw [Finset.card_product, Nat.cast_mul]
  have hsplit_1 : (∑ χ : DirichletCharacter ℂ d,
        χ (N : ZMod d)⁻¹ * (∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)) *
          (∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d))) =
      ((Bblock N τ ρ j).card : ℂ) +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
          χ (N : ZMod d)⁻¹ * (∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)) *
            (∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)) := by
    rw [← hχ1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d))]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext χ
    simp [Finset.mem_erase, Finset.mem_filter]
  have hrem_C : ((pairRem (Bblock N τ ρ j) N d : ℝ) : ℂ) =
      (d.totient : ℂ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
          χ (N : ZMod d)⁻¹ * (∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)) *
            (∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)) := by
    unfold pairRem
    push_cast
    have hsub : (((Bblock N τ ρ j).filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card : ℂ) *
          (d.totient : ℂ) - ((Bblock N τ ρ j).card : ℂ) =
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
          χ (N : ZMod d)⁻¹ * (∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)) *
            (∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)) := by
      rw [hsum_orth, hsplit_1]; ring
    rw [← hsub]
    field_simp [htot0]
  have hnorm_rem : |pairRem (Bblock N τ ρ j) N d| ≤
      (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
          ‖∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)‖ * ‖∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)‖ := by
    have h1 : |pairRem (Bblock N τ ρ j) N d| = ‖((pairRem (Bblock N τ ρ j) N d : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hrem_C, norm_mul, norm_inv, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
            χ (N : ZMod d)⁻¹ * (∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)) *
              (∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d))‖
        ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
            ‖χ (N : ZMod d)⁻¹ * (∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)) *
              (∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d))‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
            ‖∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)‖ * ‖∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)‖ := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul, norm_mul]
          calc ‖χ (N : ZMod d)⁻¹‖ * ‖∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)‖ *
                ‖∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)‖
              ≤ 1 * ‖∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)‖ *
                  ‖∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)‖ := by
                gcongr
                exact norm_dirichletChar_le_one χ _
            _ = _ := by ring
  let g : DirichletCharacter ℂ d → ℝ := fun χ =>
    ‖∑ r ∈ Iblock N τ ρ j, χ (r : ZMod d)‖ * ‖∑ q ∈ Jblock N τ ρ j, χ (q : ZMod d)‖
  let primSet (f : ℕ) : Finset (DirichletCharacter ℂ f) :=
    (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive
  have hcov : (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1) ⊆
      (d.divisors.filter (2 ≤ ·)).biUnion (fun f =>
        if hfd : f ∣ d then (primSet f).image (DirichletCharacter.changeLevel hfd) else ∅) := by
    intro χ hχ
    have hχne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hfd : χ.conductor ∣ d := χ.conductor_dvd_level
    have hf_pos : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos hfd hd1
    have hf_ge2 : 2 ≤ χ.conductor := by
      by_contra hlt
      have hf1 : χ.conductor = 1 := by omega
      exact hχne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hf1)
    refine Finset.mem_biUnion.mpr ⟨χ.conductor,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfd, by omega⟩, hf_ge2⟩, ?_⟩
    simp only [hfd, dite_true, Finset.mem_image]
    refine ⟨χ.primitiveCharacter, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      DirichletCharacter.primitiveCharacter_isPrimitive χ⟩,
      DirichletCharacter.changeLevel_primitiveCharacter χ⟩
  have hsum_cov : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1), g χ ≤
      ∑ f ∈ d.divisors.filter (2 ≤ ·),
        ∑ ψ ∈ primSet f, ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ *
          ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ := by
    calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1), g χ
        ≤ ∑ χ ∈ (d.divisors.filter (2 ≤ ·)).biUnion (fun f =>
            if hfd : f ∣ d then (primSet f).image (DirichletCharacter.changeLevel hfd) else ∅),
            g χ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by dsimp [g]; positivity)
      _ ≤ ∑ f ∈ d.divisors.filter (2 ≤ ·),
            ∑ χ ∈ (if hfd : f ∣ d then (primSet f).image (DirichletCharacter.changeLevel hfd) else ∅),
              g χ :=
          sum_biUnion_le_sum_nonneg _ _ g (fun _ => by dsimp [g]; positivity)
      _ = ∑ f ∈ d.divisors.filter (2 ≤ ·),
            ∑ ψ ∈ primSet f, ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ *
              ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ := by
          apply Finset.sum_congr rfl
          intro f hf
          have hfd : f ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1
          simp only [hfd, dite_true]
          rw [Finset.sum_image (fun ψ₁ _ ψ₂ _ h => DirichletCharacter.changeLevel_injective hfd h)]
          apply Finset.sum_congr rfl
          intro ψ _
          dsimp [g]
          have hIr : ∑ r ∈ Iblock N τ ρ j, (DirichletCharacter.changeLevel hfd ψ) (r : ZMod d) =
              ∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f) := by
            apply Finset.sum_congr rfl
            intro r hr
            have hcop_Z : IsCoprime (r : ℤ) d := (coprime_Iblock_DsetSquare hN_ge hρ hRN hr hd).isCoprime
            simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfd hcop_Z
          have hJq : ∑ q ∈ Jblock N τ ρ j, (DirichletCharacter.changeLevel hfd ψ) (q : ZMod d) =
              ∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f) := by
            apply Finset.sum_congr rfl
            intro q hq
            have hcop_Z : IsCoprime (q : ℤ) d := (coprime_Jblock_DsetSquare hN_ge hρ hRN hq hd).isCoprime
            simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfd hcop_Z
          rw [hIr, hJq]
  exact hnorm_rem.trans (mul_le_mul_of_nonneg_left hsum_cov htot_pos.le |> fun h => by
    calc (d.totient : ℝ)⁻¹ * ∑ χ ∈ Finset.univ.filter (· ≠ 1), g χ
        ≤ (d.totient : ℝ)⁻¹ * ∑ f ∈ d.divisors.filter (2 ≤ ·), _ :=
          mul_le_mul_of_nonneg_left hsum_cov (inv_nonneg.mpr htot_pos.le))

lemma sum_DsetSquare_pairRem_le {N R j : ℕ} (hN_ge : 1 ≤ N) (_hR : 1 ≤ R)
    {τ ρ : ℝ} (hρ : 1 ≤ ρ) (hRN : (R : ℝ) < (N : ℝ) ^ τ) :
    ∑ d ∈ DsetSquare N R, |pairRem (Bblock N τ ρ j) N d| ≤
      (harmonic (R ^ 2) : ℝ) ^ 2 *
        ∑ f ∈ Finset.Icc 2 (R ^ 2), (f.totient : ℝ)⁻¹ *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ := by
  let A_prim (f : ℕ) : ℝ :=
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
      ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖
  have hA_nn : ∀ f, 0 ≤ A_prim f := fun f => Finset.sum_nonneg (fun _ _ => by positivity)
  have h1 : ∑ d ∈ DsetSquare N R, |pairRem (Bblock N τ ρ j) N d| ≤
      ∑ d ∈ DsetSquare N R, ∑ f ∈ d.divisors.filter (2 ≤ ·), (d.totient : ℝ)⁻¹ * A_prim f := by
    apply Finset.sum_le_sum
    intro d hd
    rw [← Finset.mul_sum]
    exact pairRem_Bblock_le_sum_prim hN_ge hρ hRN hd
  have h2 : (∑ d ∈ DsetSquare N R, ∑ f ∈ d.divisors.filter (2 ≤ ·), (d.totient : ℝ)⁻¹ * A_prim f) =
      ∑ f ∈ Finset.Icc 2 (R ^ 2), A_prim f *
        ∑ d ∈ (DsetSquare N R).filter (fun d => f ∣ d), (d.totient : ℝ)⁻¹ := by
    have hL : (∑ d ∈ DsetSquare N R, ∑ f ∈ d.divisors.filter (2 ≤ ·), (d.totient : ℝ)⁻¹ * A_prim f) =
        ∑ d ∈ DsetSquare N R, ∑ f ∈ Finset.Icc 2 (R ^ 2),
          if f ∣ d then (d.totient : ℝ)⁻¹ * A_prim f else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd_mem := mem_Dset_iff.mp (Finset.mem_filter.mp hd).1
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext f
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hfd, _⟩, hf2⟩
        exact ⟨⟨hf2, (Nat.le_of_dvd hd_mem.1 hfd).trans hd_mem.2.1⟩, hfd⟩
      · rintro ⟨⟨hf2, _⟩, hfd⟩
        exact ⟨⟨hfd, by have := hd_mem.1; omega⟩, hf2⟩
    rw [hL, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.mul_sum, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have h3 : ∀ f ∈ Finset.Icc 2 (R ^ 2),
      ∑ d ∈ (DsetSquare N R).filter (fun d => f ∣ d), (d.totient : ℝ)⁻¹ ≤
        (f.totient : ℝ)⁻¹ * (harmonic (R ^ 2) : ℝ) ^ 2 := by
    intro f hf
    let K_f := (Finset.Icc 1 (R ^ 2)).filter Squarefree
    have hbij : ∑ d ∈ (DsetSquare N R).filter (fun d => f ∣ d), (d.totient : ℝ)⁻¹ =
        (f.totient : ℝ)⁻¹ *
          ∑ d ∈ (DsetSquare N R).filter (fun d => f ∣ d), ((d / f).totient : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdD := (Finset.mem_filter.mp hd).1
      have hfd := (Finset.mem_filter.mp hd).2
      have hd_mem := mem_Dset_iff.mp (Finset.mem_filter.mp hdD).1
      have hdk : f * (d / f) = d := Nat.mul_div_cancel' hfd
      have hd_sq := hd_mem.2.2.1
      have hcop : Nat.Coprime f (d / f) := by
        have hsq' := hd_sq
        rw [← hdk] at hsq'
        exact Nat.coprime_of_squarefree_mul hsq'
      have htot : d.totient = f.totient * (d / f).totient := by
        conv_lhs => rw [← hdk]
        exact Nat.totient_mul hcop
      rw [htot, Nat.cast_mul, mul_inv]
    have himg : ∑ d ∈ (DsetSquare N R).filter (fun d => f ∣ d), ((d / f).totient : ℝ)⁻¹ =
        ∑ k ∈ ((DsetSquare N R).filter (fun d => f ∣ d)).image (fun d => d / f), (Nat.totient k : ℝ)⁻¹ := by
      refine (Finset.sum_image (f := fun k : ℕ => (Nat.totient k : ℝ)⁻¹) ?_).symm
      intro a ha b hb hab
      have hfa := (Finset.mem_filter.mp ha).2
      have hfb := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      rw [← Nat.mul_div_cancel' hfa, ← Nat.mul_div_cancel' hfb, hab]
    have hsubK : ((DsetSquare N R).filter (fun d => f ∣ d)).image (fun d => d / f) ⊆ K_f := by
      intro k hk
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
      have hdD := (Finset.mem_filter.mp hd).1
      have hfd := (Finset.mem_filter.mp hd).2
      have hd_mem := mem_Dset_iff.mp (Finset.mem_filter.mp hdD).1
      have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd_mem.1 hfd) (by omega),
        (Nat.div_le_self d f).trans hd_mem.2.1⟩,
        hd_mem.2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hfd)⟩
    have hsumK := sum_inv_totient_le (R ^ 2) _ hsubK
    rw [hbij, himg]
    exact mul_le_mul_of_nonneg_left hsumK (by positivity)
  calc ∑ d ∈ DsetSquare N R, |pairRem (Bblock N τ ρ j) N d|
      ≤ ∑ f ∈ Finset.Icc 2 (R ^ 2), A_prim f *
          ∑ d ∈ (DsetSquare N R).filter (fun d => f ∣ d), (d.totient : ℝ)⁻¹ := h1.trans_eq h2
    _ ≤ ∑ f ∈ Finset.Icc 2 (R ^ 2), A_prim f * ((f.totient : ℝ)⁻¹ * (harmonic (R ^ 2) : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro f hf
        exact mul_le_mul_of_nonneg_left (h3 f hf) (hA_nn f)
    _ = (harmonic (R ^ 2) : ℝ) ^ 2 * ∑ f ∈ Finset.Icc 2 (R ^ 2), (f.totient : ℝ)⁻¹ * A_prim f := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        ring

/-! ### Part E.4: Abel summation and small conductors via Siegel-Walfisz -/

lemma norm_sum_Ioc_mul_inv_log_le {L U : ℕ} (hL : 2 ≤ L) (a : ℕ → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hS : ∀ m ∈ Finset.Icc L U, ‖∑ k ∈ Finset.Ioc 0 m, a k‖ ≤ E) :
    ‖∑ m ∈ Finset.Ioc L U, a m * ((Real.log (m : ℝ) : ℝ)⁻¹ : ℂ)‖ ≤
      2 * E / Real.log ((L + 1 : ℕ) : ℝ) := by
  have hlog_pos : 0 < Real.log ((L + 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < L + 1)
  by_cases hLU : U ≤ L
  · have hemp : Finset.Ioc L U = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · have hLU_lt : L < U := Nat.lt_of_not_ge hLU
    let S : ℕ → ℂ := fun m => ∑ k ∈ Finset.Ioc 0 m, a k
    let w : ℕ → ℝ := fun m => (Real.log (m : ℝ))⁻¹
    have ha_diff : ∀ m ∈ Finset.Ioc L U, a m = S m - S (m - 1) := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hsplit : Finset.Ioc 0 m = insert m (Finset.Ioc 0 (m - 1)) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
      have hnotin : m ∉ Finset.Ioc 0 (m - 1) := by simp [Finset.mem_Ioc]
      dsimp [S]
      rw [hsplit, Finset.sum_insert hnotin]
      ring
    have hsum_eq : ∑ m ∈ Finset.Ioc L U, a m * (w m : ℂ) =
        ∑ m ∈ Finset.Ioc L U, S m * (w m : ℂ) -
          ∑ m ∈ Finset.Ioc L U, S (m - 1) * (w m : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      rw [ha_diff m hm]
      ring
    have hshift : ∑ m ∈ Finset.Ioc L U, S (m - 1) * (w m : ℂ) =
        ∑ k ∈ Finset.Ico L U, S k * (w (k + 1) : ℂ) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; have := (Finset.mem_Ioc.mp hm).1; have := (Finset.mem_Ioc.mp hm).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m₁ hm₁ m₂ hm₂ h; have := (Finset.mem_Ioc.mp hm₁).1; have := (Finset.mem_Ioc.mp hm₂).1; omega
      · intro k hk; have := (Finset.mem_Ico.mp hk).1; have := (Finset.mem_Ico.mp hk).2
        exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; have := (Finset.mem_Ioc.mp hm).1; rw [Nat.sub_add_cancel (by omega)]
    have h1 : Finset.Ioc L U = insert U (Finset.Ico (L + 1) U) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
    have h1n : U ∉ Finset.Ico (L + 1) U := by simp [Finset.mem_Ico]
    have h2 : Finset.Ico L U = insert L (Finset.Ico (L + 1) U) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2n : L ∉ Finset.Ico (L + 1) U := by simp [Finset.mem_Ico]
    have hrew : ∑ m ∈ Finset.Ioc L U, a m * (w m : ℂ) =
        (S U * (w U : ℂ) - S L * (w (L + 1) : ℂ)) +
          ∑ k ∈ Finset.Ico (L + 1) U, S k * ((w k - w (k + 1) : ℝ) : ℂ) := by
      rw [hsum_eq, hshift, h1, h2, Finset.sum_insert h1n, Finset.sum_insert h2n]
      have hsub : ∑ k ∈ Finset.Ico (L + 1) U, S k * (w k : ℂ) -
            ∑ k ∈ Finset.Ico (L + 1) U, S k * (w (k + 1) : ℂ) =
          ∑ k ∈ Finset.Ico (L + 1) U, S k * ((w k - w (k + 1) : ℝ) : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
      rw [← hsub]
      ring
    have hw_nn : ∀ m, 2 ≤ m → 0 ≤ w m := by
      intro m hm
      dsimp [w]
      have : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      positivity
    have hw_anti : ∀ k, 2 ≤ k → w (k + 1) ≤ w k := by
      intro k hk
      dsimp [w]
      have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
      have hpos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
      have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
      exact inv_anti₀ hpos hle
    have htele : ∑ k ∈ Finset.Ico (L + 1) U, (w k - w (k + 1)) = w (L + 1) - w U := by
      have heq := Finset.sum_Ico_eq_sum_range (fun k => w k - w (k + 1)) (L + 1) U
      have hsub : (∑ k ∈ Finset.range (U - (L + 1)), (w (L + 1 + k) - w (L + 1 + k + 1))) =
          w (L + 1) - w U := by
        have h := Finset.sum_range_sub' (fun k => w (L + 1 + k)) (U - (L + 1))
        simp_rw [← add_assoc] at h
        simpa [show L + 1 + (U - (L + 1)) = U by omega] using h
      simpa [add_assoc] using heq.trans hsub
    have hSU : ‖S U‖ ≤ E := hS U (Finset.mem_Icc.mpr ⟨hLU_lt.le, le_rfl⟩)
    have hSL : ‖S L‖ ≤ E := hS L (Finset.mem_Icc.mpr ⟨le_rfl, hLU_lt.le⟩)
    have hnorm_sum : ‖∑ k ∈ Finset.Ico (L + 1) U, S k * ((w k - w (k + 1) : ℝ) : ℂ)‖ ≤
        E * (w (L + 1) - w U) := by
      calc ‖∑ k ∈ Finset.Ico (L + 1) U, S k * ((w k - w (k + 1) : ℝ) : ℂ)‖
          ≤ ∑ k ∈ Finset.Ico (L + 1) U, ‖S k * ((w k - w (k + 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Ico (L + 1) U, ‖S k‖ * (w k - w (k + 1)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hkL : L + 1 ≤ k := (Finset.mem_Ico.mp hk).1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hw_anti k (by omega)))]
        _ ≤ ∑ k ∈ Finset.Ico (L + 1) U, E * (w k - w (k + 1)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 := (Finset.mem_Ico.mp hk).1
            have hk2 := (Finset.mem_Ico.mp hk).2
            have hkS := hS k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            exact mul_le_mul_of_nonneg_right hkS (sub_nonneg.mpr (hw_anti k (by omega)))
        _ = E * ∑ k ∈ Finset.Ico (L + 1) U, (w k - w (k + 1)) := (Finset.mul_sum _ _ _).symm
        _ = E * (w (L + 1) - w U) := by rw [htele]
    calc ‖∑ m ∈ Finset.Ioc L U, a m * ((Real.log (m : ℝ) : ℝ)⁻¹ : ℂ)‖
        = ‖∑ m ∈ Finset.Ioc L U, a m * (w m : ℂ)‖ := by simp only [w, Complex.ofReal_inv]
      _ = ‖(S U * (w U : ℂ) - S L * (w (L + 1) : ℂ)) +
            ∑ k ∈ Finset.Ico (L + 1) U, S k * ((w k - w (k + 1) : ℝ) : ℂ)‖ := by rw [hrew]
      _ ≤ ‖S U * (w U : ℂ) - S L * (w (L + 1) : ℂ)‖ +
            ‖∑ k ∈ Finset.Ico (L + 1) U, S k * ((w k - w (k + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖S U * (w U : ℂ)‖ + ‖S L * (w (L + 1) : ℂ)‖) + E * (w (L + 1) - w U) := by
          exact add_le_add (norm_sub_le _ _) hnorm_sum
      _ = ‖S U‖ * w U + ‖S L‖ * w (L + 1) + E * (w (L + 1) - w U) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (hw_nn U (by omega)),
            Real.norm_of_nonneg (hw_nn (L + 1) (by omega))]
      _ ≤ E * w U + E * w (L + 1) + E * (w (L + 1) - w U) := by
          gcongr
      _ = 2 * E * w (L + 1) := by ring
      _ = 2 * E / Real.log ((L + 1 : ℕ) : ℝ) := by dsimp [w]; ring

lemma Jblock_eq_filter_Ioc {N j : ℕ} {τ ρ : ℝ}
    (ha : 2 ≤ blockStart N τ ρ j) :
    Jblock N τ ρ j =
      (Finset.Ioc ⌊blockStart N τ ρ j⌋₊ ⌊(N : ℝ) / blockStart N τ ρ j⌋₊).filter Nat.Prime := by
  ext q
  simp only [Jblock, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
  have ha0 : 0 ≤ blockStart N τ ρ j := by linarith
  have hNa0 : 0 ≤ (N : ℝ) / blockStart N τ ρ j := by positivity
  constructor
  · rintro ⟨_, hq_pr, hq_lo, hq_hi⟩
    have hq_ne : (Real.log (q : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (by exact_mod_cast hq_pr.one_lt)).ne'
    exact ⟨⟨Nat.floor_lt ha0 |>.mpr hq_lo, Nat.le_floor hq_hi⟩, hq_pr⟩
  · rintro ⟨⟨hq_lo, hq_hi⟩, hq_pr⟩
    have hN0 : N ≠ 0 := by
      intro h0
      subst h0
      simp only [CharP.cast_eq_zero, zero_div, Nat.floor_zero] at hq_hi
      omega
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hq_lo' : blockStart N τ ρ j < (q : ℝ) := (Nat.floor_lt ha0).mp hq_lo
    have hq_hi' : (q : ℝ) ≤ (N : ℝ) / blockStart N τ ρ j := (Nat.le_floor_iff hNa0).mp hq_hi
    have hq_lt_N : q < N := by
      have hlt : (N : ℝ) / blockStart N τ ρ j < (N : ℝ) := div_lt_self hN_pos (by linarith)
      exact_mod_cast hq_hi'.trans_lt hlt
    exact ⟨⟨hq_pr.two_le, hq_lt_N⟩, hq_pr, hq_lo', hq_hi'⟩

lemma isPrimitive_ne_one {f : ℕ} (hf : 2 ≤ f) {ψ : DirichletCharacter ℂ f}
    (hψ : ψ.IsPrimitive) : ψ ≠ 1 := by
  have : NeZero f := ⟨by omega⟩
  intro h1
  rw [DirichletCharacter.eq_one_iff_conductor_eq_one] at h1
  have hc : ψ.conductor = f := hψ
  omega

lemma pow_log_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → (Real.log x) ^ k ≤ x ^ ε := by
  let η : ℝ := ε / (2 * (k + 1 : ℕ) : ℝ)
  have hη : 0 < η := by positivity
  let C : ℝ := η⁻¹ ^ k
  have hC : 0 ≤ C := by positivity
  let x₀ : ℝ := max 2 (C ^ (2 / ε))
  refine ⟨x₀, le_max_left _ _, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hxC : C ^ (2 / ε) ≤ x := (le_max_right _ _).trans hx
  have hlog_x : Real.log x ≤ η⁻¹ * x ^ η := by
    have hxη : 0 < x ^ η := Real.rpow_pos_of_pos hx_pos η
    have h1 := Real.log_le_sub_one_of_pos hxη
    rw [Real.log_rpow hx_pos] at h1
    have hmul : η * Real.log x ≤ x ^ η := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hη.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hmul2
  have hlog_pow : (Real.log x) ^ k ≤ C * x ^ (ε / 2) := by
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h1 : (Real.log x) ^ k ≤ (η⁻¹ * x ^ η) ^ k := pow_le_pow_left₀ hlog_nn hlog_x k
    have h2 : (η⁻¹ * x ^ η) ^ k = C * x ^ ((k : ℝ) * η) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ η) k, ← Real.rpow_mul hx_pos.le, mul_comm η (k : ℝ)]
    have hle_exp : (k : ℝ) * η ≤ ε / 2 := by
      dsimp [η]
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk_lt : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
      calc (k : ℝ) * (ε / (2 * (k + 1 : ℕ) : ℝ))
          ≤ ((k + 1 : ℕ) : ℝ) * (ε / (2 * (k + 1 : ℕ) : ℝ)) := by gcongr
        _ = ε / 2 := by field_simp [hk1.ne']
    have h3 : x ^ ((k : ℝ) * η) ≤ x ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hle_exp
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 hC)
  have hC_le : C ≤ x ^ (ε / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hxC (by positivity : 0 ≤ ε / 2)
    rwa [← Real.rpow_mul hC,
      show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at h1
  calc (Real.log x) ^ k ≤ C * x ^ (ε / 2) := hlog_pow
    _ ≤ x ^ (ε / 2) * x ^ (ε / 2) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hx_pos.le _)
    _ = x ^ ε := by rw [← Real.rpow_add hx_pos, add_halves]

lemma rpow_log_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → (Real.log x) ^ (k : ℝ) ≤ x ^ ε := by
  obtain ⟨x₀, hx₀, h⟩ := pow_log_le_rpow k hε
  exact ⟨x₀, hx₀, fun x hx => by simpa [Real.rpow_natCast] using h x hx⟩

lemma sqrt_mul_pow_log_le (k : ℕ) :
    ∃ x₀ : ℝ, 4 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → 2 * Real.sqrt x * (Real.log x) ^ k ≤ x := by
  obtain ⟨x₁, hx₁, h⟩ := pow_log_le_rpow k (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max x₁ 16, le_trans (by norm_num) (le_max_right _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have h2_le : 2 ≤ x ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) hx16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    exact h1
  calc 2 * Real.sqrt x * (Real.log x) ^ k
      ≤ 2 * Real.sqrt x * x ^ (1 / 4 : ℝ) := by gcongr; exact h x hx1
    _ = 2 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
    _ = 2 * x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    _ ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by gcongr
    _ = x := by rw [← Real.rpow_add hx_pos]; norm_num

lemma sqrt_mul_rpow_log_le (k : ℕ) :
    ∃ x₀ : ℝ, 4 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → 2 * Real.sqrt x * (Real.log x) ^ (k : ℝ) ≤ x := by
  obtain ⟨x₀, hx₀, h⟩ := sqrt_mul_pow_log_le k
  exact ⟨x₀, hx₀, fun x hx => by simpa [Real.rpow_natCast] using h x hx⟩

lemma small_conductor_Jblock_bound {τ ρ M_sw x_pt : ℝ} {N j f : ℕ}
    (hτ0 : 1 / 3 < τ) (hρ1 : 1 < ρ)
    (hx_pt : ∀ x : ℝ, x_pt ≤ x → 2 * Real.sqrt x * (Real.log x) ^ (61 : ℝ) ≤ x)
    (hN_pos : (0 : ℝ) < N) (hL_pos : 0 < Real.log (N : ℝ))
    (hL_ge2 : 2 ≤ ⌊blockStart N τ ρ j⌋₊)
    (hJ_eq : Jblock N τ ρ j =
      (Finset.Ioc ⌊blockStart N τ ρ j⌋₊ ⌊(N : ℝ) / blockStart N τ ρ j⌋₊).filter Nat.Prime)
    (hL1_log : (τ / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((⌊blockStart N τ ρ j⌋₊ + 1 : ℕ) : ℝ))
    (hm_bounds : ∀ m ∈ Finset.Icc ⌊blockStart N τ ρ j⌋₊ ⌊(N : ℝ) / blockStart N τ ρ j⌋₊,
      x_pt ≤ (m : ℝ) ∧ Real.exp 10 ≤ (m : ℝ) ∧ (m : ℝ) ≤ (N : ℝ) / blockStart N τ ρ j)
    (hm_log_lb : ∀ m ∈ Finset.Icc ⌊blockStart N τ ρ j⌋₊ ⌊(N : ℝ) / blockStart N τ ρ j⌋₊,
      (τ / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log (m : ℝ))
    (hM_sw : 0 ≤ M_sw) (hf2 : 2 ≤ f) {ψ : DirichletCharacter ℂ f} (hψ_prim : ψ.IsPrimitive)
    (hsw_m : ∀ m ∈ Finset.Icc ⌊blockStart N τ ρ j⌋₊ ⌊(N : ℝ) / blockStart N τ ρ j⌋₊,
      ‖OAI.LargePrimeGaps.primeCharacterError (m : ℝ) ψ‖ ≤
        M_sw * (m : ℝ) * (Real.log (m : ℝ)) ^ (-60 : ℝ)) :
    ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ ≤
      2 * ((M_sw + 1) * ((N : ℝ) / blockStart N τ ρ j) * (3 / τ) ^ (60 : ℝ) *
        (Real.log (N : ℝ)) ^ (-60 : ℝ)) / ((τ / 3 : ℝ) * Real.log (N : ℝ)) := by
  let a := blockStart N τ ρ j
  let L := ⌊a⌋₊
  let U := ⌊(N : ℝ) / a⌋₊
  let E_sw : ℝ := (M_sw + 1) * ((N : ℝ) / a) * (3 / τ) ^ (60 : ℝ) * (Real.log (N : ℝ)) ^ (-60 : ℝ)
  have hN_nat_pos : 0 < N := by exact_mod_cast hN_pos
  have ha_pos : 0 < a := blockStart_pos hN_nat_pos hρ1 j
  have hp60_nn : 0 ≤ (3 / τ : ℝ) ^ (60 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hL60_nn : 0 ≤ (Real.log (N : ℝ)) ^ (-60 : ℝ) := Real.rpow_nonneg hL_pos.le _
  have hE_sw_nn : 0 ≤ E_sw := by
    dsimp [E_sw]
    positivity
  have hψ_ne1 : ψ ≠ 1 := isPrimitive_ne_one hf2 hψ_prim
  let coeff : ℕ → ℂ := fun m => if m.Prime then ψ (m : ZMod f) * (Real.log (m : ℝ) : ℂ) else 0
  have hJ_sum : ∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f) =
      ∑ m ∈ Finset.Ioc L U, coeff m * ((Real.log (m : ℝ) : ℝ)⁻¹ : ℂ) := by
    rw [hJ_eq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hm_pr : m.Prime
    · have hm_gt2 : 2 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hlog_ne : (Real.log (m : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
      simp only [coeff, hm_pr, ite_true, mul_assoc]
      rw [mul_inv_cancel₀ hlog_ne, mul_one]
    · simp [coeff, hm_pr]
  have hS_bound : ∀ m ∈ Finset.Icc L U, ‖∑ k ∈ Finset.Ioc 0 m, coeff k‖ ≤ E_sw := by
    intro m hm
    obtain ⟨hm_xpt, hm_e10, hm_Na⟩ := hm_bounds m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := le_trans (Real.one_le_exp (by norm_num)) hm_e10
    have hm_pos : (0 : ℝ) < m := by linarith
    have hm_log_pos : 0 < Real.log (m : ℝ) := by
      have := hm_log_lb m hm
      have h1 : 0 < (τ / 3 : ℝ) * Real.log (N : ℝ) := by positivity
      linarith
    have hdiff : ∑ k ∈ Finset.Ioc 0 m, coeff k - OAI.LargePrimeGaps.primeCharacterPrefix (m : ℝ) ψ =
        - ∑ k ∈ (Finset.Ioc 0 m).filter (fun k => ¬ k.Prime),
            ψ (k : ZMod f) * (ArithmeticFunction.vonMangoldt k : ℂ) := by
      unfold OAI.LargePrimeGaps.primeCharacterPrefix
      have hfloor : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
      rw [hfloor, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k.Prime
      · simp [coeff, hk, ArithmeticFunction.vonMangoldt_apply_prime]
      · simp [coeff, hk]
    have : NeZero f := ⟨by omega⟩
    have hdiff_norm : ‖∑ k ∈ Finset.Ioc 0 m, coeff k -
          OAI.LargePrimeGaps.primeCharacterPrefix (m : ℝ) ψ‖ ≤
        2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := by
      rw [hdiff, norm_neg]
      calc ‖∑ k ∈ (Finset.Ioc 0 m).filter (fun k => ¬ k.Prime),
              ψ (k : ZMod f) * (ArithmeticFunction.vonMangoldt k : ℂ)‖
          ≤ ∑ k ∈ (Finset.Ioc 0 m).filter (fun k => ¬ k.Prime),
              ‖ψ (k : ZMod f) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ (Finset.Ioc 0 m).filter (fun k => ¬ k.Prime),
              ArithmeticFunction.vonMangoldt k := by
            apply Finset.sum_le_sum
            intro k _
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
              (norm_dirichletChar_le_one ψ _)
        _ = Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ) := by
            rw [Chebyshev.psi_sub_theta_eq_sum_not_prime (m : ℝ), Nat.floor_natCast]
        _ ≤ 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := Chebyshev.psi_sub_theta_le hm1
    have hsw_m' := hsw_m m hm
    have herr_eq : OAI.LargePrimeGaps.primeCharacterError (m : ℝ) ψ =
        OAI.LargePrimeGaps.primeCharacterPrefix (m : ℝ) ψ := by
      unfold OAI.LargePrimeGaps.primeCharacterError
      simp [hψ_ne1]
    rw [herr_eq] at hsw_m'
    have hpt_m : 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤
        (m : ℝ) * (Real.log (m : ℝ)) ^ (-60 : ℝ) := by
      have hlog61 : 2 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ (61 : ℝ) ≤ (m : ℝ) :=
        hx_pt (m : ℝ) hm_xpt
      rw [Real.rpow_neg hm_log_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hm_log_pos (60 : ℝ))]
      calc 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * (Real.log (m : ℝ)) ^ (60 : ℝ)
          = 2 * Real.sqrt (m : ℝ) * ((Real.log (m : ℝ)) ^ (1 : ℝ) * (Real.log (m : ℝ)) ^ (60 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 2 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ (61 : ℝ) := by
            rw [← Real.rpow_add hm_log_pos]; norm_num
        _ ≤ (m : ℝ) := hlog61
    have hS_m : ‖∑ k ∈ Finset.Ioc 0 m, coeff k‖ ≤
        (M_sw + 1) * (m : ℝ) * (Real.log (m : ℝ)) ^ (-60 : ℝ) := by
      calc ‖∑ k ∈ Finset.Ioc 0 m, coeff k‖
          ≤ ‖OAI.LargePrimeGaps.primeCharacterPrefix (m : ℝ) ψ‖ +
              ‖∑ k ∈ Finset.Ioc 0 m, coeff k - OAI.LargePrimeGaps.primeCharacterPrefix (m : ℝ) ψ‖ := by
            have h := norm_add_le (OAI.LargePrimeGaps.primeCharacterPrefix (m : ℝ) ψ)
              (∑ k ∈ Finset.Ioc 0 m, coeff k - OAI.LargePrimeGaps.primeCharacterPrefix (m : ℝ) ψ)
            simpa [add_sub_cancel] using h
        _ ≤ M_sw * (m : ℝ) * (Real.log (m : ℝ)) ^ (-60 : ℝ) +
              2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := add_le_add hsw_m' hdiff_norm
        _ ≤ M_sw * (m : ℝ) * (Real.log (m : ℝ)) ^ (-60 : ℝ) +
              (m : ℝ) * (Real.log (m : ℝ)) ^ (-60 : ℝ) := add_le_add (le_refl _) hpt_m
        _ = (M_sw + 1) * (m : ℝ) * (Real.log (m : ℝ)) ^ (-60 : ℝ) := by ring
    have hlog_inv : (Real.log (m : ℝ)) ^ (-60 : ℝ) ≤
        (3 / τ) ^ (60 : ℝ) * (Real.log (N : ℝ)) ^ (-60 : ℝ) := by
      rw [Real.rpow_neg hm_log_pos.le, Real.rpow_neg hL_pos.le]
      have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (τ / 3 : ℝ) * Real.log (N : ℝ))
        (hm_log_lb m hm) (by norm_num : (0 : ℝ) ≤ 60)
      have hinv := inv_anti₀
        (Real.rpow_pos_of_pos (by positivity : 0 < (τ / 3 : ℝ) * Real.log (N : ℝ)) (60 : ℝ)) hpow
      rw [Real.mul_rpow (by positivity) hL_pos.le] at hinv
      have hτ_eq : ((τ / 3 : ℝ) ^ (60 : ℝ))⁻¹ = (3 / τ) ^ (60 : ℝ) := by
        rw [← Real.inv_rpow (by positivity : 0 ≤ τ / 3), inv_div]
      rw [mul_inv, hτ_eq] at hinv
      exact hinv
    calc ‖∑ k ∈ Finset.Ioc 0 m, coeff k‖
        ≤ (M_sw + 1) * (m : ℝ) * (Real.log (m : ℝ)) ^ (-60 : ℝ) := hS_m
      _ ≤ (M_sw + 1) * ((N : ℝ) / a) * (Real.log (m : ℝ)) ^ (-60 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm_Na (by linarith))
            (Real.rpow_nonneg hm_log_pos.le _)
      _ ≤ (M_sw + 1) * ((N : ℝ) / a) * ((3 / τ : ℝ) ^ (60 : ℝ) * (Real.log (N : ℝ)) ^ (-60 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_inv (mul_nonneg (by linarith) (by positivity))
      _ = E_sw := by dsimp [E_sw]; ring
  rw [hJ_sum]
  have habel := norm_sum_Ioc_mul_inv_log_le hL_ge2 coeff hE_sw_nn hS_bound
  exact habel.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hL1_log)

lemma small_conductors_bound {τ ρ : ℝ} (hτ0 : 1 / 3 < τ) (hτ1 : τ < 1 / 2)
    (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2) :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∃ N_sm : ℕ, 4 ≤ N_sm ∧
      ∀ N : ℕ, N_sm ≤ N → ∀ j < numBlocks N τ ρ,
        ∑ f ∈ Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊, (f.totient : ℝ)⁻¹ *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ ≤
          C_sm * (N : ℝ) * (Real.log (N : ℝ)) ^ (-31 : ℝ) := by
  obtain ⟨M_sw, hM_sw, x₀, _, hx₀⟩ :=
    OAI.LargePrimeGaps.siegelWalfisz 60 31 (by norm_num) (by norm_num)
  obtain ⟨x_pt, _, hx_pt⟩ := sqrt_mul_rpow_log_le 61
  obtain ⟨C_sm, hC_sm_def⟩ :
      ∃ C_sm : ℝ, C_sm = 20 * (M_sw + 1) * (3 / τ) ^ (61 : ℝ) := ⟨_, rfl⟩
  have hC_sm : 0 < C_sm := by
    rw [hC_sm_def]
    have hpow : 0 < (3 / τ : ℝ) ^ (61 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  obtain ⟨T₁, hT1_def⟩ :
      ∃ T₁ : ℝ, T₁ = max (max x₀ x_pt) (max (Real.exp 10) ((4 : ℝ) ^ (1 / τ))) := ⟨_, rfl⟩
  obtain ⟨L_thr, hL_thr_def⟩ :
      ∃ L_thr : ℝ, L_thr = max 100 ((3 / τ) ^ (31 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨N_thr, hN_thr_def⟩ :
      ∃ N_thr : ℝ, N_thr = max ((2 * T₁) ^ (2 / τ)) (max (Real.exp L_thr) ((100 : ℝ) ^ (4 / τ))) :=
    ⟨_, rfl⟩
  refine ⟨C_sm, hC_sm, Nat.ceil N_thr + 4, Nat.le_add_left 4 (Nat.ceil N_thr), fun N hN j hj => ?_⟩
  have hN_ge : N_thr ≤ (N : ℝ) :=
    (Nat.le_ceil N_thr).trans (by exact_mod_cast (by omega : Nat.ceil N_thr ≤ N))
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_exp : Real.exp L_thr ≤ (N : ℝ) := by
    rw [hN_thr_def] at hN_ge
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_T1 : (2 * T₁) ^ (2 / τ) ≤ (N : ℝ) := by
    rw [hN_thr_def] at hN_ge
    exact (le_max_left _ _).trans hN_ge
  have hL_ge : L_thr ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp L_thr]
    exact Real.log_le_log (Real.exp_pos L_thr) hN_exp
  have hL_100 : (100 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [hL_thr_def] at hL_ge
    exact (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hL_tau : (3 / τ) ^ (31 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [hL_thr_def] at hL_ge
    exact (le_max_right _ _).trans hL_ge
  have hT1_pos : 0 < T₁ := by
    rw [hT1_def]
    exact lt_of_lt_of_le (Real.exp_pos 10) ((le_max_left _ _).trans (le_max_right _ _))
  have hN_tau_half : 2 * T₁ ≤ (N : ℝ) ^ (τ / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_T1 (by linarith : 0 ≤ τ / 2)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ 2 * T₁),
      show (2 / τ) * (τ / 2) = 1 by field_simp [(by linarith : τ ≠ 0)], Real.rpow_one] at h1
  let a := blockStart N τ ρ j
  have ha_ge : (N : ℝ) ^ τ ≤ a := blockStart_ge_rpow (by omega) hρ1.le j
  have ha_pos : 0 < a := blockStart_pos (by omega) hρ1 j
  have hN100 : (100 : ℝ) ≤ (N : ℝ) ^ (τ / 2) := by
    have h4 : (100 : ℝ) ^ (4 / τ) ≤ (N : ℝ) := by
      rw [hN_thr_def] at hN_ge
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge
    have h1 := Real.rpow_le_rpow (by positivity) h4 (by linarith : 0 ≤ τ / 2)
    rw [← Real.rpow_mul (by positivity),
      show (4 / τ) * (τ / 2) = 2 by field_simp [(by linarith : τ ≠ 0)]; norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    nlinarith
  have ha_ge_Nhalf : (N : ℝ) ^ (τ / 2) ≤ a := by
    have hpow : (N : ℝ) ^ (τ / 2) ≤ (N : ℝ) ^ τ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    exact hpow.trans ha_ge
  have hT_4 : (4 : ℝ) ≤ T₁ := by
    have h_1tau : 1 ≤ 1 / τ := by rw [le_div_iff₀ (by linarith)]; linarith
    have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ (1 / τ) := by
      calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (4 : ℝ) ^ (1 / τ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h_1tau
    rw [hT1_def]
    exact h4_le.trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha_ge_4 : 4 ≤ a := by linarith
  have hI_card : ((Iblock N τ ρ j).card : ℝ) ≤ 2 * a := by
    have hsub : Iblock N τ ρ j ⊆ Finset.Icc 1 ⌊2 * a⌋₊ := by
      intro r hr
      have hrf := Finset.mem_filter.mp hr
      exact Finset.mem_Icc.mpr ⟨hrf.2.1.pos, Nat.le_floor (hrf.2.2.2.le.trans (by nlinarith))⟩
    calc ((Iblock N τ ρ j).card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * a⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * a⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ 2 * a := Nat.floor_le (by positivity)
  let L := ⌊a⌋₊
  let U := ⌊(N : ℝ) / a⌋₊
  have hL_ge2 : 2 ≤ L := Nat.le_floor (by norm_num; linarith)
  have hJ_eq : Jblock N τ ρ j = (Finset.Ioc L U).filter Nat.Prime :=
    Jblock_eq_filter_Ioc (by linarith)
  have hL1_log : (τ / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ) := by
    have ha_lt_L1 : a < ((L + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one a
    have hle : (N : ℝ) ^ τ ≤ ((L + 1 : ℕ) : ℝ) := ha_ge.trans ha_lt_L1.le
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hN_pos τ) hle
    rw [Real.log_rpow hN_pos] at hlog
    have : (τ / 3 : ℝ) * Real.log (N : ℝ) ≤ τ * Real.log (N : ℝ) := by nlinarith
    exact this.trans hlog
  have hm_bounds : ∀ m ∈ Finset.Icc L U,
      T₁ ≤ (m : ℝ) ∧ (1 / 2 : ℝ) * (N : ℝ) ^ (τ / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (N : ℝ) / a := by
    intro m hm
    have hmL := (Finset.mem_Icc.mp hm).1
    have hmU := (Finset.mem_Icc.mp hm).2
    have ha_lt_L1 : a < (L : ℝ) + 1 := Nat.lt_floor_add_one a
    have h1 : (1 / 2 : ℝ) * a ≤ (L : ℝ) := by linarith
    have h2 : (m : ℝ) ≤ (N : ℝ) / a :=
      (show (m : ℝ) ≤ (U : ℝ) by exact_mod_cast hmU).trans (Nat.floor_le (by positivity))
    have hLm : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmL
    have hm_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (τ / 2) ≤ (m : ℝ) := by
      have hle : (N : ℝ) ^ (τ / 2) ≤ a := ha_ge_Nhalf
      linarith
    exact ⟨by linarith, hm_lo, h2⟩
  have hm_log_lb : ∀ m ∈ Finset.Icc L U,
      (τ / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log (m : ℝ) := by
    intro m hm
    obtain ⟨_, hm_lo, _⟩ := hm_bounds m hm
    have hlog_m : Real.log ((1 / 2 : ℝ) * (N : ℝ) ^ (τ / 2)) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hm_lo
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne',
      Real.log_rpow hN_pos] at hlog_m
    have hlog2 : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
      have h := Real.log_le_sub_one_of_pos zero_lt_two
      linarith
    have hL_tau3 : (τ / 2 - τ / 3) * Real.log (N : ℝ) ≥ 1 := by
      have : (1 / 18 : ℝ) * 100 ≤ (τ / 6) * Real.log (N : ℝ) := by nlinarith
      linarith
    linarith
  have hQ₀_le : ∀ f ∈ Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊,
      ∀ m ∈ Finset.Icc L U, (f : ℝ) ≤ (Real.log (m : ℝ)) ^ (31 : ℝ) := by
    intro f hf m hm
    have hf_le : (f : ℝ) ≤ (Real.log (N : ℝ)) ^ (30 : ℝ) :=
      (show (f : ℝ) ≤ (⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊ : ℝ) by
        exact_mod_cast (Finset.mem_Icc.mp hf).2).trans (Nat.floor_le (by positivity))
    have hm_log := hm_log_lb m hm
    have htau_ge : (τ / 3 : ℝ) ^ (31 : ℝ) * (Real.log (N : ℝ)) ^ (31 : ℝ) ≤
        (Real.log (m : ℝ)) ^ (31 : ℝ) := by
      have h1 : 0 ≤ (τ / 3 : ℝ) * Real.log (N : ℝ) := by positivity
      have h2 := Real.rpow_le_rpow h1 hm_log (by norm_num : (0 : ℝ) ≤ 31)
      rwa [Real.mul_rpow (by positivity) hL_pos.le] at h2
    have h_ratio : 1 ≤ (τ / 3 : ℝ) ^ (31 : ℝ) * Real.log (N : ℝ) := by
      have h1 : (τ / 3 : ℝ) ^ (31 : ℝ) * (3 / τ : ℝ) ^ (31 : ℝ) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show (τ / 3) * (3 / τ) = 1 by field_simp [(by linarith : τ ≠ 0)], Real.one_rpow]
      have hmul := mul_le_mul_of_nonneg_left hL_tau
        (Real.rpow_nonneg (by positivity : 0 ≤ τ / 3) (31 : ℝ))
      linarith
    calc (f : ℝ) ≤ (Real.log (N : ℝ)) ^ (30 : ℝ) := hf_le
      _ = 1 * (Real.log (N : ℝ)) ^ (30 : ℝ) := (one_mul _).symm
      _ ≤ ((τ / 3 : ℝ) ^ (31 : ℝ) * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ (30 : ℝ) := by gcongr
      _ = (τ / 3 : ℝ) ^ (31 : ℝ) * (Real.log (N : ℝ)) ^ (31 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_one_add' hL_pos.le (by norm_num : (1 : ℝ) + 30 ≠ 0)]
          norm_num
      _ ≤ (Real.log (m : ℝ)) ^ (31 : ℝ) := htau_ge
  let E_sw : ℝ := (M_sw + 1) * ((N : ℝ) / a) * (3 / τ) ^ (60 : ℝ) * (Real.log (N : ℝ)) ^ (-60 : ℝ)
  have hE_sw_nn : 0 ≤ E_sw := by
    dsimp [E_sw]
    have hp60 : 0 ≤ (3 / τ : ℝ) ^ (60 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hL60 : 0 ≤ (Real.log (N : ℝ)) ^ (-60 : ℝ) := Real.rpow_nonneg hL_pos.le _
    positivity
  have hsw_term : ∀ f ∈ Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊,
      ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ ≤
          2 * E_sw / ((τ / 3 : ℝ) * Real.log (N : ℝ)) := by
    intro f hf ψ hψ
    have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
    have hψ_prim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
    refine small_conductor_Jblock_bound hτ0 hρ1
      (fun x hx => by
        have hx' := hx_pt x hx
        rwa [show ((61 : ℕ) : ℝ) = (61 : ℝ) by norm_num] at hx')
      hN_pos hL_pos hL_ge2 hJ_eq hL1_log
      (fun m hm => ?_) hm_log_lb hM_sw.le hf2 hψ_prim (fun m hm => ?_)
    · obtain ⟨hm_T1, _, hm_Na⟩ := hm_bounds m hm
      rw [hT1_def] at hm_T1
      exact ⟨(le_max_right _ _).trans ((le_max_left _ _).trans hm_T1),
        ((le_max_left _ _).trans (le_max_right _ _)).trans hm_T1, hm_Na⟩
    · obtain ⟨hm_T1, _, _⟩ := hm_bounds m hm
      rw [hT1_def] at hm_T1
      exact hx₀ (m : ℝ) ((le_max_left _ _).trans ((le_max_left _ _).trans hm_T1))
        f (by omega) (hQ₀_le f hf m hm) ψ hψ_prim
  calc ∑ f ∈ Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊, (f.totient : ℝ)⁻¹ *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖
      ≤ ∑ f ∈ Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊, (f.totient : ℝ)⁻¹ *
          ∑ _ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ((2 * a) * (2 * E_sw / ((τ / 3 : ℝ) * Real.log (N : ℝ)))) := by
          apply Finset.sum_le_sum
          intro f hf
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro ψ hψ
          have hIr : ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ ≤ 2 * a := by
            have : NeZero f := ⟨by have := (Finset.mem_Icc.mp hf).1; omega⟩
            calc ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖
                ≤ ∑ r ∈ Iblock N τ ρ j, ‖ψ (r : ZMod f)‖ := norm_sum_le _ _
              _ ≤ ∑ _ ∈ Iblock N τ ρ j, (1 : ℝ) :=
                  Finset.sum_le_sum (fun r _ => norm_dirichletChar_le_one ψ _)
              _ = ((Iblock N τ ρ j).card : ℝ) := by simp
              _ ≤ 2 * a := hI_card
          exact mul_le_mul hIr (hsw_term f hf ψ hψ) (norm_nonneg _) (by positivity)
    _ ≤ ∑ _ ∈ Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊,
          ((2 * a) * (2 * E_sw / ((τ / 3 : ℝ) * Real.log (N : ℝ)))) := by
          apply Finset.sum_le_sum
          intro f hf
          have : NeZero f := ⟨by have := (Finset.mem_Icc.mp hf).1; omega⟩
          have hf_pos : (0 : ℝ) < f.totient := by
            exact_mod_cast Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hf).1; omega)
          have hcard_le : (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter
              DirichletCharacter.IsPrimitive).card : ℝ) ≤ (f.totient : ℝ) := by
            have hsub := Finset.card_le_card (Finset.filter_subset DirichletCharacter.IsPrimitive
              (Finset.univ : Finset (DirichletCharacter ℂ f)))
            have heq : (Finset.univ : Finset (DirichletCharacter ℂ f)).card = f.totient := by
              rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
                DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f]
            exact_mod_cast hsub.trans_eq heq
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          calc (f.totient : ℝ)⁻¹ * (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter
                DirichletCharacter.IsPrimitive).card : ℝ) *
                ((2 * a) * (2 * E_sw / ((τ / 3 : ℝ) * Real.log (N : ℝ))))
              ≤ (f.totient : ℝ)⁻¹ * (f.totient : ℝ) *
                  ((2 * a) * (2 * E_sw / ((τ / 3 : ℝ) * Real.log (N : ℝ)))) := by
                gcongr
            _ = (2 * a) * (2 * E_sw / ((τ / 3 : ℝ) * Real.log (N : ℝ))) := by
                rw [inv_mul_cancel₀ hf_pos.ne', one_mul]
    _ = ((Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊).card : ℝ) *
          ((2 * a) * (2 * E_sw / ((τ / 3 : ℝ) * Real.log (N : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (N : ℝ)) ^ (30 : ℝ) *
          ((2 * a) * (2 * E_sw / ((τ / 3 : ℝ) * Real.log (N : ℝ)))) := by
          have hcard : ((Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊).card : ℝ) ≤
              (Real.log (N : ℝ)) ^ (30 : ℝ) := by
            have h1 : (Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊).card ≤
                ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊ := by
              simp only [Nat.card_Icc]; omega
            have h1R : ((Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊).card : ℝ) ≤
                (⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊ : ℝ) := by exact_mod_cast h1
            exact h1R.trans (Nat.floor_le (by positivity))
          gcongr
    _ ≤ C_sm * (N : ℝ) * (Real.log (N : ℝ)) ^ (-31 : ℝ) := by
          have hL_pow : (Real.log (N : ℝ)) ^ (30 : ℝ) * (Real.log (N : ℝ)) ^ (-60 : ℝ) *
              (Real.log (N : ℝ))⁻¹ = (Real.log (N : ℝ)) ^ (-31 : ℝ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
            norm_num
          have heq : (Real.log (N : ℝ)) ^ (30 : ℝ) *
                ((2 * a) * (2 * E_sw / ((τ / 3 : ℝ) * Real.log (N : ℝ)))) =
              4 * (M_sw + 1) * (3 / τ) ^ (61 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-31 : ℝ) := by
            let p60 : ℝ := (3 / τ) ^ (60 : ℝ)
            have h3t : p60 * (τ / 3 : ℝ)⁻¹ = (3 / τ : ℝ) ^ (61 : ℝ) := by
              dsimp [p60]
              rw [show (τ / 3 : ℝ)⁻¹ = 3 / τ by field_simp [(by linarith : τ ≠ 0)],
                ← Real.rpow_add_one (by positivity : (3 / τ : ℝ) ≠ 0)]
              norm_num
            have hE_eq : E_sw = (M_sw + 1) * ((N : ℝ) / a) * p60 * (Real.log (N : ℝ)) ^ (-60 : ℝ) := rfl
            rw [hE_eq]
            calc (Real.log (N : ℝ)) ^ (30 : ℝ) *
                  ((2 * a) * (2 * ((M_sw + 1) * ((N : ℝ) / a) * p60 * (Real.log (N : ℝ)) ^ (-60 : ℝ)) /
                    ((τ / 3 : ℝ) * Real.log (N : ℝ))))
                = 4 * (M_sw + 1) * (p60 * (τ / 3 : ℝ)⁻¹) * (N : ℝ) * (a * a⁻¹) *
                    ((Real.log (N : ℝ)) ^ (30 : ℝ) * (Real.log (N : ℝ)) ^ (-60 : ℝ) * (Real.log (N : ℝ))⁻¹) := by
                  rw [div_eq_mul_inv, mul_inv]; ring
              _ = 4 * (M_sw + 1) * (3 / τ) ^ (61 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-31 : ℝ) := by
                  rw [h3t, mul_inv_cancel₀ ha_pos.ne', mul_one, hL_pow]
          rw [heq]
          have h4_le : 4 * (M_sw + 1) * (3 / τ) ^ (61 : ℝ) ≤ C_sm := by
            rw [hC_sm_def]
            have hp : 0 ≤ (3 / τ : ℝ) ^ (61 : ℝ) := Real.rpow_nonneg (by positivity) _
            have hm : 0 ≤ M_sw + 1 := by linarith
            exact mul_le_mul_of_nonneg_right (by linarith) hp
          gcongr

/-! ### Part E.5: Multiplicative large sieve and dyadic large-conductor bound -/

private theorem chen_units_sum (q : ℕ) [NeZero q] {M : Type*} [AddCommMonoid M]
    (g : ZMod q → M) :
    (∑ a : (ZMod q)ˣ, g (a : ZMod q)) =
      ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, g r := by
  refine Finset.sum_bij (fun (a : (ZMod q)ˣ) _ => (a : ZMod q)) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isUnit⟩
  · intro a₁ _ a₂ _ h
    exact Units.val_injective h
  · intro r hr
    have hu : IsUnit r := (Finset.mem_filter.mp hr).2
    exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
  · intro a _
    rfl

private theorem chen_orthogonality (q : ℕ) [NeZero q] (a b : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * star (χ (b : ZMod q))) =
      if a = b then (q.totient : ℂ) else 0 := by
  have hcb (χ : DirichletCharacter ℂ q) :
      star (χ (b : ZMod q)) = χ ((b : ZMod q)⁻¹) := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  have h1 : (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * star (χ (b : ZMod q))) =
      ∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) * χ (a : ZMod q) := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [hcb χ, mul_comm]
  rw [h1, DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit (a : ZMod q)]
  by_cases h : (b : ZMod q) = (a : ZMod q)
  · rw [ite_eq_left h, ite_eq_left (Units.val_inj.mp h).symm]
  · rw [ite_eq_right h, ite_eq_right (fun hab => h (by rw [hab]))]

private theorem chen_parseval_star (q : ℕ) [NeZero q] (G : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))‖ ^ 2) =
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖G a‖ ^ 2 := by
  have hv (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hex (χ : DirichletCharacter ℂ q) :
      star (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))) *
          (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))) =
        ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ,
          (star (G a) * G b) * (χ (a : ZMod q) * star (χ (b : ZMod q))) := by
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [star_mul, star_star]
    ring
  have hswap (F : (ZMod q)ˣ → (ZMod q)ˣ → DirichletCharacter ℂ q → ℂ) :
      (∑ χ : DirichletCharacter ℂ q, ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ, F a b χ) =
        ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, F a b χ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  have hmain : (∑ χ : DirichletCharacter ℂ q,
        star (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))) *
          (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q)))) =
      (q.totient : ℂ) * ∑ a : (ZMod q)ˣ, ((‖G a‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hex]
    rw [hswap]
    simp_rw [← Finset.mul_sum, chen_orthogonality q]
    have hcol (a b : (ZMod q)ˣ) :
        (star (G a) * G b) * (if a = b then (q.totient : ℂ) else 0) =
          if a = b then ((‖G a‖ ^ 2 : ℝ) : ℂ) * (q.totient : ℂ) else 0 := by
      by_cases h : a = b
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, hv]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    simp_rw [hcol]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, mul_comm]
  simp_rw [hv, ← Complex.ofReal_sum] at hmain
  exact_mod_cast hmain

private theorem chen_sum_units_eq (q : ℕ) [NeZero q] (g : ZMod q → ℂ)
    (h0 : ∀ r, ¬ IsUnit r → g r = 0) :
    (∑ a : (ZMod q)ˣ, g (a : ZMod q)) = ∑ r : ZMod q, g r := by
  rw [chen_units_sum q g, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : IsUnit r
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, h0 r h]

private theorem chen_gauss_transform (q : ℕ) [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (∑ a : (ZMod q)ˣ, (∑ n ∈ s, c n * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))) *
      star (χ (a : ZMod q))) =
      (∑ n ∈ s, c n * χ (n : ZMod q)) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  calc
    _ = ∑ a : (ZMod q)ˣ, ∑ n ∈ s,
          c n * (χ⁻¹ (a : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [MulChar.star_apply']
      ring
    _ = ∑ n ∈ s, c n * gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.mul_sum, gaussSum, ← chen_sum_units_eq q _]
      · rfl
      · intro a ha
        rw [MulChar.map_nonunit _ ha, zero_mul]
    _ = _ := by
      simp_rw [gaussSum_mulShift_of_isPrimitive _ hχ.inv, inv_inv,
        ← mul_assoc, Finset.sum_mul]

private theorem chen_sum_units_eq_sum_coprime (q : ℕ) [NeZero q]
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ a : (ZMod q)ˣ, f ((a : ZMod q).val)) =
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f a := by
  refine Finset.sum_bij (fun (a : (ZMod q)ˣ) _ => (a : ZMod q).val) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime a⟩
  · intro a _ b _ hab
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (a : ZMod q), ← ZMod.natCast_zmod_val (b : ZMod q), hab]
  · intro a ha
    obtain ⟨haq, hac⟩ := Finset.mem_filter.mp ha
    have hu := (ZMod.isUnit_iff_coprime a q).mpr hac
    exact ⟨hu.unit, Finset.mem_univ _, by
      rw [hu.unit_spec, ZMod.val_natCast_of_lt (Finset.mem_range.mp haq)]⟩
  · intro a _
    rfl

private theorem chen_stdAddChar_natCast_mul (q : ℕ) [NeZero q] (n a : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) =
      Complex.exp (((2 * Real.pi * ((n : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
        Complex.I) := by
  rw [← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe, Int.cast_natCast]
  push_cast
  congr 1
  ring

private theorem chen_primitive_sieve_weighted (q : ℕ) [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ) :
    ((q : ℝ) / (q.totient : ℝ)) *
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        DirichletCharacter.IsPrimitive, ‖∑ n ∈ s, c n * χ (n : ZMod q)‖ ^ 2) ≤
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ n ∈ s, c n *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
            Complex.I)‖ ^ 2 := by
  let t := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive
  let G (a : (ZMod q)ˣ) := ∑ n ∈ s, c n * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))
  have htot : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hterm (χ : DirichletCharacter ℂ q) (hχ : χ ∈ t) :
      ‖∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))‖ ^ 2 =
        (q : ℝ) * ‖∑ n ∈ s, c n * χ (n : ZMod q)‖ ^ 2 := by
    have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    rw [show (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))) = _ from
      chen_gauss_transform q s c hp, norm_mul, mul_pow,
      DirichletCharacter.norm_gaussSum_stdAddChar hp.inv,
      Real.sq_sqrt (Nat.cast_nonneg q), mul_comm]
  have hbound : (q : ℝ) * (∑ χ ∈ t, ‖∑ n ∈ s, c n * χ (n : ZMod q)‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖G a‖ ^ 2 := by
    rw [Finset.mul_sum, ← chen_parseval_star q G]
    calc
      _ = ∑ χ ∈ t, ‖∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))‖ ^ 2 :=
        Finset.sum_congr rfl (fun χ hχ => (hterm χ hχ).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ t) (fun _ _ _ => sq_nonneg _)
  have hadd :
      (∑ a : (ZMod q)ˣ, ‖G a‖ ^ 2) = ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ n ∈ s, c n *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
            Complex.I)‖ ^ 2 := by
    rw [← chen_sum_units_eq_sum_coprime q]
    apply Finset.sum_congr rfl
    intro a _
    simp only [← chen_stdAddChar_natCast_mul, ZMod.natCast_zmod_val, G]
  rw [← hadd, div_mul_eq_mul_div]
  exact (div_le_iff₀ htot).mpr (by simpa only [mul_comm] using hbound)

lemma mult_large_sieve (Q L : ℕ) (c : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖∑ k ∈ Finset.Ico 0 L, c k * ψ (k : ZMod q)‖ ^ 2 ≤
      (Real.pi * (L : ℝ) + (Q : ℝ) ^ 2) * ∑ k ∈ Finset.Ico 0 L, ‖c k‖ ^ 2 := by
  have h1 : ∑ q ∈ Finset.Icc 1 Q,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          ‖∑ k ∈ Finset.Ico 0 L, c k * ψ (k : ZMod q)‖ ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∑ k ∈ Finset.Ico 0 L, c k *
            Complex.exp (((2 * Real.pi * ((k : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have : NeZero q := ⟨by omega⟩
    have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hratio : 1 ≤ (q : ℝ) / (q.totient : ℝ) := (one_le_div htot_pos).mpr htot_le
    have hle := chen_primitive_sieve_weighted q (Finset.Ico 0 L) c
    have hnn : 0 ≤ ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        DirichletCharacter.IsPrimitive, ‖∑ k ∈ Finset.Ico 0 L, c k * ψ (k : ZMod q)‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            ‖∑ k ∈ Finset.Ico 0 L, c k * ψ (k : ZMod q)‖ ^ 2
        = 1 * ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            ‖∑ k ∈ Finset.Ico 0 L, c k * ψ (k : ZMod q)‖ ^ 2 := (one_mul _).symm
      _ ≤ ((q : ℝ) / (q.totient : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
              ‖∑ k ∈ Finset.Ico 0 L, c k * ψ (k : ZMod q)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hratio hnn
      _ ≤ _ := hle
  have hls := Conjectures.Goldbach.AnalyticLargeSieve 0 L Q c
  dsimp only at hls
  rw [Nat.zero_add] at hls
  exact h1.trans hls

lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt x + Real.sqrt y)]
  apply Real.sqrt_le_sqrt
  have h1 : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * (Real.sqrt x * Real.sqrt y) := by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    ring
  have h2 : 0 ≤ 2 * (Real.sqrt x * Real.sqrt y) := by positivity
  linarith

lemma large_conductors_dyadic_block {N R Q₀ L_I L_J j k : ℕ} {τ ρ : ℝ}
    (_hτ0 : 1 / 3 < τ) (hN_pos : (0 : ℝ) < N) (hL_100 : (100 : ℝ) ≤ Real.log (N : ℝ))
    (hQ₀_ge1 : 1 ≤ Q₀) (hQ₀_lb : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (30 : ℝ) ≤ (Q₀ : ℝ))
    (hR2_sqrtN : (R : ℝ) ^ 2 * Real.sqrt (N : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ))
    (ha_pos : 0 < blockStart N τ ρ j)
    (ha_ge : (N : ℝ) ^ τ ≤ blockStart N τ ρ j)
    (ha_sqrt : blockStart N τ ρ j ≤ Real.sqrt (N : ℝ))
    (hI_card : ((Iblock N τ ρ j).card : ℝ) ≤ 2 * blockStart N τ ρ j)
    (hJ_card : ((Jblock N τ ρ j).card : ℝ) ≤ (N : ℝ) / blockStart N τ ρ j)
    (hLI_le : (L_I : ℝ) ≤ 3 * blockStart N τ ρ j)
    (hLJ_le : (L_J : ℝ) ≤ 2 * ((N : ℝ) / blockStart N τ ρ j))
    (hlogR2_le : (Nat.log 2 (R ^ 2) + 1 : ℝ) ≤ 3 * Real.log (N : ℝ))
    (hN_pow10_a : (Real.log (N : ℝ)) ^ (30 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hN_pow_tau : (Real.log (N : ℝ)) ^ (30 : ℝ) ≤ (N : ℝ) ^ (τ / 2))
    (cI cJ : ℕ → ℂ)
    (hsum_cI : ∑ m ∈ Finset.Ico 0 L_I, ‖cI m‖ ^ 2 = ((Iblock N τ ρ j).card : ℝ))
    (hsum_cJ : ∑ m ∈ Finset.Ico 0 L_J, ‖cJ m‖ ^ 2 = ((Jblock N τ ρ j).card : ℝ))
    (hA_eq : ∀ f (ψ : DirichletCharacter ℂ f),
      ∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f) = ∑ m ∈ Finset.Ico 0 L_I, cI m * ψ (m : ZMod f))
    (hB_eq : ∀ f (ψ : DirichletCharacter ℂ f),
      ∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f) = ∑ m ∈ Finset.Ico 0 L_J, cJ m * ψ (m : ZMod f)) :
    ∑ f ∈ Finset.Ico (Q₀ * 2 ^ k) (min (R ^ 2 + 1) (Q₀ * 2 ^ (k + 1))), (f.totient : ℝ)⁻¹ *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ ≤
      450 * (Real.log (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  let a := blockStart N τ ρ j
  let B_dy := Finset.Ico (Q₀ * 2 ^ k) (min (R ^ 2 + 1) (Q₀ * 2 ^ (k + 1)))
  let A_prim (f : ℕ) : ℝ :=
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
      ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖
  let SA (f : ℕ) : ℝ :=
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
      ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ ^ 2
  let SB (f : ℕ) : ℝ :=
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
      ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ ^ 2
  have hA_cs : ∀ f, A_prim f ≤ Real.sqrt (SA f) * Real.sqrt (SB f) := by
    intro f
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      ((Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive)
      (fun ψ => ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖)
      (fun ψ => ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖)
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => by positivity)),
      Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsqrt
    exact hsqrt
  let F := Q₀ * 2 ^ k
  let Q_k := min (R ^ 2) (2 * F)
  have hF_pos : 1 ≤ F := Nat.mul_pos hQ₀_ge1 (pow_pos (by norm_num) k)
  have hB_sub : B_dy ⊆ Finset.Icc 1 Q_k := by
    intro f hf
    have hf1 := (Finset.mem_Ico.mp hf).1
    have hf2 := (Finset.mem_Ico.mp hf).2
    have hf_lt1 : f < R ^ 2 + 1 := lt_of_lt_of_le hf2 (min_le_left _ _)
    have hf_lt2 : f < Q₀ * 2 ^ (k + 1) := lt_of_lt_of_le hf2 (min_le_right _ _)
    have h2F : Q₀ * 2 ^ (k + 1) = 2 * F := by dsimp [F]; rw [pow_succ']; ring
    rw [h2F] at hf_lt2
    exact Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩
  have htot_dy : ∀ f ∈ B_dy,
      (f.totient : ℝ)⁻¹ ≤ (3 * Real.log (N : ℝ)) / (F : ℝ) := by
    intro f hf
    have hf1 : F ≤ f := (Finset.mem_Ico.mp hf).1
    have hfR2 : f ≤ R ^ 2 := (Finset.mem_Icc.mp (hB_sub hf)).2.trans (min_le_left _ _)
    have hf_pos : 1 ≤ f := by omega
    have hdiv := div_totient_le_log_add_one hf_pos
    have hlogf : (Nat.log 2 f + 1 : ℝ) ≤ (Nat.log 2 (R ^ 2) + 1 : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hfR2) 1
    have h1 : (f : ℝ) / (f.totient : ℝ) ≤ 3 * Real.log (N : ℝ) :=
      hdiv.trans (hlogf.trans hlogR2_le)
    calc (f.totient : ℝ)⁻¹
        = ((f : ℝ) / (f.totient : ℝ)) / (f : ℝ) := by
          have : (f : ℝ) ≠ 0 := by positivity
          field_simp [this]
      _ ≤ (3 * Real.log (N : ℝ)) / (F : ℝ) :=
          div_le_div₀ (by positivity) h1 (by positivity) (by exact_mod_cast hf1)
  have hsum_CS : ∑ f ∈ B_dy, A_prim f ≤
      Real.sqrt (∑ f ∈ B_dy, SA f) * Real.sqrt (∑ f ∈ B_dy, SB f) := by
    calc ∑ f ∈ B_dy, A_prim f
        ≤ ∑ f ∈ B_dy, Real.sqrt (SA f) * Real.sqrt (SB f) :=
          Finset.sum_le_sum (fun f _ => hA_cs f)
      _ ≤ Real.sqrt (∑ f ∈ B_dy, SA f) * Real.sqrt (∑ f ∈ B_dy, SB f) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq B_dy
            (fun f => Real.sqrt (SA f)) (fun f => Real.sqrt (SB f))
          have hsq := Real.sqrt_le_sqrt hcs
          have hSA_eq : ∑ f ∈ B_dy, (Real.sqrt (SA f)) ^ 2 = ∑ f ∈ B_dy, SA f := by
            apply Finset.sum_congr rfl; intro f _; exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          have hSB_eq : ∑ f ∈ B_dy, (Real.sqrt (SB f)) ^ 2 = ∑ f ∈ B_dy, SB f := by
            apply Finset.sum_congr rfl; intro f _; exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          rw [hSA_eq, hSB_eq, Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => by positivity)),
            Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))] at hsq
          exact hsq
  have hSA_ls : ∑ f ∈ B_dy, SA f ≤
      (Real.pi * (L_I : ℝ) + (Q_k : ℝ) ^ 2) * ((Iblock N τ ρ j).card : ℝ) := by
    have hsub_le : ∑ f ∈ B_dy, SA f ≤ ∑ f ∈ Finset.Icc 1 Q_k, SA f :=
      Finset.sum_le_sum_of_subset_of_nonneg hB_sub
        (fun f _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hls := mult_large_sieve Q_k L_I cI
    have heq : ∑ f ∈ Finset.Icc 1 Q_k, SA f =
        ∑ q ∈ Finset.Icc 1 Q_k,
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            ‖∑ m ∈ Finset.Ico 0 L_I, cI m * ψ (m : ZMod q)‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro q _; apply Finset.sum_congr rfl; intro ψ _
      rw [hA_eq q ψ]
    rw [← heq, hsum_cI] at hls
    exact hsub_le.trans hls
  have hSB_ls : ∑ f ∈ B_dy, SB f ≤
      (Real.pi * (L_J : ℝ) + (Q_k : ℝ) ^ 2) * ((Jblock N τ ρ j).card : ℝ) := by
    have hsub_le : ∑ f ∈ B_dy, SB f ≤ ∑ f ∈ Finset.Icc 1 Q_k, SB f :=
      Finset.sum_le_sum_of_subset_of_nonneg hB_sub
        (fun f _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hls := mult_large_sieve Q_k L_J cJ
    have heq : ∑ f ∈ Finset.Icc 1 Q_k, SB f =
        ∑ q ∈ Finset.Icc 1 Q_k,
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            ‖∑ m ∈ Finset.Ico 0 L_J, cJ m * ψ (m : ZMod q)‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro q _; apply Finset.sum_congr rfl; intro ψ _
      rw [hB_eq q ψ]
    rw [← heq, hsum_cJ] at hls
    exact hsub_le.trans hls
  have hSA_num : Real.sqrt (∑ f ∈ B_dy, SA f) ≤ 5 * a + 3 * (F : ℝ) * Real.sqrt a := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hQ2F : (Q_k : ℝ) ≤ 2 * (F : ℝ) := by exact_mod_cast min_le_right _ _
    have hle : ∑ f ∈ B_dy, SA f ≤ 25 * a ^ 2 + 9 * (F : ℝ) ^ 2 * a := by
      calc ∑ f ∈ B_dy, SA f
          ≤ (Real.pi * (L_I : ℝ) + (Q_k : ℝ) ^ 2) * ((Iblock N τ ρ j).card : ℝ) := hSA_ls
        _ ≤ (4 * (3 * a) + (2 * (F : ℝ)) ^ 2) * (2 * a) := by gcongr
        _ = 24 * a ^ 2 + 8 * (F : ℝ) ^ 2 * a := by ring
        _ ≤ 25 * a ^ 2 + 9 * (F : ℝ) ^ 2 * a := by
            have : 0 ≤ a ^ 2 := sq_nonneg _
            have : 0 ≤ (F : ℝ) ^ 2 * a := by positivity
            linarith
    calc Real.sqrt (∑ f ∈ B_dy, SA f)
        ≤ Real.sqrt (25 * a ^ 2 + 9 * (F : ℝ) ^ 2 * a) := Real.sqrt_le_sqrt hle
      _ ≤ Real.sqrt (25 * a ^ 2) + Real.sqrt (9 * (F : ℝ) ^ 2 * a) :=
          sqrt_add_le_add_sqrt (by positivity) (by positivity)
      _ = 5 * a + 3 * (F : ℝ) * Real.sqrt a := by
          rw [show (25 : ℝ) * a ^ 2 = (5 * a) ^ 2 by ring,
            Real.sqrt_sq (by positivity),
            show (9 : ℝ) * (F : ℝ) ^ 2 * a = (3 * (F : ℝ)) ^ 2 * a by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hSB_num : Real.sqrt (∑ f ∈ B_dy, SB f) ≤
      3 * ((N : ℝ) / a) + (Q_k : ℝ) * Real.sqrt ((N : ℝ) / a) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hle : ∑ f ∈ B_dy, SB f ≤
        9 * ((N : ℝ) / a) ^ 2 + (Q_k : ℝ) ^ 2 * ((N : ℝ) / a) := by
      calc ∑ f ∈ B_dy, SB f
          ≤ (Real.pi * (L_J : ℝ) + (Q_k : ℝ) ^ 2) * ((Jblock N τ ρ j).card : ℝ) := hSB_ls
        _ ≤ (4 * (2 * ((N : ℝ) / a)) + (Q_k : ℝ) ^ 2) * ((N : ℝ) / a) := by gcongr
        _ = 8 * ((N : ℝ) / a) ^ 2 + (Q_k : ℝ) ^ 2 * ((N : ℝ) / a) := by ring
        _ ≤ 9 * ((N : ℝ) / a) ^ 2 + (Q_k : ℝ) ^ 2 * ((N : ℝ) / a) := by
            have : 0 ≤ ((N : ℝ) / a) ^ 2 := sq_nonneg _
            linarith
    calc Real.sqrt (∑ f ∈ B_dy, SB f)
        ≤ Real.sqrt (9 * ((N : ℝ) / a) ^ 2 + (Q_k : ℝ) ^ 2 * ((N : ℝ) / a)) := Real.sqrt_le_sqrt hle
      _ ≤ Real.sqrt (9 * ((N : ℝ) / a) ^ 2) + Real.sqrt ((Q_k : ℝ) ^ 2 * ((N : ℝ) / a)) :=
          sqrt_add_le_add_sqrt (by positivity) (by positivity)
      _ = 3 * ((N : ℝ) / a) + (Q_k : ℝ) * Real.sqrt ((N : ℝ) / a) := by
          rw [show (9 : ℝ) * ((N : ℝ) / a) ^ 2 = (3 * ((N : ℝ) / a)) ^ 2 by ring,
            Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (Nat.cast_nonneg _)]
  have hprod_bound : (F : ℝ)⁻¹ * (Real.sqrt (∑ f ∈ B_dy, SA f) * Real.sqrt (∑ f ∈ B_dy, SB f)) ≤
      150 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
    have hF_ge_Q₀ : (Q₀ : ℝ) ≤ (F : ℝ) := by
      have : Q₀ ≤ Q₀ * 2 ^ k := Nat.le_mul_of_pos_right Q₀ (pow_pos (by norm_num) k)
      exact_mod_cast this
    have hQ2F : (Q_k : ℝ) ≤ 2 * (F : ℝ) := by exact_mod_cast min_le_right _ _
    have hQR2 : (Q_k : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast min_le_left _ _
    have hterm1 : (F : ℝ)⁻¹ * (5 * a) * (3 * ((N : ℝ) / a)) ≤
        30 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
      have hFinv : (F : ℝ)⁻¹ ≤ 2 * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
        rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, div_eq_mul_inv, mul_comm 2 _]
        have h1 : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (30 : ℝ) ≤ (F : ℝ) := hQ₀_lb.trans hF_ge_Q₀
        have h2 := inv_anti₀ (by positivity : 0 < (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (30 : ℝ)) h1
        linarith [show ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (30 : ℝ))⁻¹ =
          ((Real.log (N : ℝ)) ^ (30 : ℝ))⁻¹ * 2 by ring]
      calc (F : ℝ)⁻¹ * (5 * a) * (3 * ((N : ℝ) / a))
          = (F : ℝ)⁻¹ * (15 * (N : ℝ) * (a * a⁻¹)) := by ring
        _ = (F : ℝ)⁻¹ * (15 * (N : ℝ)) := by rw [mul_inv_cancel₀ ha_pos.ne', mul_one]
        _ ≤ (2 * (Real.log (N : ℝ)) ^ (-30 : ℝ)) * (15 * (N : ℝ)) := by gcongr
        _ = 30 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by ring
    have hterm2 : (F : ℝ)⁻¹ * (5 * a) * ((Q_k : ℝ) * Real.sqrt ((N : ℝ) / a)) ≤
        30 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
      have h1 : (F : ℝ)⁻¹ * (5 * a) * ((Q_k : ℝ) * Real.sqrt ((N : ℝ) / a)) ≤
          10 * (Real.sqrt (N : ℝ) * Real.sqrt a) := by
        have hsqrt_div : Real.sqrt ((N : ℝ) / a) = Real.sqrt (N : ℝ) / Real.sqrt a :=
          Real.sqrt_div hN_pos.le a
        have ha_sqrt_eq : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha_pos.le).symm
        have hstep : (F : ℝ)⁻¹ * (5 * a) * ((Q_k : ℝ) * Real.sqrt ((N : ℝ) / a)) ≤
            (F : ℝ)⁻¹ * (5 * a) * ((2 * (F : ℝ)) * Real.sqrt ((N : ℝ) / a)) := by
          have hnn : 0 ≤ (F : ℝ)⁻¹ * (5 * a) := by positivity
          have hsq : 0 ≤ Real.sqrt ((N : ℝ) / a) := Real.sqrt_nonneg _
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ2F hsq) hnn
        have heq_f : (F : ℝ)⁻¹ * (5 * a) * ((2 * (F : ℝ)) * Real.sqrt ((N : ℝ) / a)) =
            10 * (Real.sqrt (N : ℝ) * Real.sqrt a) := by
          have hF0 : (F : ℝ) ≠ 0 := by positivity
          have hsa0 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
          calc (F : ℝ)⁻¹ * (5 * a) * ((2 * (F : ℝ)) * Real.sqrt ((N : ℝ) / a))
              = 10 * ((F : ℝ)⁻¹ * (F : ℝ)) * Real.sqrt (N : ℝ) * (a / Real.sqrt a) := by
                rw [hsqrt_div]; ring
            _ = 10 * 1 * Real.sqrt (N : ℝ) * ((Real.sqrt a * Real.sqrt a) / Real.sqrt a) := by
                rw [inv_mul_cancel₀ hF0, ← ha_sqrt_eq]
            _ = 10 * (Real.sqrt (N : ℝ) * Real.sqrt a) := by
                rw [mul_div_cancel_right₀ _ hsa0]; ring
        exact hstep.trans_eq heq_f
      have h2 : Real.sqrt (N : ℝ) * Real.sqrt a ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
        have h1 : Real.sqrt a ≤ Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_le_sqrt ha_sqrt
        have h2' : Real.sqrt (Real.sqrt (N : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
        rw [h2'] at h1
        rw [Real.sqrt_eq_rpow]
        have hadd34 : (1 / 2 : ℝ) + (1 / 4 : ℝ) = 3 / 4 := by norm_num
        calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt a
            ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by gcongr
          _ = (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hN_pos, hadd34]
      have h3 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
        rw [Real.rpow_neg hL_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
        have hmul : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
        nlinarith [mul_le_mul_of_nonneg_left hN_pow10_a (Real.rpow_nonneg hN_pos.le (3 / 4 : ℝ))]
      have hnn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by positivity
      linarith
    have hterm3 : (F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * (3 * ((N : ℝ) / a)) ≤
        30 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
      have ha_eq : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha_pos.le).symm
      have heq : (F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * (3 * ((N : ℝ) / a)) =
          9 * ((N : ℝ) / Real.sqrt a) := by
        have hF0 : (F : ℝ) ≠ 0 := by positivity
        have hsa0 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        calc (F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * (3 * ((N : ℝ) / a))
            = 9 * ((F : ℝ)⁻¹ * (F : ℝ)) * ((N : ℝ) * (Real.sqrt a / a)) := by ring
          _ = 9 * 1 * ((N : ℝ) * (Real.sqrt a / (Real.sqrt a * Real.sqrt a))) := by
              rw [inv_mul_cancel₀ hF0, ← ha_eq]
          _ = 9 * ((N : ℝ) / Real.sqrt a) := by
              rw [div_mul_eq_div_div, div_self hsa0, one_div]; ring
      have hdiv : (N : ℝ) / Real.sqrt a ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
        have hsqrt_a : (N : ℝ) ^ (τ / 2) ≤ Real.sqrt a := by
          rw [Real.sqrt_eq_rpow]
          have h1 : (N : ℝ) ^ (τ / 2) = ((N : ℝ) ^ τ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
          rw [h1]
          exact Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) ha_ge (by norm_num)
        have hlog_inv : (Real.log (N : ℝ)) ^ (30 : ℝ) ≤ Real.sqrt a := hN_pow_tau.trans hsqrt_a
        rw [Real.rpow_neg hL_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hL_pos _), div_mul_eq_mul_div,
          div_le_iff₀ (Real.sqrt_pos.mpr ha_pos)]
        exact mul_le_mul_of_nonneg_left hlog_inv hN_pos.le
      calc (F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * (3 * ((N : ℝ) / a))
          = 9 * ((N : ℝ) / Real.sqrt a) := heq
        _ ≤ 9 * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ)) := by gcongr
        _ ≤ 30 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
            have : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by positivity
            linarith
    have hterm4 : (F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * ((Q_k : ℝ) * Real.sqrt ((N : ℝ) / a)) ≤
        30 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
      have hsqrt_eq : Real.sqrt a * Real.sqrt ((N : ℝ) / a) = Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_mul ha_pos.le, mul_div_cancel₀ _ ha_pos.ne']
      have heq : (F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * ((Q_k : ℝ) * Real.sqrt ((N : ℝ) / a)) =
          3 * ((Q_k : ℝ) * Real.sqrt (N : ℝ)) := by
        have hF0 : (F : ℝ) ≠ 0 := by positivity
        calc (F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * ((Q_k : ℝ) * Real.sqrt ((N : ℝ) / a))
            = ((F : ℝ)⁻¹ * (F : ℝ)) * (3 * (Q_k : ℝ) * (Real.sqrt a * Real.sqrt ((N : ℝ) / a))) := by ring
          _ = 1 * (3 * ((Q_k : ℝ) * Real.sqrt (N : ℝ))) := by
              rw [inv_mul_cancel₀ hF0, hsqrt_eq]; ring
          _ = 3 * ((Q_k : ℝ) * Real.sqrt (N : ℝ)) := one_mul _
      have hQ_sqrt : (Q_k : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ) :=
        (mul_le_mul_of_nonneg_right hQR2 (Real.sqrt_nonneg _)).trans hR2_sqrtN
      have h32_30 : (Real.log (N : ℝ)) ^ (-32 : ℝ) ≤ (Real.log (N : ℝ)) ^ (-30 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc (F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * ((Q_k : ℝ) * Real.sqrt ((N : ℝ) / a))
          = 3 * ((Q_k : ℝ) * Real.sqrt (N : ℝ)) := heq
        _ ≤ 3 * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ)) := by gcongr
        _ ≤ 3 * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ)) := by gcongr
        _ ≤ 30 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
            have : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by positivity
            linarith
    calc (F : ℝ)⁻¹ * (Real.sqrt (∑ f ∈ B_dy, SA f) * Real.sqrt (∑ f ∈ B_dy, SB f))
        ≤ (F : ℝ)⁻¹ * ((5 * a + 3 * (F : ℝ) * Real.sqrt a) *
            (3 * ((N : ℝ) / a) + (Q_k : ℝ) * Real.sqrt ((N : ℝ) / a))) := by
          gcongr
      _ = ((F : ℝ)⁻¹ * (5 * a) * (3 * ((N : ℝ) / a))) +
          ((F : ℝ)⁻¹ * (5 * a) * ((Q_k : ℝ) * Real.sqrt ((N : ℝ) / a))) +
          ((F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * (3 * ((N : ℝ) / a))) +
          ((F : ℝ)⁻¹ * (3 * (F : ℝ) * Real.sqrt a) * ((Q_k : ℝ) * Real.sqrt ((N : ℝ) / a))) := by ring
      _ ≤ 150 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
          have hnn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by positivity
          linarith
  calc ∑ f ∈ B_dy, (f.totient : ℝ)⁻¹ * A_prim f
      ≤ ∑ f ∈ B_dy, ((3 * Real.log (N : ℝ)) / (F : ℝ)) * A_prim f := by
        apply Finset.sum_le_sum
        intro f hf
        exact mul_le_mul_of_nonneg_right (htot_dy f hf) (Finset.sum_nonneg (fun _ _ => by positivity))
    _ = (3 * Real.log (N : ℝ)) * ((F : ℝ)⁻¹ * ∑ f ∈ B_dy, A_prim f) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (3 * Real.log (N : ℝ)) *
          ((F : ℝ)⁻¹ * (Real.sqrt (∑ f ∈ B_dy, SA f) * Real.sqrt (∑ f ∈ B_dy, SB f))) := by
        gcongr
    _ ≤ (3 * Real.log (N : ℝ)) * (150 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ)) := by gcongr
    _ = 450 * (Real.log (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by ring

lemma large_conductors_bound {τ ρ : ℝ} (hτ0 : 1 / 3 < τ) (hτ1 : τ < 1 / 2)
    (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2) :
    ∃ C_lg : ℝ, 0 < C_lg ∧ ∃ N_lg : ℕ, 4 ≤ N_lg ∧
      ∀ N : ℕ, N_lg ≤ N → ∀ j < numBlocks N τ ρ,
        ∑ f ∈ Finset.Ioc ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊ ((Rlevel N) ^ 2), (f.totient : ℝ)⁻¹ *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ ≤
          C_lg * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ) := by
  obtain ⟨x_log30, _, hx_log30⟩ := rpow_log_le_rpow 30 (by norm_num : (0 : ℝ) < 1 / 6)
  let C_lg : ℝ := 1500
  have hC_lg : 0 < C_lg := by norm_num
  let N_thr : ℝ := max (Real.exp 100) x_log30
  refine ⟨C_lg, hC_lg, Nat.ceil N_thr + 4, by omega, fun N hN j hj => ?_⟩
  have hN_ge : N_thr ≤ (N : ℝ) :=
    (Nat.le_ceil N_thr).trans (by exact_mod_cast (by omega : Nat.ceil N_thr ≤ N))
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_exp : Real.exp 100 ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
  have hN_x30 : x_log30 ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
  have hL_100 : (100 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 100]
    exact Real.log_le_log (Real.exp_pos 100) hN_exp
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  let Q₀ := ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊
  let R := Rlevel N
  have hQ₀_ge1 : 1 ≤ Q₀ := by
    apply Nat.le_floor
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hQ₀_lb : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (30 : ℝ) ≤ (Q₀ : ℝ) := by
    have h1 : (Real.log (N : ℝ)) ^ (30 : ℝ) < (Q₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (30 : ℝ) := by
      have hpow : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (30 : ℝ) := by
        calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log (N : ℝ)) ^ (30 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    linarith
  have hR_le : (R : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ) :=
    Nat.floor_le (by positivity)
  have hR2_le : (R : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ) := by
    calc (R : ℝ) ^ 2
        ≤ ((N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2
      _ = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * ((Real.log (N : ℝ)) ^ (-16 : ℝ)) ^ 2 := by ring
      _ = Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
            ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ _), ← Real.rpow_mul hL_pos.le]
          norm_num
  have hR2_sqrtN : (R : ℝ) ^ 2 * Real.sqrt (N : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ) := by
    calc (R : ℝ) ^ 2 * Real.sqrt (N : ℝ)
        ≤ (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ)) * Real.sqrt (N : ℝ) := by gcongr
      _ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (Real.log (N : ℝ)) ^ (-32 : ℝ) := by ring
      _ = (N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
  by_cases hQR : R ^ 2 ≤ Q₀
  · have hemp : Finset.Ioc Q₀ (R ^ 2) = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hQ_lt_R2 : Q₀ < R ^ 2 := Nat.lt_of_not_ge hQR
    have hR2_ge1 : 1 ≤ R ^ 2 := by omega
    let a := blockStart N τ ρ j
    have ha_pos : 0 < a := blockStart_pos (by omega) hρ1 j
    have ha_ge : (N : ℝ) ^ τ ≤ a := blockStart_ge_rpow (by omega) hρ1.le j
    have ha_sqrt : a ≤ Real.sqrt (N : ℝ) := blockStart_lt_sqrt_of_lt hN2 hτ1 hρ1 hj
    have ha_N34 : (N : ℝ) * Real.sqrt a ≥ (N : ℝ) * (N : ℝ) ^ (τ / 2) := by
      have hsqrt_a : (N : ℝ) ^ (τ / 2) ≤ Real.sqrt a := by
        have h1 : ((N : ℝ) ^ τ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (τ / 2) := by
          rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
        rw [Real.sqrt_eq_rpow, ← h1]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) ha_ge (by norm_num)
      gcongr
    have hI_card : ((Iblock N τ ρ j).card : ℝ) ≤ 2 * a := by
      have hsub : Iblock N τ ρ j ⊆ Finset.Icc 1 ⌊2 * a⌋₊ := by
        intro r hr
        have hrf := Finset.mem_filter.mp hr
        exact Finset.mem_Icc.mpr ⟨hrf.2.1.pos, Nat.le_floor (hrf.2.2.2.le.trans (by nlinarith))⟩
      calc ((Iblock N τ ρ j).card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * a⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = (⌊2 * a⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ 2 * a := Nat.floor_le (by positivity)
    have hJ_card : ((Jblock N τ ρ j).card : ℝ) ≤ (N : ℝ) / a := by
      have hsub : Jblock N τ ρ j ⊆ Finset.Icc 1 ⌊(N : ℝ) / a⌋₊ := by
        intro q hq
        have hqf := Finset.mem_filter.mp hq
        exact Finset.mem_Icc.mpr ⟨hqf.2.1.pos, Nat.le_floor hqf.2.2.2⟩
      calc ((Jblock N τ ρ j).card : ℝ) ≤ ((Finset.Icc 1 ⌊(N : ℝ) / a⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = (⌊(N : ℝ) / a⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ (N : ℝ) / a := Nat.floor_le (by positivity)
    let L_I := ⌊2 * a⌋₊ + 1
    let L_J := ⌊(N : ℝ) / a⌋₊ + 1
    have ha_ge1 : 1 ≤ a := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ τ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      linarith
    have hNa_ge1 : 1 ≤ (N : ℝ) / a := by
      rw [le_div_iff₀ ha_pos]
      calc 1 * a = a := one_mul a
        _ ≤ Real.sqrt (N : ℝ) := ha_sqrt
        _ ≤ (N : ℝ) := sqrt_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ N))
    have hLI_le : (L_I : ℝ) ≤ 3 * a := by
      have h1 : (⌊2 * a⌋₊ : ℝ) ≤ 2 * a := Nat.floor_le (by positivity)
      dsimp [L_I]; push_cast; linarith
    have hLJ_le : (L_J : ℝ) ≤ 2 * ((N : ℝ) / a) := by
      have h1 : (⌊(N : ℝ) / a⌋₊ : ℝ) ≤ (N : ℝ) / a := Nat.floor_le (by positivity)
      dsimp [L_J]; push_cast; linarith
    have hI_sub : ∀ r ∈ Iblock N τ ρ j, r ∈ Finset.Ico 0 L_I := by
      intro r hr
      have hrf := Finset.mem_filter.mp hr
      have hr_le : (r : ℝ) ≤ 2 * a := hrf.2.2.2.le.trans (by nlinarith)
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le (Nat.le_floor hr_le)⟩
    have hJ_sub : ∀ q ∈ Jblock N τ ρ j, q ∈ Finset.Ico 0 L_J := by
      intro q hq
      have hqf := Finset.mem_filter.mp hq
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le (Nat.le_floor hqf.2.2.2)⟩
    let cI : ℕ → ℂ := fun k => if k ∈ Iblock N τ ρ j then 1 else 0
    let cJ : ℕ → ℂ := fun k => if k ∈ Jblock N τ ρ j then 1 else 0
    have hsum_cI : ∑ k ∈ Finset.Ico 0 L_I, ‖cI k‖ ^ 2 = ((Iblock N τ ρ j).card : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico 0 L_I, ‖cI k‖ ^ 2 = if k ∈ Iblock N τ ρ j then 1 else 0 := by
        intro k _; dsimp [cI]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.Ico 0 L_I).filter (fun k => k ∈ Iblock N τ ρ j) = Iblock N τ ρ j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨fun h => h.2, fun hk => ⟨Finset.mem_Ico.mp (hI_sub k hk), hk⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_cJ : ∑ k ∈ Finset.Ico 0 L_J, ‖cJ k‖ ^ 2 = ((Jblock N τ ρ j).card : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico 0 L_J, ‖cJ k‖ ^ 2 = if k ∈ Jblock N τ ρ j then 1 else 0 := by
        intro k _; dsimp [cJ]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.Ico 0 L_J).filter (fun k => k ∈ Jblock N τ ρ j) = Jblock N τ ρ j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨fun h => h.2, fun hk => ⟨Finset.mem_Ico.mp (hJ_sub k hk), hk⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hA_eq : ∀ f (ψ : DirichletCharacter ℂ f),
        ∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f) = ∑ k ∈ Finset.Ico 0 L_I, cI k * ψ (k : ZMod f) := by
      intro f ψ
      have hfilt : (Finset.Ico 0 L_I).filter (fun k => k ∈ Iblock N τ ρ j) = Iblock N τ ρ j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨fun h => h.2, fun hk => ⟨Finset.mem_Ico.mp (hI_sub k hk), hk⟩⟩
      have hterm : ∀ k ∈ Finset.Ico 0 L_I, cI k * ψ (k : ZMod f) =
          if k ∈ Iblock N τ ρ j then ψ (k : ZMod f) else 0 := by
        intro k _; dsimp [cI]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt]
    have hB_eq : ∀ f (ψ : DirichletCharacter ℂ f),
        ∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f) = ∑ k ∈ Finset.Ico 0 L_J, cJ k * ψ (k : ZMod f) := by
      intro f ψ
      have hfilt : (Finset.Ico 0 L_J).filter (fun k => k ∈ Jblock N τ ρ j) = Jblock N τ ρ j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨fun h => h.2, fun hk => ⟨Finset.mem_Ico.mp (hJ_sub k hk), hk⟩⟩
      have hterm : ∀ k ∈ Finset.Ico 0 L_J, cJ k * ψ (k : ZMod f) =
          if k ∈ Jblock N τ ρ j then ψ (k : ZMod f) else 0 := by
        intro k _; dsimp [cJ]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt]
    let A_prim (f : ℕ) : ℝ :=
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖
    let SA (f : ℕ) : ℝ :=
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ ^ 2
    let SB (f : ℕ) : ℝ :=
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ ^ 2
    have hA_cs : ∀ f, A_prim f ≤ Real.sqrt (SA f) * Real.sqrt (SB f) := by
      intro f
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        ((Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive)
        (fun ψ => ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖)
        (fun ψ => ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖)
      have hsqrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => by positivity)),
        Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsqrt
      exact hsqrt
    let K := Nat.log 2 (R ^ 2) + 1
    let B_dy (k : ℕ) : Finset ℕ :=
      Finset.Ico (Q₀ * 2 ^ k) (min (R ^ 2 + 1) (Q₀ * 2 ^ (k + 1)))
    have hcov_dy : Finset.Ioc Q₀ (R ^ 2) ⊆ (Finset.range K).biUnion B_dy := by
      intro f hf
      have hf_lo : Q₀ < f := (Finset.mem_Ioc.mp hf).1
      have hf_hi : f ≤ R ^ 2 := (Finset.mem_Ioc.mp hf).2
      have hfq_pos : 1 ≤ f / Q₀ := Nat.div_pos hf_lo.le hQ₀_ge1
      let k := Nat.log 2 (f / Q₀)
      have hk_le : k ≤ Nat.log 2 (R ^ 2) := Nat.log_mono_right (Nat.div_le_self f Q₀ |>.trans hf_hi)
      have hpow_le : 2 ^ k ≤ f / Q₀ := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : f / Q₀ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (f / Q₀)
      have hlo_k : Q₀ * 2 ^ k ≤ f :=
        (Nat.mul_le_mul_left Q₀ hpow_le).trans (Nat.mul_div_le f Q₀)
      have hhi_k : f < Q₀ * 2 ^ (k + 1) := by
        have h1 : f < Q₀ * (f / Q₀) + Q₀ := by
          linarith [Nat.lt_div_mul_add hQ₀_ge1 (a := f), Nat.mul_comm (f / Q₀) Q₀]
        have h2 : f / Q₀ + 1 ≤ 2 ^ (k + 1) := hlt_pow
        nlinarith [Nat.mul_le_mul_left Q₀ h2]
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
        Finset.mem_Ico.mpr ⟨hlo_k, lt_min (by omega) hhi_k⟩⟩
    have hN_pow16 : (Real.log (N : ℝ)) ^ (30 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
      hx_log30 (N : ℝ) hN_x30
    have hN_pow10_a : (Real.log (N : ℝ)) ^ (30 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      hN_pow16.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
    have hN_pow_tau : (Real.log (N : ℝ)) ^ (30 : ℝ) ≤ (N : ℝ) ^ (τ / 2) :=
      hN_pow16.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith))
    have hlogR2_le : (Nat.log 2 (R ^ 2) + 1 : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (R ^ 2)) ≤ (R : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hR2_N : (R : ℝ) ^ 2 ≤ (N : ℝ) := by
        have h1 : (Real.log (N : ℝ)) ^ (-32 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hL_pos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
        have hsqrt_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
          sqrt_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ N))
        calc (R : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ) := hR2_le
          _ ≤ Real.sqrt (N : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ ≤ (N : ℝ) := by linarith
      have hlog_pow : ((Nat.log 2 (R ^ 2) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        have := Real.log_le_log (by positivity) (hpow.trans hR2_N)
        rwa [Real.log_pow] at this
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hnat : ((Nat.log 2 (R ^ 2) : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (Nat.log 2 (R ^ 2)))
        linarith
      linarith
    have hblock_dy : ∀ k ∈ Finset.range K,
        ∑ f ∈ B_dy k, (f.totient : ℝ)⁻¹ * A_prim f ≤
          450 * (Real.log (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ) := by
      intro k _
      exact large_conductors_dyadic_block hτ0 hN_pos hL_100 hQ₀_ge1 hQ₀_lb hR2_sqrtN ha_pos
        ha_ge ha_sqrt hI_card hJ_card hLI_le hLJ_le hlogR2_le hN_pow10_a hN_pow_tau
        cI cJ hsum_cI hsum_cJ hA_eq hB_eq
    have hK_le : (K : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      dsimp [K]; push_cast; exact hlogR2_le
    calc ∑ f ∈ Finset.Ioc Q₀ (R ^ 2), (f.totient : ℝ)⁻¹ * A_prim f
        ≤ ∑ f ∈ (Finset.range K).biUnion B_dy, (f.totient : ℝ)⁻¹ * A_prim f := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hcov_dy
          intro f _ _; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
      _ ≤ ∑ k ∈ Finset.range K, ∑ f ∈ B_dy k, (f.totient : ℝ)⁻¹ * A_prim f :=
          sum_biUnion_le_sum_nonneg _ _ _
            (fun f => mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity)))
      _ ≤ ∑ _ ∈ Finset.range K, (450 * (Real.log (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ)) :=
          Finset.sum_le_sum hblock_dy
      _ = (K : ℝ) * (450 * (Real.log (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      _ ≤ (3 * Real.log (N : ℝ)) * (450 * (Real.log (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ)) := by
          gcongr
      _ = 1350 * (N : ℝ) * ((Real.log (N : ℝ)) ^ (2 : ℝ) * (Real.log (N : ℝ)) ^ (-30 : ℝ)) := by
          rw [Real.rpow_two]; ring
      _ = 1350 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ) := by
          rw [← Real.rpow_add hL_pos]; norm_num
      _ ≤ C_lg * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ) := by
          dsimp [C_lg]; gcongr; norm_num

/-! ### Part E.6: Total remainder bound -/

lemma total_rem_bound {τ ρ : ℝ} (hτ0 : 1 / 3 < τ) (hτ1 : τ < 1 / 2)
    (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2) :
    ∃ C_rem : ℝ, 0 < C_rem ∧ ∃ N_rem : ℕ, 4 ≤ N_rem ∧
      ∀ N : ℕ, N_rem ≤ N → Even N →
        ∑ j ∈ Finset.range (numBlocks N τ ρ),
          ∑ d ∈ DsetSquare N (Rlevel N), (3 : ℝ) ^ d.primeFactors.card *
            |pairRem (Bblock N τ ρ j) N d| ≤
          C_rem * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨C_sm, hC_sm, N_sm, _, hsm⟩ := small_conductors_bound hτ0 hτ1 hρ1 hρ2
  obtain ⟨C_lg, hC_lg, N_lg, _, hlg⟩ := large_conductors_bound hτ0 hτ1 hρ1 hρ2
  obtain ⟨x_log16, _, hx_log16⟩ := rpow_log_le_rpow 16 (by norm_num : (0 : ℝ) < 1 / 4)
  let C_tot := C_sm + C_lg
  have hC_tot : 0 < C_tot := add_pos hC_sm hC_lg
  let C_sq := Real.sqrt (2 ^ 20 * C_tot) * (1 / Real.log ρ + 1) + 1
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ1
  have hC_sq : 0 < C_sq := by positivity
  refine ⟨C_sq, hC_sq, max (max N_sm N_lg) (Nat.ceil (max (Real.exp 100) x_log16) + 10),
    by omega, fun N hN hNeven => ?_⟩
  have hN_sm : N_sm ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_lg : N_lg ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN_big : max (Real.exp 100) x_log16 ≤ (N : ℝ) := by
    have h1 : Nat.ceil (max (Real.exp 100) x_log16) + 10 ≤ N :=
      (le_max_right _ _).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ N))
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_exp : Real.exp 100 ≤ (N : ℝ) := (le_max_left _ _).trans hN_big
  have hN_x16 : x_log16 ≤ (N : ℝ) := (le_max_right _ _).trans hN_big
  have hL_100 : (100 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 100]
    exact Real.log_le_log (Real.exp_pos 100) hN_exp
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_ge_1 : 1 ≤ Real.log (N : ℝ) := by linarith
  let R := Rlevel N
  have hR_le : (R : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ) :=
    Nat.floor_le (by positivity)
  have hR_ge1 : 1 ≤ R := by
    have hpow_le : (Real.log (N : ℝ)) ^ (16 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      hx_log16 (N : ℝ) hN_x16
    apply Nat.le_floor
    rw [Nat.cast_one, Real.rpow_neg hL_pos.le, ← div_eq_mul_inv,
      one_le_div (Real.rpow_pos_of_pos hL_pos _)]
    exact hpow_le
  have hlog_inv16_le1 : (Real.log (N : ℝ)) ^ (-16 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hL_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_ge_1 (by norm_num))
  have hR_lt_Ntau : (R : ℝ) < (N : ℝ) ^ τ := by
    have h14 : (N : ℝ) ^ (1 / 4 : ℝ) < (N : ℝ) ^ τ :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) (by linarith)
    calc (R : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ) := hR_le
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog_inv16_le1 (by positivity)
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := mul_one _
      _ < (N : ℝ) ^ τ := h14
  have hR2_le_sqrt : (R : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    have h32_le1 : (Real.log (N : ℝ)) ^ (-32 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hL_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_ge_1 (by norm_num))
    calc (R : ℝ) ^ 2
        ≤ ((N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2
      _ = Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (-32 : ℝ) := by
          rw [Real.sqrt_eq_rpow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
            ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ _), ← Real.rpow_mul hL_pos.le]
          norm_num
      _ ≤ Real.sqrt (N : ℝ) * 1 := mul_le_mul_of_nonneg_left h32_le1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (N : ℝ) := mul_one _
  have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
  have hR2_le_N : (R : ℝ) ^ 2 ≤ (N : ℝ) := by
    have hsqrt_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
      sqrt_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ N))
    exact hR2_le_sqrt.trans hsqrt_N
  have hharm_le : (harmonic (R ^ 2) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 := harmonic_le_log_add_one hR2_ge1
    have h2 : Real.log ((R ^ 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast hR2_ge1)
      simpa only [Nat.cast_pow] using hR2_le_N
    linarith
  have hterm_j : ∀ j ∈ Finset.range (numBlocks N τ ρ),
      ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d| ≤
        Real.sqrt (2 ^ 20 * C_tot) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-5 : ℝ) := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    have hcs := selberg_rem_cs hNeven hN2 hR_ge1 hR2_le_sqrt hτ1 hρ1 hρ2 hR_lt_Ntau hj_lt
    have hsum_rem := sum_DsetSquare_pairRem_le (by omega) hR_ge1 hρ1.le hR_lt_Ntau (j := j)
    let Q₀ := ⌊(Real.log (N : ℝ)) ^ (30 : ℝ)⌋₊
    have hIcc_split : Finset.Icc 2 (R ^ 2) ⊆ Finset.Icc 2 Q₀ ∪ Finset.Ioc Q₀ (R ^ 2) := by
      intro f hf
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at hf ⊢
      omega
    have hsm_j := hsm N hN_sm j hj_lt
    have hlg_j := hlg N hN_lg j hj_lt
    have h31_28 : (Real.log (N : ℝ)) ^ (-31 : ℝ) ≤ (Real.log (N : ℝ)) ^ (-28 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge_1 (by norm_num)
    have hprim_sum : ∑ f ∈ Finset.Icc 2 (R ^ 2), (f.totient : ℝ)⁻¹ *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖ ≤
          C_tot * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ) := by
      let term : ℕ → ℝ := fun f => (f.totient : ℝ)⁻¹ *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ r ∈ Iblock N τ ρ j, ψ (r : ZMod f)‖ * ‖∑ q ∈ Jblock N τ ρ j, ψ (q : ZMod f)‖
      have hterm_nn : ∀ f, 0 ≤ term f := fun f =>
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
      change ∑ f ∈ Finset.Icc 2 (R ^ 2), term f ≤ _
      calc ∑ f ∈ Finset.Icc 2 (R ^ 2), term f
          ≤ ∑ f ∈ Finset.Icc 2 Q₀ ∪ Finset.Ioc Q₀ (R ^ 2), term f :=
            Finset.sum_le_sum_of_subset_of_nonneg hIcc_split (fun f _ _ => hterm_nn f)
        _ ≤ (∑ f ∈ Finset.Icc 2 Q₀, term f) + (∑ f ∈ Finset.Ioc Q₀ (R ^ 2), term f) :=
            sum_union_le_sum_add_of_nonneg (Finset.Icc 2 Q₀) (Finset.Ioc Q₀ (R ^ 2)) term hterm_nn
        _ ≤ C_sm * (N : ℝ) * (Real.log (N : ℝ)) ^ (-31 : ℝ) +
              C_lg * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ) := add_le_add hsm_j hlg_j
        _ ≤ C_sm * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ) +
              C_lg * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ) := by gcongr
        _ = C_tot * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ) := by dsimp [C_tot]; ring
    have hrem_abs_sum : ∑ d ∈ DsetSquare N R, |pairRem (Bblock N τ ρ j) N d| ≤
        4 * C_tot * (N : ℝ) * (Real.log (N : ℝ)) ^ (-26 : ℝ) := by
      have hharm2 : (harmonic (R ^ 2) : ℝ) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
        calc (harmonic (R ^ 2) : ℝ) ^ 2 ≤ (2 * Real.log (N : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (harmonic_nonneg _) hharm_le 2
          _ = 4 * (Real.log (N : ℝ)) ^ 2 := by ring
      have hL26 : (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ (-28 : ℝ) =
          (Real.log (N : ℝ)) ^ (-26 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hL_pos]; norm_num
      have hC_tot_nn : 0 ≤ C_tot * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ) := by
        have h3 := Real.rpow_nonneg hL_pos.le (-28 : ℝ)
        positivity
      calc ∑ d ∈ DsetSquare N R, |pairRem (Bblock N τ ρ j) N d|
          ≤ (harmonic (R ^ 2) : ℝ) ^ 2 * (C_tot * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ)) :=
            hsum_rem.trans (mul_le_mul_of_nonneg_left hprim_sum (sq_nonneg _))
        _ ≤ (4 * (Real.log (N : ℝ)) ^ 2) * (C_tot * (N : ℝ) * (Real.log (N : ℝ)) ^ (-28 : ℝ)) := by
            gcongr
        _ = 4 * C_tot * (N : ℝ) * ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ (-28 : ℝ)) := by ring
        _ = 4 * C_tot * (N : ℝ) * (Real.log (N : ℝ)) ^ (-26 : ℝ) := by rw [hL26]
    have hharm16 : (harmonic (R ^ 2) : ℝ) ^ 16 ≤ 2 ^ 16 * (Real.log (N : ℝ)) ^ 16 := by
      calc (harmonic (R ^ 2) : ℝ) ^ 16 ≤ (2 * Real.log (N : ℝ)) ^ 16 :=
            pow_le_pow_left₀ (harmonic_nonneg _) hharm_le 16
        _ = 2 ^ 16 * (Real.log (N : ℝ)) ^ 16 := by ring
    have hsq_le : (∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d|) ^ 2 ≤
        (2 ^ 20 * C_tot) * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ (-10 : ℝ) := by
      have hL10 : (Real.log (N : ℝ)) ^ 16 * (Real.log (N : ℝ)) ^ (-26 : ℝ) =
          (Real.log (N : ℝ)) ^ (-10 : ℝ) := by
        rw [← Real.rpow_natCast (Real.log (N : ℝ)) 16, ← Real.rpow_add hL_pos]; norm_num
      have h4C_nn : 0 ≤ 4 * C_tot * (N : ℝ) * (Real.log (N : ℝ)) ^ (-26 : ℝ) := by
        have h3 := Real.rpow_nonneg hL_pos.le (-26 : ℝ)
        positivity
      calc (∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d|) ^ 2
          ≤ (4 * (N : ℝ) * (harmonic (R ^ 2) : ℝ) ^ 16) *
              (∑ d ∈ DsetSquare N R, |pairRem (Bblock N τ ρ j) N d|) := hcs
        _ ≤ (4 * (N : ℝ) * (2 ^ 16 * (Real.log (N : ℝ)) ^ 16)) *
              (4 * C_tot * (N : ℝ) * (Real.log (N : ℝ)) ^ (-26 : ℝ)) := by gcongr
        _ = (2 ^ 20 * C_tot) * (N : ℝ) ^ 2 *
              ((Real.log (N : ℝ)) ^ 16 * (Real.log (N : ℝ)) ^ (-26 : ℝ)) := by ring
        _ = (2 ^ 20 * C_tot) * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ (-10 : ℝ) := by rw [hL10]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => by positivity)),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hN_pos.le,
      show (Real.log (N : ℝ)) ^ (-10 : ℝ) = ((Real.log (N : ℝ)) ^ (-5 : ℝ)) ^ 2 by
        rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ _), ← Real.rpow_mul hL_pos.le]; norm_num,
      Real.sqrt_sq (Real.rpow_nonneg hL_pos.le _)] at hsqrt
    exact hsqrt
  have hM_le : (numBlocks N τ ρ : ℝ) ≤ (1 / Real.log ρ + 1) * Real.log (N : ℝ) := by
    have h1 : (numBlocks N τ ρ : ℝ) ≤ ((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ + 1 := by
      unfold numBlocks
      push_cast
      have : ((⌊((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ⌋₊ : ℕ) : ℝ) ≤
          ((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ :=
        Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hL_pos.le) (Real.log_pos hρ1).le)
      linarith
    have h2 : ((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ ≤ Real.log (N : ℝ) / Real.log ρ := by
      have : (1 / 2 - τ) * Real.log (N : ℝ) ≤ 1 * Real.log (N : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos hρ1).le
    have h3 : (1 : ℝ) ≤ Real.log (N : ℝ) := hlog_ge_1
    calc (numBlocks N τ ρ : ℝ) ≤ Real.log (N : ℝ) / Real.log ρ + 1 := by linarith
      _ ≤ Real.log (N : ℝ) / Real.log ρ + Real.log (N : ℝ) := by linarith
      _ = (1 / Real.log ρ + 1) * Real.log (N : ℝ) := by ring
  calc ∑ j ∈ Finset.range (numBlocks N τ ρ),
          ∑ d ∈ DsetSquare N (Rlevel N), (3 : ℝ) ^ d.primeFactors.card *
            |pairRem (Bblock N τ ρ j) N d|
      ≤ ∑ _ ∈ Finset.range (numBlocks N τ ρ),
          (Real.sqrt (2 ^ 20 * C_tot) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-5 : ℝ)) :=
        Finset.sum_le_sum hterm_j
    _ = (numBlocks N τ ρ : ℝ) *
          (Real.sqrt (2 ^ 20 * C_tot) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-5 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    _ ≤ ((1 / Real.log ρ + 1) * Real.log (N : ℝ)) *
          (Real.sqrt (2 ^ 20 * C_tot) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-5 : ℝ)) := by gcongr
    _ = (Real.sqrt (2 ^ 20 * C_tot) * (1 / Real.log ρ + 1)) * (N : ℝ) *
          (Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-5 : ℝ)) := by ring
    _ = (Real.sqrt (2 ^ 20 * C_tot) * (1 / Real.log ρ + 1)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
        have hL4 : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-5 : ℝ) = ((Real.log (N : ℝ)) ^ 4)⁻¹ := by
          conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
          rw [← Real.rpow_add hL_pos, show (1 : ℝ) + (-5 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hL_pos.le, Real.rpow_natCast]
        rw [hL4, div_eq_mul_inv]
        ring
    _ ≤ C_sq * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
        have hle : Real.sqrt (2 ^ 20 * C_tot) * (1 / Real.log ρ + 1) ≤ C_sq := by
          dsimp [C_sq]; linarith
        gcongr

/-! ### Part F: Final Chen (1973) switched-semiprime upper bound -/

lemma delta_ratio_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ10 : δ ≤ 1 / 10) :
    (1 + δ) ^ 4 / (1 - δ) ^ 2 ≤ 1 + 32 * δ := by
  have h1d_sq : (1 / 2 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
  have hnum : (1 + δ) ^ 4 - (1 - δ) ^ 2 ≤ 16 * δ := by
    have h2 : δ ^ 2 ≤ δ / 10 := by nlinarith
    have h3 : δ ^ 3 ≤ δ / 100 := by nlinarith
    have h4 : δ ^ 4 ≤ δ / 1000 := by nlinarith
    linarith [show (1 + δ) ^ 4 - (1 - δ) ^ 2 = 6 * δ + 5 * δ ^ 2 + 4 * δ ^ 3 + δ ^ 4 by ring]
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

lemma chen_g3_switched_upper_aux (C2 : ℝ) (hC2_pos : 0 < C2)
    (hC2_approx : ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∃ Y : ℕ, 2 ≤ Y ∧
      (1 - δ) / C2 ≤ ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) :
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    ∀ τ ε η : ℝ, 1 / 3 < τ → τ < 1 / 2 → 0 < ε → ε < 1 / 10 → 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        ((targetSet N τ ε).card : ℝ) ≤ ((8 : ℝ) * Real.log ((1 - τ) / τ) + η) * Θ N := by
  intro Θ τ ε η hτ0 hτ1 hε0 hε1 hη0
  obtain ⟨L_τ, hLτ_def⟩ : ∃ L_τ : ℝ, L_τ = Real.log ((1 - τ) / τ) := ⟨_, rfl⟩
  have hLτ_pos : 0 < L_τ := by
    rw [hLτ_def]
    apply Real.log_pos
    rw [one_lt_div (by linarith)]
    linarith
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = min (1 / 10 : ℝ) (η / (512 * L_τ + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ_def]
    exact lt_min (by norm_num) (div_pos hη0 (by positivity))
  have hδ_10 : δ ≤ 1 / 10 := by rw [hδ_def]; exact min_le_left _ _
  have hδ1 : δ < 1 := by linarith
  have hδ_η : δ ≤ η / (512 * L_τ + 1) := by rw [hδ_def]; exact min_le_right _ _
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = 1 + δ := ⟨_, rfl⟩
  have hρ1 : 1 < ρ := by linarith
  have hρ2 : ρ ≤ 2 := by linarith
  obtain ⟨Y, _, hY_c2⟩ := hC2_approx hδ0 hδ1
  obtain ⟨P_all, hP_all_def⟩ :
      ∃ P_all : ℕ, P_all = ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, p := ⟨_, rfl⟩
  have hP_all_pos : 1 ≤ P_all := by
    rw [hP_all_def]
    apply Nat.one_le_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (Finset.mem_filter.mp hp).2.ne_zero
  obtain ⟨C_θ, hC_θ, x₀, hx₀, hθ⟩ := theta_sub_id_bound
  obtain ⟨N₁, _, hB_sum⟩ := Bblock_sum_card_le hC_θ hx₀ hθ hδ0 hτ0 hτ1 hρ1 hρ2
  obtain ⟨C_rem, hC_rem, N_rem, _, hrem⟩ := total_rem_bound hτ0 hτ1 hρ1 hρ2
  obtain ⟨x_d, _, hx_d⟩ := rpow_log_le_rpow 16 (by positivity : (0 : ℝ) < δ / 8)
  obtain ⟨x_err, _, hx_err⟩ := rpow_log_le_rpow 2 (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨N_thr, hN_thr_def⟩ :
      ∃ N_thr : ℝ, N_thr = max (max x_d x_err)
        (max ((2 * (P_all : ℝ)) ^ (8 / δ))
          (max (Real.exp (4 * C_rem / (η * C2) + 1)) ((4 / (η * C2) + 1) ^ 2))) := ⟨_, rfl⟩
  obtain ⟨N₀, hN0_def⟩ :
      ∃ N₀ : ℕ, N₀ = max (max N₁ N_rem) (Nat.ceil N_thr + 256) := ⟨_, rfl⟩
  refine ⟨N₀, fun N hN hNeven => ?_⟩
  rw [hN0_def] at hN
  have hN_N1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_Nrem : N_rem ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN_256 : 256 ≤ N := le_trans (Nat.le_add_left _ _) ((le_max_right _ _).trans hN)
  have hN_thr : N_thr ≤ (N : ℝ) := by
    have h1 : Nat.ceil N_thr ≤ N := le_trans (Nat.le_add_right _ _) ((le_max_right _ _).trans hN)
    exact (Nat.le_ceil N_thr).trans (by exact_mod_cast h1)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_xd : x_d ≤ (N : ℝ) := by
    rw [hN_thr_def] at hN_thr
    exact (le_max_left _ _).trans ((le_max_left _ _).trans hN_thr)
  have hN_xerr : x_err ≤ (N : ℝ) := by
    rw [hN_thr_def] at hN_thr
    exact (le_max_right _ _).trans ((le_max_left _ _).trans hN_thr)
  have hN_Pall : (2 * (P_all : ℝ)) ^ (8 / δ) ≤ (N : ℝ) := by
    rw [hN_thr_def] at hN_thr
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hN_thr)
  have hN_exp : Real.exp (4 * C_rem / (η * C2) + 1) ≤ (N : ℝ) := by
    rw [hN_thr_def] at hN_thr
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_thr))
  have hN_sq : (4 / (η * C2) + 1) ^ 2 ≤ (N : ℝ) := by
    rw [hN_thr_def] at hN_thr
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_thr))
  have hL_ge : 4 * C_rem / (η * C2) + 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (4 * C_rem / (η * C2) + 1)]
    exact Real.log_le_log (Real.exp_pos _) hN_exp
  have hL_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have : 0 ≤ 4 * C_rem / (η * C2) := by positivity
    linarith only [hL_ge, this]
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith only [hL_ge1]
  obtain ⟨R, hR_def⟩ : ∃ R : ℕ, R = Rlevel N := ⟨_, rfl⟩
  obtain ⟨P_Y, hPY_def⟩ :
      ∃ P_Y : ℕ, P_Y = ∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p :=
    ⟨_, rfl⟩
  have hPY_pos : 1 ≤ P_Y := by
    rw [hPY_def]
    apply Nat.one_le_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1.ne_zero
  have hPY_le_Pall : P_Y ≤ P_all := by
    rw [hPY_def, hP_all_def]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      have hpf := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpf.1, hpf.2.1⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.pos
  have hPall_rpow : 2 * (P_all : ℝ) ≤ (N : ℝ) ^ (δ / 8) := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_Pall (by positivity : 0 ≤ δ / 8)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ 2 * (P_all : ℝ)),
      show (8 / δ) * (δ / 8) = 1 by field_simp [hδ0.ne'], Real.rpow_one] at h1
  have hlog16_rpow : (Real.log (N : ℝ)) ^ (16 : ℝ) ≤ (N : ℝ) ^ (δ / 8) := hx_d (N : ℝ) hN_xd
  have h2PY_log16 : 2 * (P_Y : ℝ) * (Real.log (N : ℝ)) ^ (16 : ℝ) ≤ (N : ℝ) ^ (δ / 4) := by
    have hPY_Pall_R : (P_Y : ℝ) ≤ (P_all : ℝ) := by exact_mod_cast hPY_le_Pall
    calc 2 * (P_Y : ℝ) * (Real.log (N : ℝ)) ^ (16 : ℝ)
        ≤ (2 * (P_all : ℝ)) * (Real.log (N : ℝ)) ^ (16 : ℝ) := by gcongr
      _ ≤ (N : ℝ) ^ (δ / 8) * (N : ℝ) ^ (δ / 8) := by gcongr
      _ = (N : ℝ) ^ (δ / 4) := by
          rw [← Real.rpow_add hN_pos, show δ / 8 + δ / 8 = δ / 4 by ring]
  have hdelta_le_14 : (N : ℝ) ^ (δ / 4) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hy_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ) := by
    have h2_prod : 2 * (Real.log (N : ℝ)) ^ (16 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1_le_PY : (1 : ℝ) ≤ (P_Y : ℝ) := by exact_mod_cast hPY_pos
      calc 2 * (Real.log (N : ℝ)) ^ (16 : ℝ)
          = 2 * 1 * (Real.log (N : ℝ)) ^ (16 : ℝ) := by ring
        _ ≤ 2 * (P_Y : ℝ) * (Real.log (N : ℝ)) ^ (16 : ℝ) := by gcongr
        _ ≤ (N : ℝ) ^ (δ / 4) := h2PY_log16
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hdelta_le_14
    rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    exact h2_prod
  have hR_lb : (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ)) ≤ (R : ℝ) := by
    rw [hR_def]
    have h1 : 1 ≤ Rlevel N := Nat.le_floor (by linarith only [hy_ge2])
    have h2 : (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ) < (Rlevel N : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hR1 : (1 : ℝ) ≤ Rlevel N := by exact_mod_cast h1
    linarith only [h2, hR1]
  have hR_ge1 : 1 ≤ R := by rw [hR_def]; exact Nat.le_floor (by linarith only [hy_ge2])
  have hR_ub : (R : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ) := by
    rw [hR_def]; exact Nat.floor_le (by positivity)
  have hPY_le_R_real : (P_Y : ℝ) ≤ (R : ℝ) := by
    have h1 : (P_Y : ℝ) * (Real.log (N : ℝ)) ^ (16 : ℝ) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have := h2PY_log16.trans hdelta_le_14
      linarith
    have h2 : (P_Y : ℝ) ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ)) := by
      rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv ((N : ℝ) ^ (1 / 4 : ℝ))]
      calc (P_Y : ℝ) = ((P_Y : ℝ) * (Real.log (N : ℝ)) ^ (16 : ℝ)) / (Real.log (N : ℝ)) ^ (16 : ℝ) := by
            have hne : (Real.log (N : ℝ)) ^ (16 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
            field_simp [hne]
        _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (Real.log (N : ℝ)) ^ (16 : ℝ) :=
            div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le _)
        _ = (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (Real.log (N : ℝ)) ^ (16 : ℝ)) := by ring
    exact h2.trans hR_lb
  have hPY_le_R : P_Y ≤ R := by exact_mod_cast hPY_le_R_real
  have hlog_RP_lb : ((1 - δ) / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((R : ℝ) / (P_Y : ℝ)) := by
    have hratio : (N : ℝ) ^ ((1 - δ) / 4) ≤ (R : ℝ) / (P_Y : ℝ) := by
      have h1 : (P_Y : ℝ) * (Real.log (N : ℝ)) ^ (16 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (δ / 4) := by
        linarith [h2PY_log16]
      have h2 : (N : ℝ) ^ ((1 - δ) / 4) * ((P_Y : ℝ) * (Real.log (N : ℝ)) ^ (16 : ℝ)) ≤
          (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        calc (N : ℝ) ^ ((1 - δ) / 4) * ((P_Y : ℝ) * (Real.log (N : ℝ)) ^ (16 : ℝ))
            ≤ (N : ℝ) ^ ((1 - δ) / 4) * ((1 / 2 : ℝ) * (N : ℝ) ^ (δ / 4)) := by gcongr
          _ = (1 / 2 : ℝ) * ((N : ℝ) ^ ((1 - δ) / 4) * (N : ℝ) ^ (δ / 4)) := by ring
          _ = (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add hN_pos, show (1 - δ) / 4 + δ / 4 = 1 / 4 by ring]
      have h3 : (N : ℝ) ^ ((1 - δ) / 4) * (P_Y : ℝ) ≤
          (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ)) := by
        rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, mul_div_assoc',
          le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
        calc ((N : ℝ) ^ ((1 - δ) / 4) * (P_Y : ℝ)) * (Real.log (N : ℝ)) ^ (16 : ℝ)
            = (N : ℝ) ^ ((1 - δ) / 4) * ((P_Y : ℝ) * (Real.log (N : ℝ)) ^ (16 : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := h2
      have h4 : (N : ℝ) ^ ((1 - δ) / 4) * (P_Y : ℝ) ≤ (R : ℝ) := h3.trans hR_lb
      exact (le_div_iff₀ (by exact_mod_cast hPY_pos)).mpr h4
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hratio
    rwa [Real.log_rpow hN_pos] at hlog
  obtain ⟨S_N, hS_N_def⟩ :
      ∃ S_N : ℝ, S_N = ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    ⟨_, rfl⟩
  have hS_N_ge1 : 1 ≤ S_N := by
    rw [hS_N_def]
    apply prod_one_le_real
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    rw [one_le_div (by linarith)]
    linarith
  have hS_N_inv : ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1)) = S_N⁻¹ := by
    rw [hS_N_def, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [h1, h2]
  have hselberg_lb : ((1 - δ) ^ 2 / 8) * Real.log (N : ℝ) / (C2 * S_N) ≤ selbergG N R := by
    have hG := selbergG_lower_bound hNeven (by omega) (hPY_def ▸ hPY_le_R)
    rw [← hPY_def] at hG
    rw [hS_N_inv] at hG
    have hcoeff : ((1 - δ) ^ 2 / 8) * Real.log (N : ℝ) / (C2 * S_N) =
        (1 / 2 : ℝ) * ((1 - δ) / C2) * S_N⁻¹ * (((1 - δ) / 4) * Real.log (N : ℝ)) := by
      have hC2_ne : C2 ≠ 0 := hC2_pos.ne'
      have hS_ne : S_N ≠ 0 := (by linarith only [hS_N_ge1] : 0 < S_N).ne'
      field_simp [hC2_ne, hS_ne]
      ring
    have hS_pos : 0 < S_N := by linarith only [hS_N_ge1]
    have hY_nn : 0 ≤ ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
      apply Finset.prod_nonneg
      intro p hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hp3]
      have hle1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      exact inv_nonneg.mpr (by linarith only [hle1])
    have hG1 : (1 / 2 : ℝ) * ((1 - δ) / C2) * S_N⁻¹ ≤
        (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) * S_N⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hY_c2 (by norm_num))
        (inv_nonneg.mpr hS_pos.le)
    have hG2 := mul_le_mul hG1 hlog_RP_lb (by positivity)
      (mul_nonneg (mul_nonneg (by norm_num) hY_nn) (inv_nonneg.mpr hS_pos.le))
    exact hcoeff ▸ hG2.trans hG
  have hselberg_pos : 0 < selbergG N R := by
    have h1 : 0 < 1 - δ := by linarith only [hδ_10]
    have h2 : 0 < S_N := by linarith only [hS_N_ge1]
    have hpos : 0 < ((1 - δ) ^ 2 / 8) * Real.log (N : ℝ) / (C2 * S_N) := by positivity
    exact hpos.trans_le hselberg_lb
  have hsieve := targetSet_sieve_upper hNeven (by omega) hR_ge1 hρ1 (τ := τ) (ε := ε)
  have hsplit_sum :
      ∑ j ∈ Finset.range (numBlocks N τ ρ),
          (((Bblock N τ ρ j).card : ℝ) / selbergG N R +
            ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d|) =
        (∑ j ∈ Finset.range (numBlocks N τ ρ), ((Bblock N τ ρ j).card : ℝ)) / selbergG N R +
          ∑ j ∈ Finset.range (numBlocks N τ ρ),
            ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d| := by
    rw [Finset.sum_add_distrib, Finset.sum_div]
  have hΘ_eq : Θ N = (C2 * S_N) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    dsimp [Θ]; rw [hS_N_def]
  have hΘ_pos : 0 < Θ N := by
    rw [hΘ_eq]
    have : 0 < S_N := by linarith only [hS_N_ge1]
    positivity
  have hmain_term : (∑ j ∈ Finset.range (numBlocks N τ ρ), ((Bblock N τ ρ j).card : ℝ)) / selbergG N R ≤
      (8 * L_τ + η / 2) * Θ N := by
    have hB := hB_sum N hN_N1
    have hB_pow4 : (1 + δ) ^ 3 * ρ * ((N : ℝ) / Real.log (N : ℝ)) * Real.log ((1 - τ) / τ) =
        (1 + δ) ^ 4 * ((N : ℝ) / Real.log (N : ℝ)) * L_τ := by
      rw [hρ_def, hLτ_def]; ring
    rw [hB_pow4] at hB
    have hinvG : (selbergG N R)⁻¹ ≤ (8 * (C2 * S_N)) / ((1 - δ) ^ 2 * Real.log (N : ℝ)) := by
      have h1d : 0 < 1 - δ := by linarith only [hδ_10]
      have hS_pos : 0 < S_N := by linarith only [hS_N_ge1]
      have h1 : (selbergG N R)⁻¹ ≤ (((1 - δ) ^ 2 / 8) * Real.log (N : ℝ) / (C2 * S_N))⁻¹ :=
        inv_anti₀ (by positivity) hselberg_lb
      have heq : (((1 - δ) ^ 2 / 8) * Real.log (N : ℝ) / (C2 * S_N))⁻¹ =
          (8 * (C2 * S_N)) / ((1 - δ) ^ 2 * Real.log (N : ℝ)) := by
        field_simp [h1d.ne', hC2_pos.ne', hS_pos.ne', hL_pos.ne']
      exact heq ▸ h1
    have hstep1 : (∑ j ∈ Finset.range (numBlocks N τ ρ), ((Bblock N τ ρ j).card : ℝ)) / selbergG N R ≤
        ((1 + δ) ^ 4 / (1 - δ) ^ 2) * (8 * L_τ) * Θ N := by
      calc (∑ j ∈ Finset.range (numBlocks N τ ρ), ((Bblock N τ ρ j).card : ℝ)) / selbergG N R
          = (∑ j ∈ Finset.range (numBlocks N τ ρ), ((Bblock N τ ρ j).card : ℝ)) * (selbergG N R)⁻¹ := by
            rw [div_eq_mul_inv]
        _ ≤ ((1 + δ) ^ 4 * ((N : ℝ) / Real.log (N : ℝ)) * L_τ) *
              ((8 * (C2 * S_N)) / ((1 - δ) ^ 2 * Real.log (N : ℝ))) := by
            apply mul_le_mul hB hinvG (inv_nonneg.mpr hselberg_pos.le) (by positivity)
        _ = ((1 + δ) ^ 4 / (1 - δ) ^ 2) * (8 * L_τ) * Θ N := by
            rw [hΘ_eq]
            have hne1 : (1 - δ) ≠ 0 := by linarith only [hδ_10]
            field_simp [hne1, hL_pos.ne']
    have hratio_le : (1 + δ) ^ 4 / (1 - δ) ^ 2 ≤ 1 + 32 * δ := delta_ratio_bound hδ0 hδ_10
    have hη_half : ((1 + δ) ^ 4 / (1 - δ) ^ 2) * (8 * L_τ) ≤ 8 * L_τ + η / 2 := by
      have h1 : ((1 + δ) ^ 4 / (1 - δ) ^ 2) * (8 * L_τ) ≤ (1 + 32 * δ) * (8 * L_τ) := by
        exact mul_le_mul_of_nonneg_right hratio_le (by positivity)
      have h2 : 256 * δ * L_τ ≤ η / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hδ_η hLτ_pos.le
        have hfrac : (η / (512 * L_τ + 1)) * L_τ ≤ η / 512 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hη0, hLτ_pos]
        linarith
      linarith [show (1 + 32 * δ) * (8 * L_τ) = 8 * L_τ + 256 * δ * L_τ by ring]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hη_half hΘ_pos.le)
  have hrem_term :
      ∑ j ∈ Finset.range (numBlocks N τ ρ),
          ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d| ≤
        (η / 4) * Θ N := by
    have h1 := hrem N hN_Nrem hNeven
    rw [← hR_def] at h1
    have hL2_lb : 4 * C_rem / (η * C2) ≤ (Real.log (N : ℝ)) ^ 2 := by
      have hlog_sq : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hL_ge1]
      linarith only [hL_ge, hlog_sq]
    have hCrem_le : C_rem / (Real.log (N : ℝ)) ^ 2 ≤ (η / 4) * (C2 * S_N) := by
      have h2 : C_rem ≤ (η / 4) * C2 * (Real.log (N : ℝ)) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hL2_lb (by positivity : 0 ≤ η * C2 / 4)
        have heq1 : (η * C2 / 4) * (4 * C_rem / (η * C2)) = C_rem := by
          field_simp [hη0.ne', hC2_pos.ne']
        have heq2 : (η * C2 / 4) * (Real.log (N : ℝ)) ^ 2 = (η / 4) * C2 * (Real.log (N : ℝ)) ^ 2 := by ring
        linarith
      have h3 : C_rem ≤ (η / 4) * (C2 * S_N) * (Real.log (N : ℝ)) ^ 2 := by
        have hle : (η / 4) * C2 * (Real.log (N : ℝ)) ^ 2 ≤ (η / 4) * (C2 * S_N) * (Real.log (N : ℝ)) ^ 2 := by
          calc (η / 4) * C2 * (Real.log (N : ℝ)) ^ 2
              = (η / 4) * C2 * 1 * (Real.log (N : ℝ)) ^ 2 := by ring
            _ ≤ (η / 4) * C2 * S_N * (Real.log (N : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hS_N_ge1 (by positivity))
                  (sq_nonneg _)
            _ = (η / 4) * (C2 * S_N) * (Real.log (N : ℝ)) ^ 2 := by ring
        linarith
      exact (div_le_iff₀ (pow_pos hL_pos 2)).mpr h3
    calc ∑ j ∈ Finset.range (numBlocks N τ ρ),
            ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d|
        ≤ C_rem * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := h1
      _ = (C_rem / (Real.log (N : ℝ)) ^ 2) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ ((η / 4) * (C2 * S_N)) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hCrem_le (by positivity)
      _ = (η / 4) * Θ N := by rw [hΘ_eq]; ring
  have hsmall_term : (R : ℝ) ≤ (η / 4) * Θ N := by
    have hlog_inv16 : (Real.log (N : ℝ)) ^ (-16 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hL_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL_ge1 (by norm_num))
    have hR_N14 : (R : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc (R : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-16 : ℝ) := hR_ub
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog_inv16 (by positivity)
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := mul_one _
    have hlog2_N14 : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      simpa [Real.rpow_natCast] using hx_err (N : ℝ) hN_xerr
    have hN12 : 4 / (η * C2) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hN_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (4 / (η * C2) + 1) 2, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      linarith
    have hprod : (R : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (η / 4) * (C2 * S_N) * (N : ℝ) := by
      have h1 : (R : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc (R : ℝ) * (Real.log (N : ℝ)) ^ 2
            ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul hR_N14 hlog2_N14 (sq_nonneg _) (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      have h2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (η / 4) * C2 * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hN12 (Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ))
        have hN_half : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos, add_halves, Real.rpow_one]
        rw [hN_half] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ η * C2 / 4)
        have heq1 : (η * C2 / 4) * (4 / (η * C2) * (N : ℝ) ^ (1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
          field_simp [hη0.ne', hC2_pos.ne']
        have heq2 : (η * C2 / 4) * (N : ℝ) = (η / 4) * C2 * (N : ℝ) := by ring
        linarith
      have h3 : (η / 4) * C2 * (N : ℝ) ≤ (η / 4) * (C2 * S_N) * (N : ℝ) := by
        calc (η / 4) * C2 * (N : ℝ) = (η / 4) * C2 * 1 * (N : ℝ) := by ring
          _ ≤ (η / 4) * C2 * S_N * (N : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hS_N_ge1 (by positivity))
                hN_pos.le
          _ = (η / 4) * (C2 * S_N) * (N : ℝ) := by ring
      linarith
    calc (R : ℝ) = ((R : ℝ) * (Real.log (N : ℝ)) ^ 2) / (Real.log (N : ℝ)) ^ 2 := by
          field_simp [(pow_pos hL_pos 2).ne']
      _ ≤ ((η / 4) * (C2 * S_N) * (N : ℝ)) / (Real.log (N : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hprod (sq_nonneg _)
      _ = (η / 4) * Θ N := by rw [hΘ_eq]; ring
  calc ((targetSet N τ ε).card : ℝ)
      ≤ (R : ℝ) + ∑ j ∈ Finset.range (numBlocks N τ ρ),
          (((Bblock N τ ρ j).card : ℝ) / selbergG N R +
            ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d|) :=
        hsieve
    _ = (R : ℝ) + ((∑ j ∈ Finset.range (numBlocks N τ ρ), ((Bblock N τ ρ j).card : ℝ)) / selbergG N R +
          ∑ j ∈ Finset.range (numBlocks N τ ρ),
            ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem (Bblock N τ ρ j) N d|) := by
        rw [hsplit_sum]
    _ ≤ (η / 4) * Θ N + ((8 * L_τ + η / 2) * Θ N + (η / 4) * Θ N) := by
        exact add_le_add hsmall_term (add_le_add hmain_term hrem_term)
    _ = ((8 : ℝ) * Real.log ((1 - τ) / τ) + η) * Θ N := by
        rw [hLτ_def]; ring

lemma chen_g3_switched_upper_main :
    let C2 : ℝ := ∏' p : Nat.Primes,
      if 2 < p.1 then (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    ∀ τ ε η : ℝ, 1 / 3 < τ → τ < 1 / 2 → 0 < ε → ε < 1 / 10 → 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        ((targetSet N τ ε).card : ℝ) ≤ ((8 : ℝ) * Real.log ((1 - τ) / τ) + η) * Θ N := by
  intro C2
  exact chen_g3_switched_upper_aux C2 c2_pos (fun h0 h1 => exists_cutoff_c2_approx h0 h1)

end

end ChenG3SwitchedUpper

theorem Conjectures.Goldbach.ChenG3SwitchedUpper :
    (letI := Classical.propDecidable; let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) else 1; let Θ : ℕ → ℝ := fun N => (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2; ∀ τ ε η : ℝ, 1 / 3 < τ → τ < 1 / 2 → 0 < ε → ε < 1 / 10 → 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (((Finset.Ico (2 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < (1 - ε) * (N : ℝ) ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (N : ℝ) ^ τ ≤ (r : ℝ) ∧ Nat.Coprime (r * q) N ∧ N - p = r * q)).card : ℝ) ≤ ((8 : ℝ) * Real.log ((1 - τ) / τ) + η) * Θ N) := by
  intro C2 Θ τ ε η hτ0 hτ1 hε0 hε1 hη0
  classical
  obtain ⟨N₀, hmain⟩ := ChenG3SwitchedUpper.chen_g3_switched_upper_main τ ε η hτ0 hτ1 hε0 hε1 hη0
  refine ⟨N₀, fun N hN hNeven => ?_⟩
  have hmain' := hmain N hN hNeven
  dsimp only at hmain'
  refine le_trans (le_of_eq ?_) (le_trans hmain' (le_of_eq ?_))
  · congr 2
    ext p
    simp only [ChenG3SwitchedUpper.targetSet, Finset.mem_filter]
  · dsimp only [Θ, C2]
    congr 1
    congr 1
    congr 1
    refine congr (congrArg HMul.hMul ?_) ?_
    · exact congrArg tprod (funext fun p => by by_cases hp : 2 < p.1 <;> simp [hp])
    · congr 1
      ext p
      simp only [Finset.mem_filter]
