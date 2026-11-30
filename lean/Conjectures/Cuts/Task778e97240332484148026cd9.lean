import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Task778e9724Aux

open scoped BigOperators
open MeasureTheory Set Finset

noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eC_add_int (x : ℝ) (k : ℤ) : eC (x + (k : ℝ)) = eC x := by
  rw [eC_add, eC_int, mul_one]

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

noncomputable def K_sum (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ A, eC ((P.eval (n : ℤ) : ℤ) * t)

lemma K_sum_eq (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    K_sum P A t = ∑ n ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑n) P) * ↑t) := by
  unfold K_sum eC
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  push_cast
  ring

lemma norm_K_sum_le (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    ‖K_sum P A t‖ ≤ (A.card : ℝ) := by
  unfold K_sum
  calc
    ‖∑ n ∈ A, eC ((P.eval (n : ℤ) : ℤ) * t)‖
        ≤ ∑ n ∈ A, ‖eC ((P.eval (n : ℤ) : ℤ) * t)‖ := norm_sum_le _ _
    _ = ∑ _n ∈ A, (1 : ℝ) := by simp [norm_eC]
    _ = (A.card : ℝ) := by simp

def B_set (P : Polynomial ℤ) (M : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q : ℕ, 1 ≤ q ∧ q ≤ M.sqrt ∧ ∃ a : ℤ,
    |(q : ℝ) * (P.leadingCoeff : ℝ) * t - (a : ℝ)| ≤ (M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree}

lemma leadingCoeff_ne_zero_of_deg_ge {P : Polynomial ℤ} (hP : 3 ≤ P.natDegree) :
    P.leadingCoeff ≠ 0 := by
  intro h
  have h0 : P = 0 := Polynomial.leadingCoeff_eq_zero.mp h
  rw [h0] at hP
  simp at hP

lemma B_set_inter_Ioc_subset (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (M : ℕ) (hM : 2 ≤ M) :
    B_set P M ∩ Set.Ioc (0 : ℝ) 1 ⊆
      ⋃ q ∈ Finset.Icc 1 M.sqrt,
        ⋃ a ∈ Finset.Icc (-((q * P.leadingCoeff.natAbs : ℕ) : ℤ) - 1)
            (((q * P.leadingCoeff.natAbs : ℕ) : ℤ) + 1),
          Set.Icc (((a : ℝ) - (M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree) / ((q : ℝ) * (P.leadingCoeff : ℝ)))
                  (((a : ℝ) + (M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree) / ((q : ℝ) * (P.leadingCoeff : ℝ))) ∪
          Set.Icc (((a : ℝ) + (M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree) / ((q : ℝ) * (P.leadingCoeff : ℝ)))
                  (((a : ℝ) - (M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree) / ((q : ℝ) * (P.leadingCoeff : ℝ))) := by
  intro t ⟨htB, htI⟩
  obtain ⟨q, hq1, hqle, a, ha⟩ := htB
  have hL0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero_of_deg_ge hP
  have hL_pos : 0 < P.leadingCoeff.natAbs := Int.natAbs_pos.mpr hL0
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hδ_le_one : (M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hsq : M.sqrt ≤ M := Nat.sqrt_le_self M
    have hpow : M ≤ M ^ P.natDegree := Nat.le_self_pow (by omega) M
    exact_mod_cast le_trans hsq hpow
  have ht_abs : |t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [htI.1, htI.2]
  have ha_abs : |(a : ℝ)| ≤ ((q * P.leadingCoeff.natAbs : ℕ) : ℝ) + 1 := by
    have h1 : |(a : ℝ)| ≤ |(q : ℝ) * (P.leadingCoeff : ℝ) * t| +
        |(q : ℝ) * (P.leadingCoeff : ℝ) * t - (a : ℝ)| := by
      have htri := abs_sub_le (a : ℝ) ((q : ℝ) * (P.leadingCoeff : ℝ) * t) 0
      simp only [sub_zero] at htri
      rw [abs_sub_comm] at htri
      linarith
    have h2 : |(q : ℝ) * (P.leadingCoeff : ℝ) * t| ≤ ((q * P.leadingCoeff.natAbs : ℕ) : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      have hLabs : |(P.leadingCoeff : ℝ)| = (P.leadingCoeff.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      rw [hLabs]
      push_cast
      have hqm0 : 0 ≤ (q : ℝ) * (P.leadingCoeff.natAbs : ℝ) := by positivity
      nlinarith
    linarith
  have ha_int_lo : -((q * P.leadingCoeff.natAbs : ℕ) : ℤ) - 1 ≤ a := by
    have h1 : -(((q * P.leadingCoeff.natAbs : ℕ) : ℝ) + 1) ≤ (a : ℝ) := (abs_le.mp ha_abs).1
    have h2 : ((-((q * P.leadingCoeff.natAbs : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ (a : ℝ) := by
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      linarith
    exact_mod_cast h2
  have ha_int_hi : a ≤ ((q * P.leadingCoeff.natAbs : ℕ) : ℤ) + 1 := by
    have h1 : (a : ℝ) ≤ ((q * P.leadingCoeff.natAbs : ℕ) : ℝ) + 1 := (abs_le.mp ha_abs).2
    have h2 : (a : ℝ) ≤ ((((q * P.leadingCoeff.natAbs : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
    exact_mod_cast h2
  refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq1, hqle⟩) ?_
  refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨ha_int_lo, ha_int_hi⟩) ?_
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hLR : (P.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast hL0
  have ha_bounds := abs_le.mp ha
  rcases lt_or_gt_of_ne hLR with hLneg | hLpos
  · right
    have hden : (q : ℝ) * (P.leadingCoeff : ℝ) < 0 := mul_neg_of_pos_of_neg hqR hLneg
    constructor
    · rw [div_le_iff_of_neg hden]
      linarith [ha_bounds.2]
    · rw [le_div_iff_of_neg hden]
      linarith [ha_bounds.1]
  · left
    have hden : 0 < (q : ℝ) * (P.leadingCoeff : ℝ) := mul_pos hqR hLpos
    constructor
    · rw [div_le_iff₀ hden]
      linarith [ha_bounds.1]
    · rw [le_div_iff₀ hden]
      linarith [ha_bounds.2]

lemma measure_B_set_le (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (M : ℕ) (hM : 2 ≤ M) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (B_set P M) ≤
      10 * (M : ℝ) / (M : ℝ) ^ P.natDegree := by
  have hL0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero_of_deg_ge hP
  have hL_pos : 0 < P.leadingCoeff.natAbs := Int.natAbs_pos.mpr hL0
  have hLabs : |(P.leadingCoeff : ℝ)| = (P.leadingCoeff.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  set δ : ℝ := (M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree
  have hδ0 : 0 ≤ δ := by positivity
  rw [Measure.real, Measure.restrict_apply']
  swap
  · exact measurableSet_Ioc
  have hsub := B_set_inter_Ioc_subset P hP M hM
  have hle_enn : volume (B_set P M ∩ Set.Ioc (0 : ℝ) 1) ≤
      ∑ q ∈ Finset.Icc 1 M.sqrt,
        ∑ a ∈ Finset.Icc (-((q * P.leadingCoeff.natAbs : ℕ) : ℤ) - 1)
            (((q * P.leadingCoeff.natAbs : ℕ) : ℤ) + 1),
          ENNReal.ofReal (2 * δ / ((q : ℝ) * (P.leadingCoeff.natAbs : ℝ))) := by
    refine le_trans (measure_mono hsub) ?_
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    refine Finset.sum_le_sum fun q hq => ?_
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    refine Finset.sum_le_sum fun a _ => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hLR : (P.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast hL0
    rcases lt_or_gt_of_ne hLR with hLneg | hLpos
    · have hden : (q : ℝ) * (P.leadingCoeff : ℝ) < 0 := mul_neg_of_pos_of_neg hqR hLneg
      have hempty : Set.Icc (((a : ℝ) - δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)))
          (((a : ℝ) + δ) / ((q : ℝ) * (P.leadingCoeff : ℝ))) ⊆
          Set.Icc (((a : ℝ) + δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)))
          (((a : ℝ) - δ) / ((q : ℝ) * (P.leadingCoeff : ℝ))) := by
        intro x hx
        have hord : ((a : ℝ) + δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) ≤
            ((a : ℝ) - δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) := by
          rw [div_le_iff_of_neg hden, div_mul_cancel₀ _ hden.ne]
          linarith
        have hxeq : x = ((a : ℝ) - δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) := by
          linarith [hx.1, hx.2, hord]
        subst hxeq
        exact ⟨hord, le_rfl⟩
      rw [Set.union_eq_right.mpr hempty, Real.volume_Icc]
      have hdiff : ((a : ℝ) - δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) -
          ((a : ℝ) + δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) =
          2 * δ / ((q : ℝ) * (P.leadingCoeff.natAbs : ℝ)) := by
        have hLneg_eq : (P.leadingCoeff : ℝ) = -(P.leadingCoeff.natAbs : ℝ) := by
          have := abs_of_neg hLneg
          linarith
        rw [hLneg_eq]
        have hne : (q : ℝ) * (P.leadingCoeff.natAbs : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [hdiff]
    · have hden : 0 < (q : ℝ) * (P.leadingCoeff : ℝ) := mul_pos hqR hLpos
      have hempty : Set.Icc (((a : ℝ) + δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)))
          (((a : ℝ) - δ) / ((q : ℝ) * (P.leadingCoeff : ℝ))) ⊆
          Set.Icc (((a : ℝ) - δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)))
          (((a : ℝ) + δ) / ((q : ℝ) * (P.leadingCoeff : ℝ))) := by
        intro x hx
        have hord : ((a : ℝ) - δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) ≤
            ((a : ℝ) + δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) := by
          rw [div_le_div_iff_of_pos_right hden]
          linarith
        have hxeq : x = ((a : ℝ) + δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) := by
          linarith [hx.1, hx.2, hord]
        subst hxeq
        exact ⟨hord, le_rfl⟩
      rw [Set.union_eq_left.mpr hempty, Real.volume_Icc]
      have hdiff : ((a : ℝ) + δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) -
          ((a : ℝ) - δ) / ((q : ℝ) * (P.leadingCoeff : ℝ)) =
          2 * δ / ((q : ℝ) * (P.leadingCoeff.natAbs : ℝ)) := by
        have hLpos_eq : (P.leadingCoeff : ℝ) = (P.leadingCoeff.natAbs : ℝ) := by
          have := abs_of_pos hLpos
          linarith
        rw [hLpos_eq]
        have hne : (q : ℝ) * (P.leadingCoeff.natAbs : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [hdiff]
  have hreal_sum :
      (∑ q ∈ Finset.Icc 1 M.sqrt,
        ∑ a ∈ Finset.Icc (-((q * P.leadingCoeff.natAbs : ℕ) : ℤ) - 1)
            (((q * P.leadingCoeff.natAbs : ℕ) : ℤ) + 1),
          ENNReal.ofReal (2 * δ / ((q : ℝ) * (P.leadingCoeff.natAbs : ℝ)))).toReal ≤
        10 * (M : ℝ) / (M : ℝ) ^ P.natDegree := by
    rw [ENNReal.toReal_sum (fun q _ => ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top))]
    have hq_bound : ∀ q ∈ Finset.Icc 1 M.sqrt,
        (∑ a ∈ Finset.Icc (-((q * P.leadingCoeff.natAbs : ℕ) : ℤ) - 1)
            (((q * P.leadingCoeff.natAbs : ℕ) : ℤ) + 1),
          ENNReal.ofReal (2 * δ / ((q : ℝ) * (P.leadingCoeff.natAbs : ℝ)))).toReal ≤ 10 * δ := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.toReal_ofReal (by positivity)]
      have hcard : (Finset.Icc (-((q * P.leadingCoeff.natAbs : ℕ) : ℤ) - 1)
          (((q * P.leadingCoeff.natAbs : ℕ) : ℤ) + 1)).card ≤ 5 * (q * P.leadingCoeff.natAbs) := by
        rw [Int.card_Icc]
        have hm1 : 1 ≤ q * P.leadingCoeff.natAbs := Nat.mul_pos (by omega) hL_pos
        omega
      have hcardR : ((Finset.Icc (-((q * P.leadingCoeff.natAbs : ℕ) : ℤ) - 1)
          (((q * P.leadingCoeff.natAbs : ℕ) : ℤ) + 1)).card : ℝ) ≤
          5 * ((q : ℝ) * (P.leadingCoeff.natAbs : ℝ)) := by exact_mod_cast hcard
      have hden_pos : (0 : ℝ) < (q : ℝ) * (P.leadingCoeff.natAbs : ℝ) := by
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        have hLR : (0 : ℝ) < (P.leadingCoeff.natAbs : ℝ) := by exact_mod_cast hL_pos
        exact mul_pos hqR hLR
      calc
        _ ≤ 5 * ((q : ℝ) * (P.leadingCoeff.natAbs : ℝ)) *
              (2 * δ / ((q : ℝ) * (P.leadingCoeff.natAbs : ℝ))) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = 10 * δ := by field_simp [hden_pos.ne']; ring
    calc
      ∑ q ∈ Finset.Icc 1 M.sqrt, _ ≤ ∑ _q ∈ Finset.Icc 1 M.sqrt, (10 * δ) :=
        Finset.sum_le_sum hq_bound
      _ = ((Finset.Icc 1 M.sqrt).card : ℝ) * (10 * δ) := by simp
      _ = (M.sqrt : ℝ) * (10 * ((M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree)) := by
        simp [Nat.card_Icc, δ]
      _ = 10 * ((M.sqrt : ℝ) * (M.sqrt : ℝ)) / (M : ℝ) ^ P.natDegree := by ring
      _ ≤ 10 * (M : ℝ) / (M : ℝ) ^ P.natDegree := by
        have hsq : (M.sqrt : ℝ) * (M.sqrt : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast Nat.sqrt_le M
        have hpow : (0 : ℝ) < (M : ℝ) ^ P.natDegree := by positivity
        exact div_le_div_of_nonneg_right (by linarith) hpow.le
  have hne_top :
      ∑ q ∈ Finset.Icc 1 M.sqrt,
        ∑ a ∈ Finset.Icc (-((q * P.leadingCoeff.natAbs : ℕ) : ℤ) - 1)
            (((q * P.leadingCoeff.natAbs : ℕ) : ℤ) + 1),
          ENNReal.ofReal (2 * δ / ((q : ℝ) * (P.leadingCoeff.natAbs : ℝ))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  exact le_trans (ENNReal.toReal_mono hne_top hle_enn) hreal_sum

lemma high_deg_or_sparse_bound (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε)
    (M : ℕ) (hM : 2 ≤ M) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) (j : ℕ)
    (hcase : 5 ≤ P.natDegree) :
    ((2 : ℝ) ^ j) ^ 8 * (volume.restrict (Set.Ioc (0 : ℝ) 1)).real
        ({t : ℝ | (2 : ℝ) ^ j ≤ ‖K_sum P A t‖} ∩ B_set P M) ≤
      10 * (M : ℝ) ^ ε * (A.card : ℝ) ^ (if P.natDegree = 3 then 5 else 4) := by
  have hne3 : P.natDegree ≠ 3 := by omega
  rw [ite_eq_right (fun h => absurd h hne3)]
  by_cases hne : ({t : ℝ | (2 : ℝ) ^ j ≤ ‖K_sum P A t‖} ∩ B_set P M).Nonempty
  · obtain ⟨t0, ht0, _⟩ := hne
    have hlam_le_Z : (2 : ℝ) ^ j ≤ (A.card : ℝ) := le_trans ht0 (norm_K_sum_le P A t0)
    have hZ_le_M : (A.card : ℝ) ≤ (M : ℝ) := by
      have hc : A.card ≤ M := by
        calc A.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hA
          _ = M := by simp
      exact_mod_cast hc
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hMε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
    have hmeas_le : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real
        ({t : ℝ | (2 : ℝ) ^ j ≤ ‖K_sum P A t‖} ∩ B_set P M) ≤
        10 * (M : ℝ) / (M : ℝ) ^ P.natDegree := by
      refine le_trans (measureReal_mono Set.inter_subset_right ?_) (measure_B_set_le P hP M hM)
      exact measure_ne_top _ _
    have hZ8 : ((2 : ℝ) ^ j) ^ 8 ≤ (A.card : ℝ) ^ 8 :=
      pow_le_pow_left₀ (by positivity) hlam_le_Z 8
    have hM5 : (M : ℝ) ^ 5 ≤ (M : ℝ) ^ P.natDegree :=
      pow_le_pow_right₀ hM1 hcase
    have hZ4 : (A.card : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_le_M 4
    have hpow_pos : (0 : ℝ) < (M : ℝ) ^ P.natDegree := by positivity
    calc
      ((2 : ℝ) ^ j) ^ 8 * (volume.restrict (Set.Ioc (0 : ℝ) 1)).real
          ({t : ℝ | (2 : ℝ) ^ j ≤ ‖K_sum P A t‖} ∩ B_set P M)
          ≤ (A.card : ℝ) ^ 8 * (10 * (M : ℝ) / (M : ℝ) ^ P.natDegree) := by
            exact mul_le_mul hZ8 hmeas_le (by positivity) (by positivity)
      _ = 10 * ((A.card : ℝ) ^ 4 * (M : ℝ) / (M : ℝ) ^ P.natDegree) * (A.card : ℝ) ^ 4 := by ring
      _ ≤ 10 * 1 * (A.card : ℝ) ^ 4 := by
            have hfrac : (A.card : ℝ) ^ 4 * (M : ℝ) / (M : ℝ) ^ P.natDegree ≤ 1 := by
              rw [div_le_one hpow_pos]
              have h5 : (M : ℝ) ^ 4 * (M : ℝ) = (M : ℝ) ^ 5 := by ring
              nlinarith
            have h0 : 0 ≤ (A.card : ℝ) ^ 4 := by positivity
            nlinarith
      _ = 10 * 1 * (A.card : ℝ) ^ 4 := rfl
      _ ≤ 10 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
            have h0 : 0 ≤ (A.card : ℝ) ^ 4 := by positivity
            nlinarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp only [measureReal_empty, mul_zero]
    positivity

lemma diff_set_approx (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (M : ℕ) (hM : 2 ≤ M)
    {t u : ℝ} (ht : t ∈ B_set P M) (hu : u ∈ B_set P M) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ P.leadingCoeff.natAbs * M ∧
      ∃ a : ℤ, a.natAbs.Coprime r ∧
        |t - u - (a : ℝ) / (r : ℝ)| ≤ 2 / ((r : ℝ) * (M : ℝ) ^ (P.natDegree - 1)) := by
  obtain ⟨q1, hq1, hq1le, a1, ha1⟩ := ht
  obtain ⟨q2, hq2, hq2le, a2, ha2⟩ := hu
  have hL0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero_of_deg_ge hP
  have hLpos : 0 < P.leadingCoeff.natAbs := Int.natAbs_pos.mpr hL0
  let r0 : ℕ := q1 * q2 * P.leadingCoeff.natAbs
  have hr0_pos : 1 ≤ r0 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hLpos
  have hr0_le : r0 ≤ P.leadingCoeff.natAbs * M := by
    have hq12 : q1 * q2 ≤ M := le_trans (Nat.mul_le_mul hq1le hq2le) (Nat.sqrt_le M)
    calc r0 = P.leadingCoeff.natAbs * (q1 * q2) := by ring
      _ ≤ P.leadingCoeff.natAbs * M := Nat.mul_le_mul_left _ hq12
  let sgn : ℤ := if 0 ≤ P.leadingCoeff then 1 else -1
  let b0 : ℤ := sgn * (a1 * (q2 : ℤ) - a2 * (q1 : ℤ))
  have hsgn_mul : (sgn : ℝ) * (P.leadingCoeff : ℝ) = (P.leadingCoeff.natAbs : ℝ) := by
    have hLabs : |(P.leadingCoeff : ℝ)| = (P.leadingCoeff.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    dsimp [sgn]
    split_ifs with hL
    · have hLp : (0 : ℝ) ≤ (P.leadingCoeff : ℝ) := by exact_mod_cast hL
      rw [abs_of_nonneg hLp] at hLabs
      push_cast
      linarith
    · have hLn : (P.leadingCoeff : ℝ) < 0 := by exact_mod_cast (not_le.mp hL)
      rw [abs_of_neg hLn] at hLabs
      push_cast
      linarith
  have hcomb : |(r0 : ℝ) * (t - u) - (b0 : ℝ)| ≤ 2 / (M : ℝ) ^ (P.natDegree - 1) := by
    have heq : (r0 : ℝ) * (t - u) - (b0 : ℝ) =
        (sgn : ℝ) * ((q2 : ℝ) * ((q1 : ℝ) * (P.leadingCoeff : ℝ) * t - (a1 : ℝ)) -
                     (q1 : ℝ) * ((q2 : ℝ) * (P.leadingCoeff : ℝ) * u - (a2 : ℝ))) := by
      dsimp [r0, b0]
      push_cast
      linear_combination (q1 : ℝ) * (q2 : ℝ) * (t - u) * hsgn_mul.symm
    rw [heq, abs_mul]
    have hsgn_abs : |(sgn : ℝ)| = 1 := by
      dsimp [sgn]
      split_ifs <;> norm_num
    rw [hsgn_abs, one_mul]
    have htri : |(q2 : ℝ) * ((q1 : ℝ) * (P.leadingCoeff : ℝ) * t - (a1 : ℝ)) -
                 (q1 : ℝ) * ((q2 : ℝ) * (P.leadingCoeff : ℝ) * u - (a2 : ℝ))| ≤
        (q2 : ℝ) * |(q1 : ℝ) * (P.leadingCoeff : ℝ) * t - (a1 : ℝ)| +
        (q1 : ℝ) * |(q2 : ℝ) * (P.leadingCoeff : ℝ) * u - (a2 : ℝ)| := by
      calc
        _ ≤ |(q2 : ℝ) * ((q1 : ℝ) * (P.leadingCoeff : ℝ) * t - (a1 : ℝ))| +
            |(q1 : ℝ) * ((q2 : ℝ) * (P.leadingCoeff : ℝ) * u - (a2 : ℝ))| := abs_sub _ _
        _ = _ := by
          simp only [abs_mul, Nat.abs_cast]
    have hq1R : (q1 : ℝ) ≤ (M.sqrt : ℝ) := by exact_mod_cast hq1le
    have hq2R : (q2 : ℝ) ≤ (M.sqrt : ℝ) := by exact_mod_cast hq2le
    have hsqR : (M.sqrt : ℝ) * (M.sqrt : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sqrt_le M
    have hpow_eq : (M : ℝ) ^ P.natDegree = (M : ℝ) * (M : ℝ) ^ (P.natDegree - 1) := by
      have hd : P.natDegree = (P.natDegree - 1) + 1 := by omega
      conv_lhs => rw [hd, pow_succ']
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hpow_pos : (0 : ℝ) < (M : ℝ) ^ (P.natDegree - 1) := by positivity
    calc
      _ ≤ (q2 : ℝ) * |(q1 : ℝ) * (P.leadingCoeff : ℝ) * t - (a1 : ℝ)| +
          (q1 : ℝ) * |(q2 : ℝ) * (P.leadingCoeff : ℝ) * u - (a2 : ℝ)| := htri
      _ ≤ (M.sqrt : ℝ) * ((M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree) +
          (M.sqrt : ℝ) * ((M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree) := by
            have h1 := mul_le_mul hq2R ha1 (abs_nonneg _) (Nat.cast_nonneg _)
            have h2 := mul_le_mul hq1R ha2 (abs_nonneg _) (Nat.cast_nonneg _)
            linarith
      _ = 2 * ((M.sqrt : ℝ) * (M.sqrt : ℝ)) / ((M : ℝ) * (M : ℝ) ^ (P.natDegree - 1)) := by
            rw [hpow_eq]; ring
      _ ≤ 2 * (M : ℝ) / ((M : ℝ) * (M : ℝ) ^ (P.natDegree - 1)) := by
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 / (M : ℝ) ^ (P.natDegree - 1) := by
            field_simp [hMpos.ne', hpow_pos.ne']
  let g : ℕ := Nat.gcd b0.natAbs r0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  let r : ℕ := r0 / g
  let a : ℤ := b0 / (g : ℤ)
  have hg_dvd_r0 : g ∣ r0 := Nat.gcd_dvd_right _ _
  have hg_dvd_b0_nat : g ∣ b0.natAbs := Nat.gcd_dvd_left _ _
  have hg_dvd_b0 : (g : ℤ) ∣ b0 := Int.natCast_dvd.mpr hg_dvd_b0_nat
  have hr_mul : r * g = r0 := Nat.div_mul_cancel hg_dvd_r0
  have ha_mul : a * (g : ℤ) = b0 := Int.ediv_mul_cancel hg_dvd_b0
  have hr_pos : 1 ≤ r := by
    have : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_r0) hg_pos
    omega
  have hr_le : r ≤ P.leadingCoeff.natAbs * M := le_trans (Nat.div_le_self r0 g) hr0_le
  have hcop : a.natAbs.Coprime r := by
    have ha_nat : a.natAbs = b0.natAbs / g := by
      have h1 : (a * (g : ℤ)).natAbs = b0.natAbs := congrArg Int.natAbs ha_mul
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Nat.eq_div_of_mul_eq_left hg_pos.ne' h1
    rw [ha_nat]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨r, hr_pos, hr_le, a, hcop, ?_⟩
  have hr0R_pos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast (show 0 < r0 by omega)
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hfrac_eq : (a : ℝ) / (r : ℝ) = (b0 : ℝ) / (r0 : ℝ) := by
    have h1 : (r : ℝ) * (g : ℝ) = (r0 : ℝ) := by exact_mod_cast hr_mul
    have h2 : (a : ℝ) * (g : ℝ) = (b0 : ℝ) := by exact_mod_cast ha_mul
    rw [← h1, ← h2]
    field_simp [hrR_pos.ne', hgR_pos.ne']
  rw [hfrac_eq]
  have hdiv : |t - u - (b0 : ℝ) / (r0 : ℝ)| = |(r0 : ℝ) * (t - u) - (b0 : ℝ)| / (r0 : ℝ) := by
    rw [show t - u - (b0 : ℝ) / (r0 : ℝ) = ((r0 : ℝ) * (t - u) - (b0 : ℝ)) / (r0 : ℝ) by
      field_simp [hr0R_pos.ne']]
    rw [abs_div, abs_of_pos hr0R_pos]
  rw [hdiv]
  have hr_le_r0 : (r : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast Nat.div_le_self r0 g
  calc
    |(r0 : ℝ) * (t - u) - (b0 : ℝ)| / (r0 : ℝ)
        ≤ (2 / (M : ℝ) ^ (P.natDegree - 1)) / (r0 : ℝ) :=
          div_le_div_of_nonneg_right hcomb hr0R_pos.le
    _ = 2 / ((r0 : ℝ) * (M : ℝ) ^ (P.natDegree - 1)) := by ring
    _ ≤ 2 / ((r : ℝ) * (M : ℝ) ^ (P.natDegree - 1)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_right hr_le_r0 (by positivity)

/-! ### Section 2: Hua complete polynomial sum bound for degrees 3 and 4 -/

noncomputable def completeSum (r : ℕ) (f : Polynomial ℤ) : ℂ :=
  ∑ x ∈ Finset.range r, eC (((f.eval (x : ℤ) : ℤ) : ℝ) / (r : ℝ))

lemma eC_div_eq_of_dvd {r : ℕ} (hr : 0 < r) {a b : ℤ} (h : (r : ℤ) ∣ a - b) :
    eC ((a : ℝ) / (r : ℝ)) = eC ((b : ℝ) / (r : ℝ)) := by
  obtain ⟨k, hk⟩ := h
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have heq : (a : ℝ) / (r : ℝ) = (b : ℝ) / (r : ℝ) + (k : ℝ) := by
    have hkR : (a : ℝ) - (b : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hrR]
    linarith
  rw [heq, eC_add_int]

lemma poly_eval_sub_dvd_of_dvd (f : Polynomial ℤ) {r : ℕ} {a b : ℤ} (h : (r : ℤ) ∣ a - b) :
    (r : ℤ) ∣ f.eval a - f.eval b := by
  have h1 : (a - b) ∣ (f.eval a - f.eval b) := Polynomial.sub_dvd_eval_sub a b f
  exact dvd_trans h h1

lemma completeSum_eq_sum_zmod {r : ℕ} [NeZero r] (f : Polynomial ℤ) :
    completeSum r f = ∑ x : ZMod r, eC (((f.eval (x.val : ℤ) : ℤ) : ℝ) / (r : ℝ)) := by
  unfold completeSum
  have hr : 0 < r := NeZero.pos r
  rw [← Finset.sum_coe_sort (Finset.range r)]
  refine Finset.sum_bij (fun x _ => (x.1 : ZMod r)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ hab
    have ha : a.1 < r := Finset.mem_range.mp a.2
    have hb : b.1 < r := Finset.mem_range.mp b.2
    have hval : a.1 = b.1 := by
      have h1 := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
      exact h1
    exact Subtype.ext hval
  · intro y _
    refine ⟨⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y)⟩, Finset.mem_univ _, ?_⟩
    exact ZMod.natCast_zmod_val y
  · intro a _
    have ha : a.1 < r := Finset.mem_range.mp a.2
    rw [ZMod.val_natCast_of_lt ha]

lemma norm_completeSum_add_C {r : ℕ} (f : Polynomial ℤ) (c : ℤ) :
    ‖completeSum r (f + Polynomial.C c)‖ = ‖completeSum r f‖ := by
  unfold completeSum
  have h : (∑ x ∈ Finset.range r, eC ((((f + Polynomial.C c).eval (x : ℤ) : ℤ) : ℝ) / (r : ℝ))) =
      eC ((c : ℝ) / (r : ℝ)) * ∑ x ∈ Finset.range r, eC (((f.eval (x : ℤ) : ℤ) : ℝ) / (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_C, Int.cast_add, add_div]
    rw [eC_add, mul_comm]
  rw [h, norm_mul, norm_eC, one_mul]

lemma nat_div_add_mod (a b : ℕ) : b * (a / b) + Nat.mod a b = a := Nat.div_add_mod a b
lemma nat_mul_add_mod (m x y : ℕ) : Nat.mod (m * x + y) m = Nat.mod y m := Nat.mul_add_mod m x y
lemma nat_mod_eq_of_lt {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h
lemma nat_mod_lt (a : ℕ) {b : ℕ} (hb : 0 < b) : Nat.mod a b < b := Nat.mod_lt a hb

lemma completeSum_mul_coprime {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hcop : r1.Coprime r2)
    (f : Polynomial ℤ) :
    completeSum (r1 * r2) f =
      completeSum r1 (Polynomial.C (Nat.gcdA r2 r1) * f) *
      completeSum r2 (Polynomial.C (Nat.gcdB r2 r1) * f) := by
  unfold completeSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hbez : (r2 : ℤ) * Nat.gcdA r2 r1 + (r1 : ℤ) * Nat.gcdB r2 r1 = 1 := by
    have h := Nat.gcd_eq_gcd_ab r2 r1
    rw [hcop.symm.gcd_eq_one] at h
    exact h.symm
  have hr12_pos : 0 < r1 * r2 := Nat.mul_pos hr1 hr2
  have hcopZ : IsCoprime (r1 : ℤ) (r2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  refine Finset.sum_bij (fun x _ => (Nat.mod x r1, Nat.mod x r2)) ?_ ?_ ?_ ?_
  · intro x _
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨nat_mod_lt x hr1, nat_mod_lt x hr2⟩
  · intro x hx y hy heq
    have hxlt : x < r1 * r2 := Finset.mem_range.mp hx
    have hylt : y < r1 * r2 := Finset.mem_range.mp hy
    have h1 : Nat.mod x r1 = Nat.mod y r1 := congrArg Prod.fst heq
    have h2 : Nat.mod x r2 = Nat.mod y r2 := congrArg Prod.snd heq
    have hd1 : (r1 : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
      refine ⟨(x / r1 : ℤ) - (y / r1 : ℤ), ?_⟩
      have hdx : (r1 : ℤ) * (x / r1 : ℤ) + (Nat.mod x r1 : ℤ) = (x : ℤ) := by
        exact_mod_cast nat_div_add_mod x r1
      have hdy : (r1 : ℤ) * (y / r1 : ℤ) + (Nat.mod y r1 : ℤ) = (y : ℤ) := by
        exact_mod_cast nat_div_add_mod y r1
      have h1Z : (Nat.mod x r1 : ℤ) = (Nat.mod y r1 : ℤ) := by exact_mod_cast h1
      linarith
    have hd2 : (r2 : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
      refine ⟨(x / r2 : ℤ) - (y / r2 : ℤ), ?_⟩
      have hdx : (r2 : ℤ) * (x / r2 : ℤ) + (Nat.mod x r2 : ℤ) = (x : ℤ) := by
        exact_mod_cast nat_div_add_mod x r2
      have hdy : (r2 : ℤ) * (y / r2 : ℤ) + (Nat.mod y r2 : ℤ) = (y : ℤ) := by
        exact_mod_cast nat_div_add_mod y r2
      have h2Z : (Nat.mod x r2 : ℤ) = (Nat.mod y r2 : ℤ) := by exact_mod_cast h2
      linarith
    have hd12 : ((r1 * r2 : ℕ) : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
      push_cast
      exact hcopZ.mul_dvd hd1 hd2
    obtain ⟨k, hk⟩ := hd12
    have hk0 : k = 0 := by
      by_contra hknz
      have hge1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hknz
      have hmul : ((r1 * r2 : ℕ) : ℤ) ≤ ((r1 * r2 : ℕ) : ℤ) * |k| := by nlinarith
      have habs : |(x : ℤ) - (y : ℤ)| = ((r1 * r2 : ℕ) : ℤ) * |k| := by
        rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hr12_pos)]
      have hlt : |(x : ℤ) - (y : ℤ)| < ((r1 * r2 : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      linarith
    rw [hk0, mul_zero] at hk
    omega
  · intro xy hxy
    rcases xy with ⟨x1, x2⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
    let N : ℤ := (r2 : ℤ) * Nat.gcdA r2 r1 * (x1 : ℤ) + (r1 : ℤ) * Nat.gcdB r2 r1 * (x2 : ℤ)
    let M : ℤ := ((r1 * r2 : ℕ) : ℤ)
    have hMpos : 0 < M := by dsimp [M]; exact_mod_cast hr12_pos
    let xZ : ℤ := Int.emod N M
    have hxZ0 : 0 ≤ xZ := Int.emod_nonneg N hMpos.ne'
    have hxZlt : xZ < M := Int.emod_lt_of_pos N hMpos
    let x : ℕ := xZ.toNat
    have hxcast : (x : ℤ) = xZ := Int.toNat_of_nonneg hxZ0
    have hxlt : x < r1 * r2 := by omega
    have hMdvd : M ∣ (x : ℤ) - N := by
      rw [hxcast]
      dsimp [xZ]
      rw [Int.dvd_iff_emod_eq_zero]
      trans Int.emod (Int.emod (Int.emod N M) M - Int.emod N M) M
      · exact Int.sub_emod (Int.emod N M) N M
      · have h1 : Int.emod (Int.emod N M) M = Int.emod N M := Int.emod_emod N M
        rw [h1, sub_self]
        exact Int.zero_emod M
    have hd1 : (r1 : ℤ) ∣ (x : ℤ) - (x1 : ℤ) := by
      have h1 : (r1 : ℤ) ∣ (x : ℤ) - N := dvd_trans ⟨(r2 : ℤ), by simp [M]⟩ hMdvd
      have h2 : (r1 : ℤ) ∣ N - (x1 : ℤ) := by
        refine ⟨Nat.gcdB r2 r1 * ((x2 : ℤ) - (x1 : ℤ)), ?_⟩
        dsimp only [N]
        linear_combination (x1 : ℤ) * hbez
      have : (x : ℤ) - (x1 : ℤ) = ((x : ℤ) - N) + (N - (x1 : ℤ)) := by ring
      rw [this]
      exact dvd_add h1 h2
    have hd2 : (r2 : ℤ) ∣ (x : ℤ) - (x2 : ℤ) := by
      have h1 : (r2 : ℤ) ∣ (x : ℤ) - N := dvd_trans ⟨(r1 : ℤ), by simp [M, mul_comm]⟩ hMdvd
      have h2 : (r2 : ℤ) ∣ N - (x2 : ℤ) := by
        refine ⟨Nat.gcdA r2 r1 * ((x1 : ℤ) - (x2 : ℤ)), ?_⟩
        dsimp only [N]
        linear_combination (x2 : ℤ) * hbez
      have : (x : ℤ) - (x2 : ℤ) = ((x : ℤ) - N) + (N - (x2 : ℤ)) := by ring
      rw [this]
      exact dvd_add h1 h2
    refine ⟨x, Finset.mem_range.mpr hxlt, ?_⟩
    ext
    · dsimp
      have hdx : (r1 : ℤ) * (x / r1 : ℤ) + (Nat.mod x r1 : ℤ) = (x : ℤ) := by
        exact_mod_cast nat_div_add_mod x r1
      have hdiff : (r1 : ℤ) ∣ (Nat.mod x r1 : ℤ) - (x1 : ℤ) := by
        have : (Nat.mod x r1 : ℤ) - (x1 : ℤ) = ((x : ℤ) - (x1 : ℤ)) - (r1 : ℤ) * (x / r1 : ℤ) := by linarith
        rw [this]
        exact dvd_sub hd1 (dvd_mul_right _ _)
      obtain ⟨k, hk⟩ := hdiff
      have hlt1 : Nat.mod x r1 < r1 := nat_mod_lt x hr1
      have hk0 : k = 0 := by
        by_contra hknz
        have hge1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hknz
        have hmul : (r1 : ℤ) ≤ (r1 : ℤ) * |k| := by nlinarith
        have habs : |(Nat.mod x r1 : ℤ) - (x1 : ℤ)| = (r1 : ℤ) * |k| := by
          rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hr1)]
        have hlt : |(Nat.mod x r1 : ℤ) - (x1 : ℤ)| < (r1 : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        linarith
      rw [hk0, mul_zero] at hk
      omega
    · dsimp
      have hdx : (r2 : ℤ) * (x / r2 : ℤ) + (Nat.mod x r2 : ℤ) = (x : ℤ) := by
        exact_mod_cast nat_div_add_mod x r2
      have hdiff : (r2 : ℤ) ∣ (Nat.mod x r2 : ℤ) - (x2 : ℤ) := by
        have : (Nat.mod x r2 : ℤ) - (x2 : ℤ) = ((x : ℤ) - (x2 : ℤ)) - (r2 : ℤ) * (x / r2 : ℤ) := by linarith
        rw [this]
        exact dvd_sub hd2 (dvd_mul_right _ _)
      obtain ⟨k, hk⟩ := hdiff
      have hlt2 : Nat.mod x r2 < r2 := nat_mod_lt x hr2
      have hk0 : k = 0 := by
        by_contra hknz
        have hge1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hknz
        have hmul : (r2 : ℤ) ≤ (r2 : ℤ) * |k| := by nlinarith
        have habs : |(Nat.mod x r2 : ℤ) - (x2 : ℤ)| = (r2 : ℤ) * |k| := by
          rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hr2)]
        have hlt : |(Nat.mod x r2 : ℤ) - (x2 : ℤ)| < (r2 : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        linarith
      rw [hk0, mul_zero] at hk
      omega
  · intro x _
    dsimp
    have hdvd1 : (r1 : ℤ) ∣ (x : ℤ) - (Nat.mod x r1 : ℤ) := by
      refine ⟨(x / r1 : ℤ), ?_⟩
      have hdx : (r1 : ℤ) * (x / r1 : ℤ) + (Nat.mod x r1 : ℤ) = (x : ℤ) := by
        exact_mod_cast nat_div_add_mod x r1
      linarith
    have hdvd2 : (r2 : ℤ) ∣ (x : ℤ) - (Nat.mod x r2 : ℤ) := by
      refine ⟨(x / r2 : ℤ), ?_⟩
      have hdx : (r2 : ℤ) * (x / r2 : ℤ) + (Nat.mod x r2 : ℤ) = (x : ℤ) := by
        exact_mod_cast nat_div_add_mod x r2
      linarith
    have hsplit : ((f.eval (x : ℤ) : ℤ) : ℝ) / ((r1 * r2 : ℕ) : ℝ) =
        ((((Polynomial.C (Nat.gcdA r2 r1) * f).eval (x : ℤ) : ℤ) : ℝ) / (r1 : ℝ)) +
        ((((Polynomial.C (Nat.gcdB r2 r1) * f).eval (x : ℤ) : ℤ) : ℝ) / (r2 : ℝ)) := by
      have hr1R : (r1 : ℝ) ≠ 0 := by exact_mod_cast hr1.ne'
      have hr2R : (r2 : ℝ) ≠ 0 := by exact_mod_cast hr2.ne'
      have hbezR : (r2 : ℝ) * (Nat.gcdA r2 r1 : ℝ) + (r1 : ℝ) * (Nat.gcdB r2 r1 : ℝ) = 1 := by
        exact_mod_cast hbez
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Int.cast_mul, Nat.cast_mul]
      field_simp [hr1R, hr2R]
      linear_combination ((f.eval (x : ℤ) : ℤ) : ℝ) * hbezR.symm
    rw [hsplit, eC_add]
    have he1 :
        eC ((((Polynomial.C (Nat.gcdA r2 r1) * f).eval (x : ℤ) : ℤ) : ℝ) / (r1 : ℝ)) =
        eC ((((Polynomial.C (Nat.gcdA r2 r1) * f).eval (Nat.mod x r1 : ℤ) : ℤ) : ℝ) / (r1 : ℝ)) :=
      eC_div_eq_of_dvd hr1 (poly_eval_sub_dvd_of_dvd (Polynomial.C (Nat.gcdA r2 r1) * f) hdvd1)
    have he2 :
        eC ((((Polynomial.C (Nat.gcdB r2 r1) * f).eval (x : ℤ) : ℤ) : ℝ) / (r2 : ℝ)) =
        eC ((((Polynomial.C (Nat.gcdB r2 r1) * f).eval (Nat.mod x r2 : ℤ) : ℤ) : ℝ) / (r2 : ℝ)) :=
      eC_div_eq_of_dvd hr2 (poly_eval_sub_dvd_of_dvd (Polynomial.C (Nat.gcdB r2 r1) * f) hdvd2)
    rw [he1, he2]

noncomputable def eZMod (p : ℕ) [NeZero p] (x : ZMod p) : ℂ :=
  eC (((x.val : ℤ) : ℝ) / (p : ℝ))

lemma eZMod_intCast (p : ℕ) [NeZero p] (k : ℤ) :
    eZMod p (k : ZMod p) = eC ((k : ℝ) / (p : ℝ)) := by
  unfold eZMod
  apply eC_div_eq_of_dvd (NeZero.pos p)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

lemma eZMod_zero (p : ℕ) [NeZero p] : eZMod p 0 = 1 := by
  have h := eZMod_intCast p 0
  have h0 : eC (0 : ℝ) = 1 := by simpa using eC_int 0
  simpa [h0] using h

lemma eZMod_add (p : ℕ) [NeZero p] (x y : ZMod p) :
    eZMod p (x + y) = eZMod p x * eZMod p y := by
  unfold eZMod
  rw [← eC_add, ← add_div]
  have hcast : (((x.val : ℤ) : ℝ) + ((y.val : ℤ) : ℝ)) = ((((x.val : ℤ) + (y.val : ℤ)) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  apply eC_div_eq_of_dvd (NeZero.pos p)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

lemma eZMod_neg (p : ℕ) [NeZero p] (x : ZMod p) :
    eZMod p (-x) = starRingEnd ℂ (eZMod p x) := by
  have h : eZMod p (-x) * eZMod p x = 1 := by
    rw [← eZMod_add, neg_add_cancel, eZMod_zero]
  have hnorm : eZMod p x * starRingEnd ℂ (eZMod p x) = 1 := by
    rw [Complex.mul_conj]
    have hn : ‖eZMod p x‖ = 1 := norm_eC _
    simp [Complex.normSq_eq_norm_sq, hn]
  have hne : eZMod p x ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hnorm; exact zero_ne_one hnorm
  apply mul_right_cancel₀ hne
  rw [h, mul_comm, hnorm]

lemma eZMod_sub (p : ℕ) [NeZero p] (x y : ZMod p) :
    eZMod p (x - y) = eZMod p x * starRingEnd ℂ (eZMod p y) := by
  rw [sub_eq_add_neg, eZMod_add, eZMod_neg]

lemma eZMod_sum {ι : Type*} (p : ℕ) [NeZero p] (s : Finset ι) (f : ι → ZMod p) :
    eZMod p (∑ i ∈ s, f i) = ∏ i ∈ s, eZMod p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eZMod_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eZMod_add, ih]

lemma norm_eZMod (p : ℕ) [NeZero p] (x : ZMod p) : ‖eZMod p x‖ = 1 :=
  norm_eC _

lemma eZMod_ne_one {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    eZMod p a ≠ 1 := by
  unfold eZMod eC
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hp : 0 < p := NeZero.pos p
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hk_eq : ((((a.val : ℤ) : ℝ) / (p : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    simpa [mul_assoc, mul_comm, mul_left_comm] using hk
  have hkR : ((a.val : ℕ) : ℝ) / (p : ℝ) = (k : ℝ) := by
    have h1 : (((a.val : ℤ) : ℝ) / (p : ℝ)) = (k : ℝ) := by exact_mod_cast hk_eq
    simpa using h1
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
  have ha_lt : a.val < p := ZMod.val_lt a
  have h0 : (0 : ℝ) < (k : ℝ) := by rw [← hkR]; positivity
  have h1 : (k : ℝ) < 1 := by
    rw [← hkR, div_lt_one (by exact_mod_cast hp)]
    exact_mod_cast ha_lt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < 1 := by exact_mod_cast h1
  omega

lemma sum_zmod_eZMod_eq_zero {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ZMod p, eZMod p (a * x) = 0 := by
  have hshift : eZMod p a * ∑ x : ZMod p, eZMod p (a * x) = ∑ x : ZMod p, eZMod p (a * x) := by
    rw [Finset.mul_sum]
    have h1 : ∑ x : ZMod p, eZMod p a * eZMod p (a * x) =
        ∑ x : ZMod p, eZMod p (a * (x + 1)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← eZMod_add, mul_add, mul_one, add_comm]
    rw [h1]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun y => eZMod p (a * y))
  have hmul : (eZMod p a - 1) * ∑ x : ZMod p, eZMod p (a * x) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (eZMod_ne_one ha))

lemma sum_zmod_eZMod_ortho {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ x : ZMod p, eZMod p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [eZMod_zero]
  · exact sum_zmod_eZMod_eq_zero ha

noncomputable def sumZMod (p : ℕ) [NeZero p] (f : Polynomial (ZMod p)) : ℂ :=
  ∑ x : ZMod p, eZMod p (f.eval x)

lemma completeSum_eq_sumZMod {p : ℕ} [NeZero p] (f : Polynomial ℤ) :
    completeSum p f = sumZMod p (f.map (Int.castRingHom (ZMod p))) := by
  rw [completeSum_eq_sum_zmod]
  unfold sumZMod
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← eZMod_intCast p (f.eval (x.val : ℤ))]
  congr 1
  have h1 := Polynomial.eval_map_apply (Int.castRingHom (ZMod p)) (x.val : ℤ) (p := f)
  simpa using h1.symm

lemma norm_sumZMod_comp_affine {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    (u : (ZMod p)ˣ) (v : ZMod p) :
    ‖sumZMod p (f.comp (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v))‖ =
      ‖sumZMod p f‖ := by
  unfold sumZMod
  let σ : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ (u : ZMod p) u.ne_zero).trans (Equiv.addRight v)
  have heq : (∑ x : ZMod p, eZMod p ((f.comp (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v)).eval x)) =
      ∑ y : ZMod p, eZMod p (f.eval y) := by
    have h1 : ∀ x : ZMod p,
        (f.comp (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v)).eval x = f.eval (σ x) := by
      intro x
      simp [σ, Polynomial.eval_comp]
    simp_rw [h1]
    exact Equiv.sum_comp σ (fun y => eZMod p (f.eval y))
  rw [heq]

lemma norm_sumZMod_sub_C {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) (c : ZMod p) :
    ‖sumZMod p (f - Polynomial.C c)‖ = ‖sumZMod p f‖ := by
  unfold sumZMod
  have h : (∑ x : ZMod p, eZMod p ((f - Polynomial.C c).eval x)) =
      eZMod p (-c) * ∑ x : ZMod p, eZMod p (f.eval x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← eZMod_add, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_add_neg, add_comm]
  rw [h, norm_mul, norm_eZMod, one_mul]

lemma prod_X_sub_C_eq_imp_perm {F : Type*} [Field F] :
    ∀ {m : ℕ} (x y : Fin m → F),
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (x i))) =
        ∏ i : Fin m, (Polynomial.X - Polynomial.C (y i)) →
      ∃ σ : Equiv.Perm (Fin m), y = x ∘ σ
  | 0, x, y, _ => ⟨Equiv.refl _, funext fun i => i.elim0⟩
  | m + 1, x, y, hpoly => by
      have heval : Polynomial.eval (y 0) (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (x i))) = 0 := by
        rw [hpoly, Polynomial.eval_prod, Fin.prod_univ_succ]
        simp
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
      obtain ⟨i0, _, hi0⟩ := heval
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi0
      let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i0
      let x' : Fin (m + 1) → F := x ∘ τ
      have hx'0 : x' 0 = y 0 := by
        simp [x', τ, hi0]
      have hpoly' : (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (x' i))) =
          ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (y i)) := by
        rw [← hpoly]
        exact Equiv.prod_comp τ (fun i => Polynomial.X - Polynomial.C (x i))
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hx'0] at hpoly'
      have htail : (∏ j : Fin m, (Polynomial.X - Polynomial.C (x' j.succ))) =
          ∏ j : Fin m, (Polynomial.X - Polynomial.C (y j.succ)) :=
        mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (y 0)) hpoly'
      obtain ⟨σ', hσ'⟩ := prod_X_sub_C_eq_imp_perm (fun j => x' j.succ) (fun j => y j.succ) htail
      let lift : Equiv.Perm (Fin (m + 1)) :=
        { toFun := Fin.cases 0 (fun j => (σ' j).succ)
          invFun := Fin.cases 0 (fun j => (σ'.symm j).succ)
          left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
      refine ⟨lift.trans τ, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [lift, τ, hi0]
      · intro j
        have hj := congrFun hσ' j
        simpa [lift, x', Function.comp_apply] using hj

lemma power_sums_eq_imp_perm_2 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (x y : Fin 2 → F)
    (h1 : ∑ i : Fin 2, x i = ∑ i : Fin 2, y i)
    (h2s : ∑ i : Fin 2, x i ^ 2 = ∑ i : Fin 2, y i ^ 2) :
    ∃ σ : Equiv.Perm (Fin 2), y = x ∘ σ := by
  simp only [Fin.sum_univ_two] at h1 h2s
  have hprod : x 0 * x 1 = y 0 * y 1 := by
    have h : (2 : F) * (x 0 * x 1 - y 0 * y 1) =
        (x 0 + x 1) ^ 2 - (y 0 + y 1) ^ 2 - ((x 0 ^ 2 + x 1 ^ 2) - (y 0 ^ 2 + y 1 ^ 2)) := by ring
    rw [h1, h2s] at h
    have h0 : (2 : F) * (x 0 * x 1 - y 0 * y 1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2)
  apply prod_X_sub_C_eq_imp_perm
  simp only [Fin.prod_univ_two]
  have hX : ∀ a b : F, (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
    intro a b
    simp only [map_add, map_mul]
    ring
  rw [hX, hX, h1, hprod]

lemma power_sums_eq_imp_perm_3 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (x y : Fin 3 → F)
    (h1 : ∑ i : Fin 3, x i = ∑ i : Fin 3, y i)
    (h2s : ∑ i : Fin 3, x i ^ 2 = ∑ i : Fin 3, y i ^ 2)
    (h3s : ∑ i : Fin 3, x i ^ 3 = ∑ i : Fin 3, y i ^ 3) :
    ∃ σ : Equiv.Perm (Fin 3), y = x ∘ σ := by
  simp only [Fin.sum_univ_three] at h1 h2s h3s
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h3
  have he2 : x 0 * x 1 + x 0 * x 2 + x 1 * x 2 = y 0 * y 1 + y 0 * y 2 + y 1 * y 2 := by
    have h : (2 : F) * ((x 0 * x 1 + x 0 * x 2 + x 1 * x 2) - (y 0 * y 1 + y 0 * y 2 + y 1 * y 2)) =
        (x 0 + x 1 + x 2) ^ 2 - (y 0 + y 1 + y 2) ^ 2 -
        ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) := by ring
    rw [h1, h2s] at h
    have h0 : (2 : F) * ((x 0 * x 1 + x 0 * x 2 + x 1 * x 2) - (y 0 * y 1 + y 0 * y 2 + y 1 * y 2)) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2)
  have he3 : x 0 * x 1 * x 2 = y 0 * y 1 * y 2 := by
    have h : (6 : F) * (x 0 * x 1 * x 2 - y 0 * y 1 * y 2) =
        ((x 0 + x 1 + x 2) ^ 3 - 3 * (x 0 + x 1 + x 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
          2 * (x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3)) -
        ((y 0 + y 1 + y 2) ^ 3 - 3 * (y 0 + y 1 + y 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) +
          2 * (y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3)) := by ring
    rw [h1, h2s, h3s] at h
    have h0 : (6 : F) * (x 0 * x 1 * x 2 - y 0 * y 1 * y 2) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h6)
  apply prod_X_sub_C_eq_imp_perm
  simp only [Fin.prod_univ_three]
  have hX : ∀ a b c : F,
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c) =
        Polynomial.X ^ 3 - Polynomial.C (a + b + c) * Polynomial.X ^ 2 +
          Polynomial.C (a * b + a * c + b * c) * Polynomial.X - Polynomial.C (a * b * c) := by
    intro a b c
    simp only [map_add, map_mul]
    ring
  rw [hX, hX, h1, he2, he3]

lemma power_sums_eq_imp_perm_4 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (x y : Fin 4 → F)
    (h1 : ∑ i : Fin 4, x i = ∑ i : Fin 4, y i)
    (h2s : ∑ i : Fin 4, x i ^ 2 = ∑ i : Fin 4, y i ^ 2)
    (h3s : ∑ i : Fin 4, x i ^ 3 = ∑ i : Fin 4, y i ^ 3)
    (h4s : ∑ i : Fin 4, x i ^ 4 = ∑ i : Fin 4, y i ^ 4) :
    ∃ σ : Equiv.Perm (Fin 4), y = x ∘ σ := by
  simp only [Fin.sum_univ_four] at h1 h2s h3s h4s
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have h24 : (24 : F) ≠ 0 := by
    have : (24 : F) = 2 * 2 * 6 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h6
  let s1x := x 0 + x 1 + x 2 + x 3
  let s1y := y 0 + y 1 + y 2 + y 3
  let s2x := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  let s2y := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
  let s3x := x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + x 3 ^ 3
  let s3y := y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 + y 3 ^ 3
  let s4x := x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4
  let s4y := y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4 + y 3 ^ 4
  have hs1 : s1x = s1y := h1
  have hs2 : s2x = s2y := h2s
  have hs3 : s3x = s3y := h3s
  have hs4 : s4x = s4y := h4s
  have he2 : x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 =
      y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3 := by
    have h : (2 : F) * ((x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3) -
        (y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3)) =
        (s1x ^ 2 - s2x) - (s1y ^ 2 - s2y) := by dsimp [s1x, s1y, s2x, s2y]; ring
    rw [hs1, hs2] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h)).resolve_left h2)
  have he3 : x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 =
      y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 2 * y 3 + y 1 * y 2 * y 3 := by
    have h : (6 : F) * ((x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3) -
        (y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 2 * y 3 + y 1 * y 2 * y 3)) =
        (s1x ^ 3 - 3 * s1x * s2x + 2 * s3x) - (s1y ^ 3 - 3 * s1y * s2y + 2 * s3y) := by
      dsimp [s1x, s1y, s2x, s2y, s3x, s3y]; ring
    rw [hs1, hs2, hs3] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h)).resolve_left h6)
  have he4 : x 0 * x 1 * x 2 * x 3 = y 0 * y 1 * y 2 * y 3 := by
    have h : (24 : F) * (x 0 * x 1 * x 2 * x 3 - y 0 * y 1 * y 2 * y 3) =
        (s1x ^ 4 - 6 * s1x ^ 2 * s2x + 8 * s1x * s3x + 3 * s2x ^ 2 - 6 * s4x) -
        (s1y ^ 4 - 6 * s1y ^ 2 * s2y + 8 * s1y * s3y + 3 * s2y ^ 2 - 6 * s4y) := by
      dsimp [s1x, s1y, s2x, s2y, s3x, s3y, s4x, s4y]; ring
    rw [hs1, hs2, hs3, hs4] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h)).resolve_left h24)
  apply prod_X_sub_C_eq_imp_perm
  simp only [Fin.prod_univ_four]
  have hX : ∀ a b c d : F,
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C d) =
        Polynomial.X ^ 4 - Polynomial.C (a + b + c + d) * Polynomial.X ^ 3 +
          Polynomial.C (a * b + a * c + a * d + b * c + b * d + c * d) * Polynomial.X ^ 2 -
          Polynomial.C (a * b * c + a * b * d + a * c * d + b * c * d) * Polynomial.X +
          Polynomial.C (a * b * c * d) := by
    intro a b c d
    simp only [map_add, map_mul]
    ring
  rw [hX, hX, h1, he2, he3, he4]

noncomputable def Svec (p : ℕ) [NeZero p] (m : ℕ) (c : Fin m → ZMod p) : ℂ :=
  ∑ x : ZMod p, eZMod p (∑ j : Fin m, c j * x ^ ((j : ℕ) + 1))

lemma sum_Svec_pow_2m {p : ℕ} [Fact p.Prime] {m : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4) (hmp : m < p) :
    ∑ c : Fin m → ZMod p, ‖Svec p m c‖ ^ (2 * m) ≤ (m.factorial : ℝ) * (p : ℝ) ^ (2 * m) := by
  have hp_prime : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have h3ne : m ≥ 3 → (3 : ZMod p) ≠ 0 := by
    intro hm3 h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hd
    omega
  have hnorm_eq : ∀ c : Fin m → ZMod p,
      ((‖Svec p m c‖ ^ (2 * m) : ℝ) : ℂ) = (Svec p m c) ^ m * (starRingEnd ℂ (Svec p m c)) ^ m := by
    intro c
    rw [pow_mul, ← mul_pow, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq, pow_mul]
  have hS_pow : ∀ c : Fin m → ZMod p,
      (Svec p m c) ^ m = ∑ x : Fin m → ZMod p,
        eZMod p (∑ j : Fin m, c j * ∑ i : Fin m, x i ^ ((j : ℕ) + 1)) := by
    intro c
    unfold Svec
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← eZMod_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hS_conj_pow : ∀ c : Fin m → ZMod p,
      (starRingEnd ℂ (Svec p m c)) ^ m = ∑ y : Fin m → ZMod p,
        eZMod p (-(∑ j : Fin m, c j * ∑ i : Fin m, y i ^ ((j : ℕ) + 1))) := by
    intro c
    rw [← map_pow, hS_pow c, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact (eZMod_neg p _).symm
  have hsumC :
      ((∑ c : Fin m → ZMod p, ‖Svec p m c‖ ^ (2 * m) : ℝ) : ℂ) =
        ∑ xy : (Fin m → ZMod p) × (Fin m → ZMod p),
          if (∀ j : Fin m, ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) = ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1))
          then ((p : ℂ) ^ m) else 0 := by
    rw [Complex.ofReal_sum]
    simp_rw [hnorm_eq, hS_pow, hS_conj_pow, Fintype.sum_mul_sum]
    have hprod_sum :
        (∑ c : Fin m → ZMod p, ∑ x : Fin m → ZMod p, ∑ y : Fin m → ZMod p,
          eZMod p (∑ j : Fin m, c j * ∑ i : Fin m, x i ^ ((j : ℕ) + 1)) *
          eZMod p (-(∑ j : Fin m, c j * ∑ i : Fin m, y i ^ ((j : ℕ) + 1)))) =
        ∑ c : Fin m → ZMod p, ∑ xy : (Fin m → ZMod p) × (Fin m → ZMod p),
          eZMod p (∑ j : Fin m, c j * ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1)) *
          eZMod p (-(∑ j : Fin m, c j * ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1))) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      exact (Fintype.sum_prod_type (fun xy : (Fin m → ZMod p) × (Fin m → ZMod p) =>
        eZMod p (∑ j : Fin m, c j * ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1)) *
        eZMod p (-(∑ j : Fin m, c j * ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1))))).symm
    rw [hprod_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hprod :
        ∑ c : Fin m → ZMod p,
          eZMod p (∑ j : Fin m, c j * ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1)) *
          eZMod p (-(∑ j : Fin m, c j * ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1))) =
        ∏ j : Fin m, ∑ a : ZMod p,
          eZMod p ((∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) - ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1)) * a) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← eZMod_add, ← eZMod_sum]
      congr 1
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hprod]
    simp_rw [sum_zmod_eZMod_ortho]
    by_cases hcond : ∀ j : Fin m, ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) = ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1)
    · rw [if_pos hcond]
      have hall : ∀ j : Fin m,
          (if ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) - ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1) = 0 then (p : ℂ) else 0) = (p : ℂ) := by
        intro j
        rw [if_pos (sub_eq_zero.mpr (hcond j))]
      simp [hall]
    · rw [if_neg hcond]
      push_neg at hcond
      obtain ⟨j0, hj0⟩ := hcond
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      rw [if_neg (sub_ne_zero.mpr hj0)]
  have hsumR :
      ∑ c : Fin m → ZMod p, ‖Svec p m c‖ ^ (2 * m) =
        ((Finset.univ.filter (fun xy : (Fin m → ZMod p) × (Fin m → ZMod p) =>
          ∀ j : Fin m, ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) = ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1))).card : ℝ) *
        (p : ℝ) ^ m := by
    have hre := congrArg Complex.re hsumC
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    have hterm : ∀ xy : (Fin m → ZMod p) × (Fin m → ZMod p),
        (if ∀ j : Fin m, ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) = ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1)
          then ((p : ℂ) ^ m) else 0).re =
        if ∀ j : Fin m, ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) = ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1)
          then (p : ℝ) ^ m else 0 := by
      intro xy
      split_ifs <;> norm_cast
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsumR]
  have hcard :
      (Finset.univ.filter (fun xy : (Fin m → ZMod p) × (Fin m → ZMod p) =>
        ∀ j : Fin m, ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) = ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1))).card ≤
      m.factorial * p ^ m := by
    let img := (Finset.univ : Finset ((Fin m → ZMod p) × Equiv.Perm (Fin m))).image
      (fun xσ => (xσ.1, xσ.1 ∘ xσ.2))
    have hsub :
        Finset.univ.filter (fun xy : (Fin m → ZMod p) × (Fin m → ZMod p) =>
          ∀ j : Fin m, ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) = ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1)) ⊆ img := by
      intro xy hxy
      have hcond := (Finset.mem_filter.mp hxy).2
      have hex : ∃ σ : Equiv.Perm (Fin m), xy.2 = xy.1 ∘ σ := by
        interval_cases m
        · exact power_sums_eq_imp_perm_2 h2ne xy.1 xy.2
            (by simpa using hcond ⟨0, by decide⟩) (by simpa using hcond ⟨1, by decide⟩)
        · exact power_sums_eq_imp_perm_3 h2ne (h3ne (by decide)) xy.1 xy.2
            (by simpa using hcond ⟨0, by decide⟩) (by simpa using hcond ⟨1, by decide⟩)
            (by simpa using hcond ⟨2, by decide⟩)
        · exact power_sums_eq_imp_perm_4 h2ne (h3ne (by decide)) xy.1 xy.2
            (by simpa using hcond ⟨0, by decide⟩) (by simpa using hcond ⟨1, by decide⟩)
            (by simpa using hcond ⟨2, by decide⟩) (by simpa using hcond ⟨3, by decide⟩)
      obtain ⟨σ, hσ⟩ := hex
      exact Finset.mem_image.mpr ⟨(xy.1, σ), Finset.mem_univ _, Prod.ext rfl hσ.symm⟩
    calc
      _ ≤ img.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset ((Fin m → ZMod p) × Equiv.Perm (Fin m))).card := Finset.card_image_le
      _ = m.factorial * p ^ m := by
            simp [Fintype.card_perm, ZMod.card, mul_comm]
  have hcardR :
      ((Finset.univ.filter (fun xy : (Fin m → ZMod p) × (Fin m → ZMod p) =>
        ∀ j : Fin m, ∑ i : Fin m, xy.1 i ^ ((j : ℕ) + 1) = ∑ i : Fin m, xy.2 i ^ ((j : ℕ) + 1))).card : ℝ) ≤
      (m.factorial : ℝ) * (p : ℝ) ^ m := by exact_mod_cast hcard
  calc
    _ ≤ ((m.factorial : ℝ) * (p : ℝ) ^ m) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = (m.factorial : ℝ) * (p : ℝ) ^ (2 * m) := by rw [mul_assoc, ← pow_add, two_mul]

lemma sumZMod_linear_eq_zero {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) (hf : f.natDegree = 1) :
    sumZMod p f = 0 := by
  have hne : f.coeff 1 ≠ 0 := by
    rw [← hf]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0] at hf; simp at hf)
  have heval : ∀ x : ZMod p, f.eval x = f.coeff 1 * x + f.coeff 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range, hf]
    simp [Finset.sum_range_succ, add_comm]
  unfold sumZMod
  simp_rw [heval, eZMod_add, ← Finset.sum_mul]
  rw [sum_zmod_eZMod_eq_zero hne, zero_mul]

lemma mordell_prime_bound {p : ℕ} [Fact p.Prime] {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (hmp : m < p)
    (f : Polynomial (ZMod p)) (hf : f.natDegree = m) :
    ‖sumZMod p f‖ ≤ 4 * (p : ℝ) ^ (1 - 1 / (m : ℝ)) := by
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    rw [sumZMod_linear_eq_zero f hf, norm_zero]
    positivity
  have hm2 : 2 ≤ m := by omega
  have hp_prime : p.Prime := Fact.out
  have hlead : f.coeff m ≠ 0 := by
    rw [← hf]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, Polynomial.natDegree_zero] at hf; omega)
  have hm_zmod_ne : (m : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h
    have hle : p ≤ m := Nat.le_of_dvd (by omega) hd
    omega
  let cOf : (ZMod p)ˣ × ZMod p → (Fin m → ZMod p) := fun uv j =>
    (f.comp (Polynomial.C (uv.1 : ZMod p) * Polynomial.X + Polynomial.C uv.2)).coeff ((j : ℕ) + 1)
  have hcomp_deg : ∀ u : (ZMod p)ˣ, ∀ v : ZMod p,
      (f.comp (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v)).natDegree ≤ m := by
    intro u v
    calc
      (f.comp (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v)).natDegree
          ≤ f.natDegree * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ m * 1 := by
        rw [hf]
        have hlin : (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v).natDegree ≤ 1 := by
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans (Polynomial.natDegree_mul_le) (by simp)) (by simp))
        exact Nat.mul_le_mul_left m hlin
      _ = m := mul_one m
  have hS_eq : ∀ uv : (ZMod p)ˣ × ZMod p, ‖Svec p m (cOf uv)‖ = ‖sumZMod p f‖ := by
    intro uv
    rcases uv with ⟨u, v⟩
    let g := f.comp (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v)
    have hsub : Svec p m (cOf (u, v)) = sumZMod p (g - Polynomial.C (g.coeff 0)) := by
      unfold Svec sumZMod
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      have hgeval : g.eval x = g.coeff 0 + ∑ j : Fin m, g.coeff ((j : ℕ) + 1) * x ^ ((j : ℕ) + 1) := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hcomp_deg u v) (Nat.lt_succ_self m))]
        rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
        congr 1
        exact (Fin.sum_univ_eq_sum_range (fun k => g.coeff (k + 1) * x ^ (k + 1)) m).symm
      simp [cOf, g, Polynomial.eval_sub, Polynomial.eval_C, hgeval]
    rw [hsub, norm_sumZMod_sub_C, norm_sumZMod_comp_affine]
  have hcoeff_m : ∀ (u : (ZMod p)ˣ) (v : ZMod p),
      (f.comp (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v)).coeff m =
        f.coeff m * (u : ZMod p) ^ m ∧
      (f.comp (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v)).coeff (m - 1) =
        (m : ZMod p) * f.coeff m * (u : ZMod p) ^ (m - 1) * v + f.coeff (m - 1) * (u : ZMod p) ^ (m - 1) := by
    intro u v
    have hf_expand : f = ∑ k ∈ Finset.range (m + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
      have h := Polynomial.as_sum_range_C_mul_X_pow f
      rw [hf] at h
      exact h
    let L := Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v
    have hcomp_eq : f.comp L = ∑ k ∈ Finset.range (m + 1), Polynomial.C (f.coeff k) * L ^ k := by
      conv_lhs => rw [hf_expand]
      simp [Polynomial.sum_comp, Polynomial.C_mul_X_pow_eq_monomial]
    interval_cases m
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcomp_eq
      rw [hcomp_eq]
      dsimp only [L]
      have hexp :
          Polynomial.C (f.coeff 0) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 0 +
          Polynomial.C (f.coeff 1) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 1 +
          Polynomial.C (f.coeff 2) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 2 =
          Polynomial.C (f.coeff 2 * (u : ZMod p) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (2 * f.coeff 2 * (u : ZMod p) * v + f.coeff 1 * (u : ZMod p)) * Polynomial.X +
          Polynomial.C (f.coeff 0 + f.coeff 1 * v + f.coeff 2 * v ^ 2) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      rw [hexp]
      constructor
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]; norm_num
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcomp_eq
      rw [hcomp_eq]
      dsimp only [L]
      have hexp :
          Polynomial.C (f.coeff 0) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 0 +
          Polynomial.C (f.coeff 1) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 1 +
          Polynomial.C (f.coeff 2) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 2 +
          Polynomial.C (f.coeff 3) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 3 =
          Polynomial.C (f.coeff 3 * (u : ZMod p) ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C (3 * f.coeff 3 * (u : ZMod p) ^ 2 * v + f.coeff 2 * (u : ZMod p) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * f.coeff 3 * (u : ZMod p) * v ^ 2 + 2 * f.coeff 2 * (u : ZMod p) * v + f.coeff 1 * (u : ZMod p)) * Polynomial.X +
          Polynomial.C (f.coeff 0 + f.coeff 1 * v + f.coeff 2 * v ^ 2 + f.coeff 3 * v ^ 3) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      rw [hexp]
      constructor
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]; norm_num
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcomp_eq
      rw [hcomp_eq]
      dsimp only [L]
      have hexp :
          Polynomial.C (f.coeff 0) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 0 +
          Polynomial.C (f.coeff 1) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 1 +
          Polynomial.C (f.coeff 2) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 2 +
          Polynomial.C (f.coeff 3) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 3 +
          Polynomial.C (f.coeff 4) * (Polynomial.C (u : ZMod p) * Polynomial.X + Polynomial.C v) ^ 4 =
          Polynomial.C (f.coeff 4 * (u : ZMod p) ^ 4) * Polynomial.X ^ 4 +
          Polynomial.C (4 * f.coeff 4 * (u : ZMod p) ^ 3 * v + f.coeff 3 * (u : ZMod p) ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C (6 * f.coeff 4 * (u : ZMod p) ^ 2 * v ^ 2 + 3 * f.coeff 3 * (u : ZMod p) ^ 2 * v + f.coeff 2 * (u : ZMod p) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (4 * f.coeff 4 * (u : ZMod p) * v ^ 3 + 3 * f.coeff 3 * (u : ZMod p) * v ^ 2 + 2 * f.coeff 2 * (u : ZMod p) * v + f.coeff 1 * (u : ZMod p)) * Polynomial.X +
          Polynomial.C (f.coeff 0 + f.coeff 1 * v + f.coeff 2 * v ^ 2 + f.coeff 3 * v ^ 3 + f.coeff 4 * v ^ 4) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      rw [hexp]
      constructor
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]; norm_num
  have hfiber : ∀ c : Fin m → ZMod p,
      (Finset.univ.filter (fun uv : (ZMod p)ˣ × ZMod p => cOf uv = c)).card ≤ m := by
    intro c
    let a0 : ZMod p := c ⟨m - 1, by omega⟩ / f.coeff m
    let q : Polynomial (ZMod p) := Polynomial.X ^ m - Polynomial.C a0
    have hq_ne : q ≠ 0 := by
      intro h0
      have hc := congrArg (fun r : Polynomial (ZMod p) => r.coeff m) h0
      simp only [q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_C,
        Polynomial.coeff_zero] at hc
      rw [ite_eq_right (fun h : m = 0 => by omega)] at hc
      simp at hc
    have hq_deg : q.natDegree ≤ m := by
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    have hinj : Set.InjOn (fun uv : (ZMod p)ˣ × ZMod p => (uv.1 : ZMod p))
        (Finset.univ.filter (fun uv : (ZMod p)ˣ × ZMod p => cOf uv = c) : Set ((ZMod p)ˣ × ZMod p)) := by
      intro uv1 huv1 uv2 huv2 hu_eq
      have h1 : cOf uv1 = c := (Finset.mem_filter.mp huv1).2
      have h2 : cOf uv2 = c := (Finset.mem_filter.mp huv2).2
      have hu : uv1.1 = uv2.1 := Units.ext hu_eq
      have hcm1 := congrFun (h1.trans h2.symm) ⟨m - 2, by omega⟩
      have hidx : m - 2 + 1 = m - 1 := by omega
      dsimp only [cOf] at hcm1
      rw [hidx] at hcm1
      rw [(hcoeff_m uv1.1 uv1.2).2, (hcoeff_m uv2.1 uv2.2).2, hu] at hcm1
      have hv_mul : ((m : ZMod p) * f.coeff m * (uv2.1 : ZMod p) ^ (m - 1)) * uv1.2 =
          ((m : ZMod p) * f.coeff m * (uv2.1 : ZMod p) ^ (m - 1)) * uv2.2 := by
        linear_combination hcm1
      have hcoef_ne : (m : ZMod p) * f.coeff m * (uv2.1 : ZMod p) ^ (m - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hm_zmod_ne hlead) (pow_ne_zero _ uv2.1.ne_zero)
      have hv : uv1.2 = uv2.2 := mul_left_cancel₀ hcoef_ne hv_mul
      exact Prod.ext hu hv
    have himg_sub :
        (Finset.univ.filter (fun uv : (ZMod p)ˣ × ZMod p => cOf uv = c)).image (fun uv => (uv.1 : ZMod p)) ⊆
          q.roots.toFinset := by
      intro x hx
      obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hx
      have hc_eq : cOf uv = c := (Finset.mem_filter.mp huv).2
      have hcm := congrFun hc_eq ⟨m - 1, by omega⟩
      have hidx : m - 1 + 1 = m := by omega
      dsimp only [cOf] at hcm
      rw [hidx, (hcoeff_m uv.1 uv.2).1] at hcm
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
      simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero, a0]
      rw [← hcm, mul_div_cancel_left₀ _ hlead]
    calc
      (Finset.univ.filter (fun uv : (ZMod p)ˣ × ZMod p => cOf uv = c)).card
          = ((Finset.univ.filter (fun uv : (ZMod p)ˣ × ZMod p => cOf uv = c)).image (fun uv => (uv.1 : ZMod p))).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card himg_sub
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ m := hq_deg
  have horbit :
      ((Fintype.card ((ZMod p)ˣ × ZMod p) : ℕ) : ℝ) * ‖sumZMod p f‖ ^ (2 * m) ≤
        (m : ℝ) * ∑ c : Fin m → ZMod p, ‖Svec p m c‖ ^ (2 * m) := by
    have hlhs :
        ((Fintype.card ((ZMod p)ˣ × ZMod p) : ℕ) : ℝ) * ‖sumZMod p f‖ ^ (2 * m) =
          ∑ uv : (ZMod p)ˣ × ZMod p, ‖Svec p m (cOf uv)‖ ^ (2 * m) := by
      simp_rw [hS_eq]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs]
    rw [← Finset.sum_fiberwise_of_maps_to (g := cOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have hconst : ∑ uv ∈ Finset.univ.filter (fun uv => cOf uv = c), ‖Svec p m (cOf uv)‖ ^ (2 * m) =
        ((Finset.univ.filter (fun uv => cOf uv = c)).card : ℝ) * ‖Svec p m c‖ ^ (2 * m) := by
      have h1 : ∀ uv ∈ Finset.univ.filter (fun uv => cOf uv = c),
          ‖Svec p m (cOf uv)‖ ^ (2 * m) = ‖Svec p m c‖ ^ (2 * m) := by
        intro uv huv; rw [(Finset.mem_filter.mp huv).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber c) (by positivity)
  have hcard_uv : Fintype.card ((ZMod p)ˣ × ZMod p) = (p - 1) * p := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime hp_prime, ZMod.card]
  have hbound_pow : ‖sumZMod p f‖ ^ (2 * m) ≤ (4 * (p : ℝ) ^ (1 - 1 / (m : ℝ))) ^ (2 * m) := by
    have h1 := le_trans horbit (mul_le_mul_of_nonneg_left (sum_Svec_pow_2m hm2 hm4 hmp) (Nat.cast_nonneg m))
    rw [hcard_uv] at h1
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp2 : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
      have h3 : 3 ≤ p := by omega
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
      rw [hcast]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
      linarith
    have hcoeff_le : (2 * m * m.factorial : ℝ) ≤ (4 : ℝ) ^ (2 * m) := by
      interval_cases m <;> norm_num [Nat.factorial]
    have hp_pow_eq : ((p : ℝ) ^ (1 - 1 / (m : ℝ))) ^ (2 * m) = (p : ℝ) ^ (2 * m - 2) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (1 - 1 / (m : ℝ))), ← Real.rpow_mul hpR.le]
      have hmR : (m : ℝ) ≠ 0 := by positivity
      have hexp : (1 - 1 / (m : ℝ)) * ((2 * m : ℕ) : ℝ) = ((2 * m - 2 : ℕ) : ℝ) := by
        have hsub : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]
          push_cast; ring
        rw [hsub]
        push_cast
        field_simp [hmR]
      rw [hexp, Real.rpow_natCast]
    rw [mul_pow, hp_pow_eq]
    have hpsq_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    have hmul_p2 : (p : ℝ) ^ 2 / 2 * ‖sumZMod p f‖ ^ (2 * m) ≤
        ((m : ℝ) * (m.factorial : ℝ)) * (p : ℝ) ^ (2 * m) := by
      have hleft : (p : ℝ) ^ 2 / 2 ≤ (((p - 1) * p : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_right hleft (by positivity))
        (by simpa [mul_assoc] using h1)
    have hpow_split : (p : ℝ) ^ (2 * m) = (p : ℝ) ^ 2 * (p : ℝ) ^ (2 * m - 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow_split] at hmul_p2
    have hdiv : ‖sumZMod p f‖ ^ (2 * m) ≤ (2 * m * m.factorial : ℝ) * (p : ℝ) ^ (2 * m - 2) := by
      nlinarith
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hcoeff_le (by positivity))
  exact le_of_pow_le_pow_left₀ (by omega : 2 * m ≠ 0) (by positivity) hbound_pow

/-! ### Section 2B: Hua prime-power induction and composite Hua bound -/

lemma poly_deg_le4_eval (f : Polynomial ℤ) (hf : f.natDegree ≤ 4) (x : ℤ) :
    f.eval x = f.coeff 0 + f.coeff 1 * x + f.coeff 2 * x ^ 2 + f.coeff 3 * x ^ 3 + f.coeff 4 * x ^ 4 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  simp [Finset.sum_range_succ]

lemma poly_deg_le4_deriv_eval (f : Polynomial ℤ) (hf : f.natDegree ≤ 4) (x : ℤ) :
    f.derivative.eval x = f.coeff 1 + 2 * f.coeff 2 * x + 3 * f.coeff 3 * x ^ 2 + 4 * f.coeff 4 * x ^ 3 := by
  have hdeg : f.derivative.natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_derivative_le f) (by omega)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  simp [Finset.sum_range_succ, Polynomial.coeff_derivative]
  ring

lemma poly_deg_le4_taylor (f : Polynomial ℤ) (hf : f.natDegree ≤ 4) (y h : ℤ) :
    f.eval (y + h) = f.eval y + f.derivative.eval y * h +
      (f.coeff 2 + 3 * f.coeff 3 * y + 6 * f.coeff 4 * y ^ 2) * h ^ 2 +
      (f.coeff 3 + 4 * f.coeff 4 * y) * h ^ 3 + f.coeff 4 * h ^ 4 := by
  rw [poly_deg_le4_eval f hf (y + h), poly_deg_le4_eval f hf y, poly_deg_le4_deriv_eval f hf y]
  ring

def nonconstCoprime (p d : ℕ) (f : Polynomial ℤ) : Prop :=
  ∃ j ∈ Finset.Icc 1 d, ¬ ((p : ℤ) ∣ f.coeff j)

noncomputable def derivValExp (p : ℕ) (f : Polynomial ℤ) : ℕ :=
  if ∀ j ∈ Finset.range 4, ((p ^ 2 : ℤ) ∣ f.derivative.coeff j) then 2
  else if ∀ j ∈ Finset.range 4, ((p : ℤ) ∣ f.derivative.coeff j) then 1
  else 0

noncomputable def strippedDeriv (p : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range 4, Polynomial.C (f.derivative.coeff j / (p ^ derivValExp p f : ℤ)) * Polynomial.X ^ j

noncomputable def Mdeg (p : ℕ) (f : Polynomial ℤ) : ℕ :=
  ((strippedDeriv p f).map (Int.castRingHom (ZMod p))).natDegree

lemma derivValExp_props {p d : ℕ} (hp : p.Prime) (hd3 : 3 ≤ d) (hd4 : d ≤ 4)
    (f : Polynomial ℤ) (hf : f.natDegree ≤ d) (hnc : nonconstCoprime p d f) :
    p ^ derivValExp p f ≤ d ∧
    (∀ j : ℕ, ((p ^ derivValExp p f : ℤ) ∣ f.derivative.coeff j)) ∧
    f.derivative = Polynomial.C (p ^ derivValExp p f : ℤ) * strippedDeriv p f ∧
    (strippedDeriv p f).natDegree ≤ d - 1 ∧
    ((strippedDeriv p f).map (Int.castRingHom (ZMod p))) ≠ 0 := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd_deg : f.derivative.natDegree ≤ d - 1 :=
    le_trans (Polynomial.natDegree_derivative_le f) (by omega)
  have hzero_hi : ∀ j : ℕ, d - 1 < j → f.derivative.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd_deg hj)
  have hpow_le : p ^ derivValExp p f ≤ d := by
    obtain ⟨j0, hj0, hndvd⟩ := hnc
    have hj0_1 : 1 ≤ j0 := (Finset.mem_Icc.mp hj0).1
    have hj0_d : j0 ≤ d := (Finset.mem_Icc.mp hj0).2
    have hcoeff : f.derivative.coeff (j0 - 1) = (j0 : ℤ) * f.coeff j0 := by
      rw [Polynomial.coeff_derivative]
      have h1 : j0 - 1 + 1 = j0 := by omega
      have h2 : ((j0 - 1 : ℕ) : ℤ) + 1 = (j0 : ℤ) := by omega
      rw [h1, h2, mul_comm]
    have hj0_lt4 : j0 - 1 ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
    unfold derivValExp
    split_ifs with h2 h1
    · have hd2 : (p ^ 2 : ℤ) ∣ (j0 : ℤ) * f.coeff j0 := by rw [← hcoeff]; exact h2 (j0 - 1) hj0_lt4
      have hcop : IsCoprime (p ^ 2 : ℤ) (f.coeff j0) :=
        (hp_int.coprime_iff_not_dvd.mpr hndvd).pow_left
      have hdj : (p ^ 2 : ℤ) ∣ (j0 : ℤ) := hcop.dvd_of_dvd_mul_right hd2
      have hdjN : p ^ 2 ∣ j0 := Int.natCast_dvd_natCast.mp (by simpa using hdj)
      exact le_trans (Nat.le_of_dvd (by omega) hdjN) hj0_d
    · have hd1 : (p : ℤ) ∣ (j0 : ℤ) * f.coeff j0 := by rw [← hcoeff]; exact h1 (j0 - 1) hj0_lt4
      have hdj : (p : ℤ) ∣ (j0 : ℤ) := (hp_int.dvd_or_dvd hd1).resolve_right hndvd
      have hdjN : p ∣ j0 := Int.natCast_dvd_natCast.mp hdj
      exact le_trans (by simpa using Nat.le_of_dvd (by omega) hdjN) hj0_d
    · simp; omega
  have hdvd_all : ∀ j : ℕ, ((p ^ derivValExp p f : ℤ) ∣ f.derivative.coeff j) := by
    intro j
    by_cases hj : j < 4
    · unfold derivValExp
      split_ifs with h2 h1
      · exact h2 j (Finset.mem_range.mpr hj)
      · simpa using h1 j (Finset.mem_range.mpr hj)
      · simp
    · rw [hzero_hi j (by omega)]
      exact dvd_zero _
  have hstrip_coeff : ∀ j : ℕ, (strippedDeriv p f).coeff j =
      if j < 4 then f.derivative.coeff j / (p ^ derivValExp p f : ℤ) else 0 := by
    intro j
    unfold strippedDeriv
    split_ifs with hj
    · interval_cases j <;>
        (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]; norm_num)
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      have h3 : j ≠ 3 := by omega
      simp [h0, h1, h2, h3]
  have hderiv_eq : f.derivative = Polynomial.C (p ^ derivValExp p f : ℤ) * strippedDeriv p f := by
    ext j
    rw [Polynomial.coeff_C_mul, hstrip_coeff j]
    split_ifs with hj
    · exact (Int.mul_ediv_cancel' (hdvd_all j)).symm
    · rw [mul_zero, hzero_hi j (by omega)]
  have hg_deg : (strippedDeriv p f).natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hstrip_coeff j]
    split_ifs with hj4
    · rw [hzero_hi j hj, Int.zero_ediv]
    · rfl
  have hg_ne : ((strippedDeriv p f).map (Int.castRingHom (ZMod p))) ≠ 0 := by
    intro h0
    have hall : ∀ j ∈ Finset.range 4, (p : ℤ) ∣ (strippedDeriv p f).coeff j := by
      intro j _
      have hc := congrArg (fun r : Polynomial (ZMod p) => r.coeff j) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
      exact hc
    have hnext : ∀ j ∈ Finset.range 4, (p ^ (derivValExp p f + 1) : ℤ) ∣ f.derivative.coeff j := by
      intro j hj
      have hj4 : j < 4 := Finset.mem_range.mp hj
      have h1 := hall j hj
      rw [hstrip_coeff j] at h1
      simp only [hj4, ite_true] at h1
      obtain ⟨q, hq⟩ := h1
      refine ⟨q, ?_⟩
      have heq := Int.mul_ediv_cancel' (hdvd_all j)
      rw [hq] at heq
      rw [← heq, pow_succ]
      ring
    unfold derivValExp at hnext hpow_le
    split_ifs at hnext hpow_le with h2 h1
    · have hp3 : p ^ 3 ≤ d := by
        obtain ⟨j0, hj0, hndvd⟩ := hnc
        have hj0_1 : 1 ≤ j0 := (Finset.mem_Icc.mp hj0).1
        have hj0_d : j0 ≤ d := (Finset.mem_Icc.mp hj0).2
        have hcoeff : f.derivative.coeff (j0 - 1) = (j0 : ℤ) * f.coeff j0 := by
          rw [Polynomial.coeff_derivative]
          have h1' : j0 - 1 + 1 = j0 := by omega
          have h2' : ((j0 - 1 : ℕ) : ℤ) + 1 = (j0 : ℤ) := by omega
          rw [h1', h2', mul_comm]
        have hd3' : (p ^ 3 : ℤ) ∣ (j0 : ℤ) * f.coeff j0 := by
          rw [← hcoeff]; exact hnext (j0 - 1) (Finset.mem_range.mpr (by omega))
        have hcop : IsCoprime (p ^ 3 : ℤ) (f.coeff j0) :=
          (hp_int.coprime_iff_not_dvd.mpr hndvd).pow_left
        have hdjN : p ^ 3 ∣ j0 := Int.natCast_dvd_natCast.mp (by simpa using hcop.dvd_of_dvd_mul_right hd3')
        exact le_trans (Nat.le_of_dvd (by omega) hdjN) hj0_d
      have hp2 : 2 ≤ p := hp.two_le
      have : 8 ≤ p ^ 3 := by nlinarith [pow_le_pow_left₀ (by decide : 0 ≤ 2) hp2 3]
      omega
    · exact h2 hnext
    · exact h1 (by simpa using hnext)
  exact ⟨hpow_le, hdvd_all, hderiv_eq, hg_deg, hg_ne⟩

lemma sum_range_mul_eC_periodic {q m : ℕ} (hq : 0 < q) (f : Polynomial ℤ) :
    (∑ u ∈ Finset.range (q * m), eC (((f.eval (u : ℤ) : ℤ) : ℝ) / (q : ℝ))) =
      (m : ℂ) * completeSum q f := by
  unfold completeSum
  have hsplit :
      (∑ u ∈ Finset.range (q * m), eC (((f.eval (u : ℤ) : ℤ) : ℝ) / (q : ℝ))) =
      ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range q,
        eC (((f.eval ((r : ℤ) + (q : ℤ) * (k : ℤ)) : ℤ) : ℝ) / (q : ℝ)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun u _ => (u / q, Nat.mod u q)) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul hq).mpr (by simpa [mul_comm] using Finset.mem_range.mp hu),
        nat_mod_lt u hq⟩
    · intro u1 _ u2 _ heq
      have h1 : u1 / q = u2 / q := congrArg Prod.fst heq
      have h2 : Nat.mod u1 q = Nat.mod u2 q := congrArg Prod.snd heq
      have hr1 := nat_div_add_mod u1 q
      have hr2 := nat_div_add_mod u2 q
      rw [← hr1, ← hr2, h1, h2]
    · intro kr hkr
      rcases kr with ⟨k, r⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hkr
      refine ⟨r + q * k, Finset.mem_range.mpr ?_, ?_⟩
      · have : r + q * k < q + q * k := by omega
        have h2 : q + q * k = q * (k + 1) := by ring
        have h3 : q * (k + 1) ≤ q * m := Nat.mul_le_mul_left q hkr.1
        omega
      · ext
        · dsimp; rw [add_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hkr.2, add_zero]
        · dsimp; rw [add_comm, nat_mul_add_mod, nat_mod_eq_of_lt hkr.2]
    · intro u _
      dsimp
      have hr : u = Nat.mod u q + q * (u / q) := by
        have h := nat_div_add_mod u q; omega
      congr 4
      exact_mod_cast hr
  rw [hsplit]
  have hconst : ∀ k ∈ Finset.range m,
      (∑ r ∈ Finset.range q, eC (((f.eval ((r : ℤ) + (q : ℤ) * (k : ℤ)) : ℤ) : ℝ) / (q : ℝ))) =
      ∑ r ∈ Finset.range q, eC (((f.eval (r : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
    intro k _
    refine Finset.sum_congr rfl fun r _ => ?_
    apply eC_div_eq_of_dvd hq
    apply poly_eval_sub_dvd_of_dvd f
    exact ⟨(k : ℤ), by ring⟩
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma hua_prime_power_bound {p d : ℕ} (hp : p.Prime) (hd3 : 3 ≤ d) (hd4 : d ≤ 4) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ f : Polynomial ℤ, f.natDegree ≤ d → nonconstCoprime p d f →
        ‖completeSum (p ^ k) f‖ ≤
          (max 1 (Mdeg p f) : ℝ) * ((d ^ 5 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 f hf hnc
    have hprops := derivValExp_props hp hd3 hd4 f hf hnc
    obtain ⟨hpt_le, hdvd_all, hderiv_eq, hg_deg, hg_ne⟩ := hprops
    set t := derivValExp p f
    set g := strippedDeriv p f
    have hp_pos : 0 < p := hp.pos
    have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
    have hM1 : (1 : ℝ) ≤ (max 1 (Mdeg p f) : ℝ) := by exact_mod_cast le_max_left 1 (Mdeg p f)
    -- Base case: k <= 2 * t + 1
    by_cases hbase : k ≤ 2 * t + 1
    · by_cases hpd : p ≤ d
      · have ht2 : t ≤ 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          by_contra ht3
          have : 8 ≤ p ^ t := le_trans (by decide : 8 ≤ 2 ^ 3)
            (le_trans (Nat.pow_le_pow_left hp2 3) (Nat.pow_le_pow_right hp_pos (by omega)))
          omega
        have hpk_le : p ^ k ≤ d ^ 5 := by
          calc p ^ k ≤ d ^ k := Nat.pow_le_pow_left hpd k
            _ ≤ d ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        have htriv : ‖completeSum (p ^ k) f‖ ≤ ((p ^ k : ℕ) : ℝ) := by
          unfold completeSum
          calc ‖∑ x ∈ Finset.range (p ^ k), eC (((f.eval (x : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖
              ≤ ∑ x ∈ Finset.range (p ^ k), ‖eC (((f.eval (x : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖ := norm_sum_le _ _
            _ = ((p ^ k : ℕ) : ℝ) := by simp [norm_eC]
        have h1le : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          apply Real.one_le_rpow (by exact_mod_cast hpk_pos)
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
          have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hd1
          linarith
        have hpkR : ((p ^ k : ℕ) : ℝ) ≤ ((d ^ 5 : ℕ) : ℝ) := by exact_mod_cast hpk_le
        calc ‖completeSum (p ^ k) f‖ ≤ ((p ^ k : ℕ) : ℝ) := htriv
          _ ≤ ((d ^ 5 : ℕ) : ℝ) := hpkR
          _ = 1 * ((d ^ 5 : ℕ) : ℝ) * 1 := by ring
          _ ≤ (max 1 (Mdeg p f) : ℝ) * ((d ^ 5 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
                have h5 : (0 : ℝ) ≤ ((d ^ 5 : ℕ) : ℝ) := by positivity
                have h12 : (1 : ℝ) ≤ (max 1 (Mdeg p f) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) :=
                  one_le_mul_of_one_le_of_one_le hM1 h1le
                calc 1 * ((d ^ 5 : ℕ) : ℝ) * 1 = ((d ^ 5 : ℕ) : ℝ) * 1 := by ring
                  _ ≤ ((d ^ 5 : ℕ) : ℝ) * ((max 1 (Mdeg p f) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ))) :=
                      mul_le_mul_of_nonneg_left h12 h5
                  _ = _ := by ring
      · -- p > d: hence t = 0 and k = 1, apply Mordell!
        have hp_gt_d : d < p := not_le.mp hpd
        have ht0 : t = 0 := by
          by_contra htnz
          have : p ≤ p ^ t := Nat.le_self_pow htnz p
          omega
        have hk_eq1 : k = 1 := by omega
        subst hk_eq1
        simp only [pow_one]
        rw [completeSum_eq_sumZMod]
        set fp := f.map (Int.castRingHom (ZMod p))
        have hfp_deg_le : fp.natDegree ≤ d := le_trans Polynomial.natDegree_map_le hf
        have hfp_deg_pos : 1 ≤ fp.natDegree := by
          obtain ⟨j0, hj0, hndvd⟩ := hnc
          have hj0_1 : 1 ≤ j0 := (Finset.mem_Icc.mp hj0).1
          have hcj : fp.coeff j0 ≠ 0 := by
            rw [Polynomial.coeff_map, eq_intCast]
            intro hz
            exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
          exact le_trans hj0_1 (Polynomial.le_natDegree_of_ne_zero hcj)
        have hmord := mordell_prime_bound hfp_deg_pos (le_trans hfp_deg_le hd4)
          (lt_of_le_of_lt hfp_deg_le hp_gt_d) fp rfl
        have hrpow_mono : (p : ℝ) ^ (1 - 1 / (fp.natDegree : ℝ)) ≤ (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
          have h1 : (1 : ℝ) / (d : ℝ) ≤ 1 / (fp.natDegree : ℝ) := by
            apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < fp.natDegree by omega))
            exact_mod_cast hfp_deg_le
          linarith
        have h4le : (4 : ℝ) ≤ ((d ^ 5 : ℕ) : ℝ) := by
          have : 4 ≤ d ^ 5 := le_trans (by decide : 4 ≤ 3 ^ 5) (Nat.pow_le_pow_left hd3 5)
          exact_mod_cast this
        calc ‖sumZMod p fp‖ ≤ 4 * (p : ℝ) ^ (1 - 1 / (fp.natDegree : ℝ)) := hmord
          _ ≤ 4 * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hrpow_mono (by norm_num)
          _ ≤ 1 * ((d ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
                have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
                nlinarith
          _ ≤ (max 1 (Mdeg p f) : ℝ) * ((d ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
                have h5 : (0 : ℝ) ≤ ((d ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
                nlinarith
    -- Inductive step: k >= 2 * t + 2
    have hk_ge : 2 * t + 2 ≤ k := by omega
    have hkt1_pos : 1 ≤ k - t - 1 := by omega
    -- Step 1: Vanishing when p does not divide g(x)
    have hsplit_sum :
        completeSum (p ^ k) f =
          ∑ μ ∈ (Finset.range p).filter (fun μ : ℕ => (p : ℤ) ∣ g.eval (μ : ℤ)),
            ∑ u ∈ Finset.range (p ^ (k - 1)),
              eC (((f.eval ((μ : ℤ) + (p : ℤ) * (u : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)) := by
      -- First decompose x = y + p^(k - t - 1) * z
      have hdecomp1 :
          completeSum (p ^ k) f =
            ∑ y ∈ Finset.range (p ^ (k - t - 1)),
              ∑ z ∈ Finset.range (p ^ (t + 1)),
                eC (((f.eval ((y : ℤ) + ((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)) := by
        unfold completeSum
        have hpk_mul : p ^ k = p ^ (k - t - 1) * p ^ (t + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpk_mul]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun x _ => (Nat.mod x (p ^ (k - t - 1)), x / p ^ (k - t - 1))) ?_ ?_ ?_ ?_
        · intro x hx
          have hxlt : x < p ^ (k - t - 1) * p ^ (t + 1) := Finset.mem_range.mp hx
          have hpos1 : 0 < p ^ (k - t - 1) := pow_pos hp_pos _
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨nat_mod_lt x hpos1, (Nat.div_lt_iff_lt_mul hpos1).mpr (by simpa [mul_comm] using hxlt)⟩
        · intro x1 _ x2 _ heq
          have h1 : Nat.mod x1 (p ^ (k - t - 1)) = Nat.mod x2 (p ^ (k - t - 1)) := congrArg Prod.fst heq
          have h2 : x1 / p ^ (k - t - 1) = x2 / p ^ (k - t - 1) := congrArg Prod.snd heq
          have hr1 := nat_div_add_mod x1 (p ^ (k - t - 1))
          have hr2 := nat_div_add_mod x2 (p ^ (k - t - 1))
          rw [← hr1, ← hr2, h1, h2]
        · intro yz hyz
          rcases yz with ⟨y, z⟩
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hyz
          have hpos1 : 0 < p ^ (k - t - 1) := pow_pos hp_pos _
          refine ⟨y + p ^ (k - t - 1) * z, Finset.mem_range.mpr ?_, ?_⟩
          · have : y + p ^ (k - t - 1) * z < p ^ (k - t - 1) + p ^ (k - t - 1) * z := by omega
            have h2 : p ^ (k - t - 1) + p ^ (k - t - 1) * z = p ^ (k - t - 1) * (z + 1) := by ring
            have h3 : p ^ (k - t - 1) * (z + 1) ≤ p ^ (k - t - 1) * p ^ (t + 1) :=
              Nat.mul_le_mul_left _ hyz.2
            omega
          · ext
            · dsimp
              rw [add_comm, nat_mul_add_mod, nat_mod_eq_of_lt hyz.1]
            · dsimp
              rw [add_comm, Nat.mul_add_div hpos1, Nat.div_eq_of_lt hyz.1, add_zero]
        · intro x _
          dsimp
          rw [← hpk_mul]
          have hdiv : x = Nat.mod x (p ^ (k - t - 1)) + p ^ (k - t - 1) * (x / p ^ (k - t - 1)) := by
            have h := nat_div_add_mod x (p ^ (k - t - 1)); omega
          congr 4
          exact_mod_cast hdiv
      -- Now evaluate inner sum over z
      have hinner_z : ∀ y : ℕ,
          (∑ z ∈ Finset.range (p ^ (t + 1)),
            eC (((f.eval ((y : ℤ) + ((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))) =
          if (p : ℤ) ∣ g.eval (y : ℤ) then
            ∑ z ∈ Finset.range (p ^ (t + 1)),
              eC (((f.eval ((y : ℤ) + ((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))
          else 0 := by
        intro y
        split_ifs with hy
        · rfl
        · -- Show each term equals eC(f(y)/p^k) * eZMod p (g(y) * z)
          have hterm : ∀ z : ℕ,
              eC (((f.eval ((y : ℤ) + ((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)) =
                eC (((f.eval (y : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)) * eZMod p (((g.eval (y : ℤ) : ℤ) : ZMod p) * (z : ZMod p)) := by
            intro z
            rw [show (((g.eval (y : ℤ) : ℤ) : ZMod p) * (z : ZMod p)) = ((g.eval (y : ℤ) * (z : ℤ) : ℤ) : ZMod p) by push_cast; rfl]
            rw [eZMod_intCast, ← eC_add]
            have hpk_sub : ((f.eval (y : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ) + ((g.eval (y : ℤ) * (z : ℤ) : ℤ) : ℝ) / (p : ℝ) =
                (((f.eval (y : ℤ) + (p ^ (k - 1) : ℤ) * (g.eval (y : ℤ) * (z : ℤ))) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ) := by
              have hpk_eq : ((p ^ k : ℕ) : ℝ) = (p : ℝ) * ((p ^ (k - 1) : ℕ) : ℝ) := by
                have hk' : k = (k - 1) + 1 := by omega
                conv_lhs => rw [hk', pow_succ']
                push_cast; rfl
              have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
              have hpk1R : ((p ^ (k - 1) : ℕ) : ℝ) ≠ 0 := by positivity
              rw [hpk_eq]
              push_cast
              field_simp [hpR, hpk1R]
            rw [hpk_sub]
            apply eC_div_eq_of_dvd hpk_pos
            rw [poly_deg_le4_taylor f (le_trans hf hd4)]
            have hderiv_val : f.derivative.eval (y : ℤ) = (p ^ t : ℤ) * g.eval (y : ℤ) := by
              rw [hderiv_eq, Polynomial.eval_mul, Polynomial.eval_C]
            rw [hderiv_val]
            have hpow_lin : (p ^ t : ℤ) * g.eval (y : ℤ) * (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) =
                (p ^ (k - 1) : ℤ) * (g.eval (y : ℤ) * (z : ℤ)) := by
              push_cast
              have hexp : (p : ℤ) ^ t * (p : ℤ) ^ (k - t - 1) = (p : ℤ) ^ (k - 1) := by
                rw [← pow_add]; congr 1; omega
              linear_combination g.eval (y : ℤ) * (z : ℤ) * hexp
            rw [hpow_lin]
            have h2k : (p ^ k : ℤ) ∣ (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) ^ 2 := by
              rw [mul_pow]
              apply dvd_mul_of_dvd_left
              push_cast
              rw [← pow_mul]
              exact pow_dvd_pow (p : ℤ) (by omega : k ≤ (k - t - 1) * 2)
            have h3k : (p ^ k : ℤ) ∣ (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) ^ 3 := by
              rw [pow_succ]; exact dvd_mul_of_dvd_left h2k _
            have h4k : (p ^ k : ℤ) ∣ (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) ^ 4 := by
              rw [pow_succ]; exact dvd_mul_of_dvd_left h3k _
            have hdiff :
                f.eval (y : ℤ) + (p ^ (k - 1) : ℤ) * (g.eval (y : ℤ) * (z : ℤ)) +
                  (f.coeff 2 + 3 * f.coeff 3 * (y : ℤ) + 6 * f.coeff 4 * (y : ℤ) ^ 2) *
                    (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) ^ 2 +
                  (f.coeff 3 + 4 * f.coeff 4 * (y : ℤ)) * (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) ^ 3 +
                  f.coeff 4 * (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) ^ 4 -
                (f.eval (y : ℤ) + (p ^ (k - 1) : ℤ) * (g.eval (y : ℤ) * (z : ℤ))) =
                (f.coeff 2 + 3 * f.coeff 3 * (y : ℤ) + 6 * f.coeff 4 * (y : ℤ) ^ 2) *
                    (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) ^ 2 +
                  (f.coeff 3 + 4 * f.coeff 4 * (y : ℤ)) * (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) ^ 3 +
                  f.coeff 4 * (((p ^ (k - t - 1) : ℕ) : ℤ) * (z : ℤ)) ^ 4 := by ring
            rw [hdiff]
            push_cast
            exact dvd_add (dvd_add (dvd_mul_of_dvd_right h2k _) (dvd_mul_of_dvd_right h3k _))
              (dvd_mul_of_dvd_right h4k _)
          simp_rw [hterm, ← Finset.mul_sum]
          have hsum_z0 : ∑ z ∈ Finset.range (p ^ (t + 1)), eZMod p (((g.eval (y : ℤ) : ℤ) : ZMod p) * (z : ZMod p)) = 0 := by
            have hmul_p : p ^ (t + 1) = p * p ^ t := by rw [pow_succ']
            rw [hmul_p]
            have hsplit_z :
                ∑ z ∈ Finset.range (p * p ^ t), eZMod p (((g.eval (y : ℤ) : ℤ) : ZMod p) * (z : ZMod p)) =
                  ∑ q ∈ Finset.range (p ^ t), ∑ r ∈ Finset.range p,
                    eZMod p (((g.eval (y : ℤ) : ℤ) : ZMod p) * ((r + p * q : ℕ) : ZMod p)) := by
              rw [← Finset.sum_product']
              refine Finset.sum_bij (fun z _ => (z / p, Nat.mod z p)) ?_ ?_ ?_ ?_
              · intro z hz
                rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
                have hzlt := Finset.mem_range.mp hz
                exact ⟨(Nat.div_lt_iff_lt_mul hp_pos).mpr (by simpa [mul_comm] using hzlt), nat_mod_lt z hp_pos⟩
              · intro z1 _ z2 _ heq
                have h1 : z1 / p = z2 / p := congrArg Prod.fst heq
                have h2 : Nat.mod z1 p = Nat.mod z2 p := congrArg Prod.snd heq
                have hr1 := nat_div_add_mod z1 p
                have hr2 := nat_div_add_mod z2 p
                rw [← hr1, ← hr2, h1, h2]
              · intro qr hqr
                rcases qr with ⟨q, r⟩
                rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hqr
                refine ⟨r + p * q, Finset.mem_range.mpr ?_, ?_⟩
                · have : r + p * q < p + p * q := by omega
                  have h2 : p + p * q = p * (q + 1) := by ring
                  have h3 : p * (q + 1) ≤ p * p ^ t := Nat.mul_le_mul_left p hqr.1
                  omega
                · ext
                  · dsimp; rw [add_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hqr.2, add_zero]
                  · dsimp; rw [add_comm, nat_mul_add_mod, nat_mod_eq_of_lt hqr.2]
              · intro z _
                dsimp
                have hr := nat_div_add_mod z p
                have heqz : z = Nat.mod z p + p * (z / p) := by omega
                rw [← heqz]
            rw [hsplit_z]
            refine Finset.sum_eq_zero fun q _ => ?_
            have hr_eq :
                ∑ r ∈ Finset.range p, eZMod p (((g.eval (y : ℤ) : ℤ) : ZMod p) * ((r + p * q : ℕ) : ZMod p)) =
                  ∑ r : ZMod p, eZMod p (((g.eval (y : ℤ) : ℤ) : ZMod p) * r) := by
              rw [← Finset.sum_coe_sort (Finset.range p)]
              refine Finset.sum_bij (fun r _ => (r.1 : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro a _ b _ hab
                have ha := Finset.mem_range.mp a.2
                have hb := Finset.mem_range.mp b.2
                apply Subtype.ext
                have hval := congrArg ZMod.val hab
                rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
                exact hval
              · intro r _
                exact ⟨⟨r.val, Finset.mem_range.mpr (ZMod.val_lt r)⟩, Finset.mem_univ _, ZMod.natCast_zmod_val r⟩
              · intro r _
                simp
            rw [hr_eq]
            apply sum_zmod_eZMod_eq_zero
            intro hz
            exact hy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
          rw [hsum_z0, mul_zero]
      -- Combine hdecomp1 and hinner_z, then regroup by μ = x mod p!
      rw [hdecomp1]
      rw [Finset.sum_congr rfl (fun y _ => hinner_z y)]
      rw [← Finset.sum_filter]
      -- Notice (p : ℤ) ∣ g.eval y iff (p : ℤ) ∣ g.eval (Nat.mod y p)!
      -- Re-index filtered (y, z) to (μ, u) where x = y + p^(k-t-1) * z = μ + p * u
      rw [← Finset.sum_product', ← Finset.sum_product']
      have hpg_mod : ∀ a b : ℤ, (p : ℤ) ∣ a - b → ((p : ℤ) ∣ g.eval a ↔ (p : ℤ) ∣ g.eval b) := by
        intro a b hab
        have hsub := poly_eval_sub_dvd_of_dvd g hab
        constructor
        · intro ha
          have : g.eval b = g.eval a - (g.eval a - g.eval b) := by ring
          rw [this]; exact dvd_sub ha hsub
        · intro hb
          have : g.eval a = (g.eval a - g.eval b) + g.eval b := by ring
          rw [this]; exact dvd_add hsub hb
      refine Finset.sum_bij (fun yz _ =>
          (Nat.mod yz.1 p, (yz.1 + p ^ (k - t - 1) * yz.2) / p)) ?_ ?_ ?_ ?_
      · intro yz hyz
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hyz
        obtain ⟨⟨hylt, hydiv⟩, hzlt⟩ := hyz
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        refine ⟨⟨nat_mod_lt yz.1 hp_pos, ?_⟩, ?_⟩
        · refine (hpg_mod (yz.1 : ℤ) (Nat.mod yz.1 p : ℤ) ?_).mp hydiv
          refine ⟨((yz.1 / p : ℕ) : ℤ), ?_⟩
          have hd : (p : ℤ) * ((yz.1 / p : ℕ) : ℤ) + (Nat.mod yz.1 p : ℤ) = (yz.1 : ℤ) := by
            exact_mod_cast nat_div_add_mod yz.1 p
          linarith
        · apply (Nat.div_lt_iff_lt_mul hp_pos).mpr
          have hpk_eq : p ^ (k - 1) * p = p ^ (k - t - 1) * p ^ (t + 1) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          rw [hpk_eq]
          have : yz.1 + p ^ (k - t - 1) * yz.2 < p ^ (k - t - 1) + p ^ (k - t - 1) * yz.2 := by omega
          have h2 : p ^ (k - t - 1) + p ^ (k - t - 1) * yz.2 = p ^ (k - t - 1) * (yz.2 + 1) := by ring
          have h3 : p ^ (k - t - 1) * (yz.2 + 1) ≤ p ^ (k - t - 1) * p ^ (t + 1) :=
            Nat.mul_le_mul_left _ hzlt
          omega
      · intro yz1 hyz1 yz2 hyz2 heq
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hyz1 hyz2
        have hmod : Nat.mod yz1.1 p = Nat.mod yz2.1 p := congrArg Prod.fst heq
        have hdiv : (yz1.1 + p ^ (k - t - 1) * yz1.2) / p = (yz2.1 + p ^ (k - t - 1) * yz2.2) / p :=
          congrArg Prod.snd heq
        have hp_dvd_pk : p ∣ p ^ (k - t - 1) := dvd_pow_self p (by omega)
        have hmod_tot : ∀ y z : ℕ, Nat.mod (y + p ^ (k - t - 1) * z) p = Nat.mod y p := by
          intro y z
          obtain ⟨q, hq⟩ := hp_dvd_pk
          rw [hq, mul_assoc, add_comm, nat_mul_add_mod]
        have hx_eq : yz1.1 + p ^ (k - t - 1) * yz1.2 = yz2.1 + p ^ (k - t - 1) * yz2.2 := by
          have h1 := nat_div_add_mod (yz1.1 + p ^ (k - t - 1) * yz1.2) p
          have h2 := nat_div_add_mod (yz2.1 + p ^ (k - t - 1) * yz2.2) p
          rw [hmod_tot] at h1
          rw [hmod_tot] at h2
          rw [← h1, ← h2, hdiv, hmod]
        have hpos1 : 0 < p ^ (k - t - 1) := pow_pos hp_pos _
        have hy_eq : yz1.1 = yz2.1 := by
          have h1 := congrArg (fun n => Nat.mod n (p ^ (k - t - 1))) hx_eq
          rw [add_comm yz1.1, nat_mul_add_mod, nat_mod_eq_of_lt hyz1.1.1, add_comm yz2.1, nat_mul_add_mod, nat_mod_eq_of_lt hyz2.1.1] at h1
          exact h1
        have hz_eq : yz1.2 = yz2.2 := by
          rw [hy_eq] at hx_eq
          have : p ^ (k - t - 1) * yz1.2 = p ^ (k - t - 1) * yz2.2 := by omega
          exact Nat.eq_of_mul_eq_mul_left hpos1 this
        exact Prod.ext hy_eq hz_eq
      · intro μu hμu
        rcases μu with ⟨μ, u⟩
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hμu
        obtain ⟨⟨hμlt, hμdiv⟩, hult⟩ := hμu
        let x := μ + p * u
        have hpos1 : 0 < p ^ (k - t - 1) := pow_pos hp_pos _
        have hxlt : x < p ^ (k - t - 1) * p ^ (t + 1) := by
          have hpk_eq : p ^ (k - t - 1) * p ^ (t + 1) = p * p ^ (k - 1) := by
            rw [← pow_add, ← pow_succ']; congr 1; omega
          rw [hpk_eq]
          have : μ + p * u < p + p * u := by omega
          have h2 : p + p * u = p * (u + 1) := by ring
          have h3 : p * (u + 1) ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p hult
          omega
        refine ⟨(Nat.mod x (p ^ (k - t - 1)), x / p ^ (k - t - 1)), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
          refine ⟨⟨nat_mod_lt x hpos1, ?_⟩, (Nat.div_lt_iff_lt_mul hpos1).mpr (by simpa [mul_comm] using hxlt)⟩
          refine (hpg_mod (μ : ℤ) (Nat.mod x (p ^ (k - t - 1)) : ℤ) ?_).mp hμdiv
          have hp_dvd_pk : p ∣ p ^ (k - t - 1) := dvd_pow_self p (by omega)
          obtain ⟨q, hq⟩ := hp_dvd_pk
          have hmodx := nat_div_add_mod x (p ^ (k - t - 1))
          have hsub : (μ : ℤ) - (Nat.mod x (p ^ (k - t - 1)) : ℤ) =
              (p : ℤ) * ((q * (x / p ^ (k - t - 1)) : ℤ) - (u : ℤ)) := by
            have h1 : p * q * (x / p ^ (k - t - 1)) + Nat.mod x (p ^ (k - t - 1)) = μ + p * u := by
              rw [← hq]; exact hmodx
            push_cast
            have h1Z : (p : ℤ) * (q : ℤ) * ((x / p ^ (k - t - 1) : ℕ) : ℤ) +
                (Nat.mod x (p ^ (k - t - 1)) : ℤ) = (μ : ℤ) + (p : ℤ) * (u : ℤ) := by
              exact_mod_cast h1
            linarith
          exact ⟨_, hsub⟩
        · ext
          · dsimp
            have hp_dvd_pk : p ∣ p ^ (k - t - 1) := dvd_pow_self p (by omega)
            obtain ⟨q, hq⟩ := hp_dvd_pk
            have h1 : Nat.mod (Nat.mod x (p ^ (k - t - 1))) p = Nat.mod x p := by
              have hdiv := nat_div_add_mod x (p ^ (k - t - 1))
              conv_rhs => rw [← hdiv, hq, mul_assoc, nat_mul_add_mod]
              rw [hq]
            rw [h1]
            dsimp [x]
            rw [add_comm, nat_mul_add_mod, nat_mod_eq_of_lt hμlt]
          · dsimp
            have hdiv := nat_div_add_mod x (p ^ (k - t - 1))
            have hxeq : Nat.mod x (p ^ (k - t - 1)) + p ^ (k - t - 1) * (x / p ^ (k - t - 1)) = x := by
              rw [add_comm]; exact hdiv
            rw [hxeq]
            dsimp [x]
            rw [add_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hμlt, add_zero]
      · intro yz _
        dsimp
        have hp_dvd_pk : p ∣ p ^ (k - t - 1) := dvd_pow_self p (by omega)
        obtain ⟨q, hq⟩ := hp_dvd_pk
        have hmod_tot : Nat.mod (yz.1 + p ^ (k - t - 1) * yz.2) p = Nat.mod yz.1 p := by
          rw [hq, mul_assoc, add_comm, nat_mul_add_mod]
        have hxeq : yz.1 + p ^ (k - t - 1) * yz.2 =
            Nat.mod yz.1 p + p * ((yz.1 + p ^ (k - t - 1) * yz.2) / p) := by
          have := nat_div_add_mod (yz.1 + p ^ (k - t - 1) * yz.2) p
          rw [hmod_tot] at this
          omega
        congr 4
        exact_mod_cast hxeq
    -- Step 2: Bound each root μ's fiber by rootMultiplicity μ g_mod_p * d^5 * (p^k)^(1 - 1/d)
    set gp : Polynomial (ZMod p) := g.map (Int.castRingHom (ZMod p))
    have hμ_bound : ∀ μ ∈ (Finset.range p).filter (fun μ : ℕ => (p : ℤ) ∣ g.eval (μ : ℤ)),
        ‖∑ u ∈ Finset.range (p ^ (k - 1)),
            eC (((f.eval ((μ : ℤ) + (p : ℤ) * (u : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖ ≤
          (Polynomial.rootMultiplicity (μ : ZMod p) gp : ℝ) * ((d ^ 5 : ℕ) : ℝ) *
            ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      intro μ hμ
      have hμlt : μ < p := Finset.mem_range.mp (Finset.mem_filter.mp hμ).1
      have hμdvd : (p : ℤ) ∣ g.eval (μ : ℤ) := (Finset.mem_filter.mp hμ).2
      have hroot : Polynomial.IsRoot gp (μ : ZMod p) := by
        rw [Polynomial.IsRoot.def]
        dsimp only [gp]
        have hμZ : ((μ : ℕ) : ZMod p) = Int.castRingHom (ZMod p) (μ : ℤ) := by simp
        rw [hμZ, Polynomial.eval_map_apply]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hμdvd
      have hmult_pos : 1 ≤ Polynomial.rootMultiplicity (μ : ZMod p) gp := by
        have hpos := (Polynomial.rootMultiplicity_pos hg_ne).mpr hroot
        omega
      -- Define shifted polynomial f_shift(u) = f(μ + p u) - f(μ)
      let a1 : ℤ := f.derivative.eval (μ : ℤ)
      let a2 : ℤ := f.coeff 2 + 3 * f.coeff 3 * (μ : ℤ) + 6 * f.coeff 4 * (μ : ℤ) ^ 2
      let a3 : ℤ := f.coeff 3 + 4 * f.coeff 4 * (μ : ℤ)
      let a4 : ℤ := f.coeff 4
      let f_shift : Polynomial ℤ :=
        Polynomial.C ((p : ℤ) * a1) * Polynomial.X +
        Polynomial.C ((p : ℤ) ^ 2 * a2) * Polynomial.X ^ 2 +
        Polynomial.C ((p : ℤ) ^ 3 * a3) * Polynomial.X ^ 3 +
        Polynomial.C ((p : ℤ) ^ 4 * a4) * Polynomial.X ^ 4
      have hf_shift_eval : ∀ u : ℤ, f.eval ((μ : ℤ) + (p : ℤ) * u) = f.eval (μ : ℤ) + f_shift.eval u := by
        intro u
        rw [poly_deg_le4_taylor f (le_trans hf hd4) (μ : ℤ) ((p : ℤ) * u)]
        simp only [f_shift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, a1, a2, a3, a4]
        ring
      have hf_shift_coeff :
          f_shift.coeff 0 = 0 ∧
          f_shift.coeff 1 = (p : ℤ) * a1 ∧
          f_shift.coeff 2 = (p : ℤ) ^ 2 * a2 ∧
          f_shift.coeff 3 = (p : ℤ) ^ 3 * a3 ∧
          f_shift.coeff 4 = (p : ℤ) ^ 4 * a4 ∧
          f_shift.natDegree ≤ d := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [f_shift, Polynomial.coeff_X_pow]
        · simp only [f_shift, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X]; norm_num
        · simp only [f_shift, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X]; norm_num
        · simp only [f_shift, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X]; norm_num
        · simp only [f_shift, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X]; norm_num
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
          simp only [f_shift, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X]
          have h4 : j = 4 → a4 = 0 := by
            intro hj4
            dsimp [a4]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          split_ifs <;> first | rfl | omega | (simp [h4 (by omega)])
      -- p^2 divides every coefficient of f_shift
      have hp2_dvd_shift : ∀ j ∈ Finset.Icc 1 d, ((p ^ 2 : ℤ) ∣ f_shift.coeff j) := by
        have ha1_dvd : (p : ℤ) ∣ a1 := by
          dsimp [a1]
          rw [hderiv_eq, Polynomial.eval_mul, Polynomial.eval_C]
          exact dvd_mul_of_dvd_right hμdvd _
        intro j hj
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hjd := (Finset.mem_Icc.mp hj).2
        have hj4 : j ≤ 4 := le_trans hjd hd4
        interval_cases j
        · rw [hf_shift_coeff.2.1]
          obtain ⟨q, hq⟩ := ha1_dvd
          exact ⟨q, by rw [hq]; ring⟩
        · rw [hf_shift_coeff.2.2.1]; exact dvd_mul_right _ _
        · rw [hf_shift_coeff.2.2.2.1]; exact ⟨(p : ℤ) * a3, by ring⟩
        · rw [hf_shift_coeff.2.2.2.2.1]; exact ⟨(p : ℤ) ^ 2 * a4, by ring⟩
      -- NOT p^(d+1) divides all coefficients of f_shift
      have hnot_all_d1 : ¬ (∀ j ∈ Finset.Icc 1 d, ((p ^ (d + 1) : ℤ) ∣ f_shift.coeff j)) := by
        intro hall
        have ha_dvd : ∀ j ∈ Finset.Icc 1 d, (p : ℤ) ∣
            (if j = 1 then a1 else if j = 2 then a2 else if j = 3 then a3 else a4) := by
          intro j hj
          have hjd := (Finset.mem_Icc.mp hj).2
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hj4 : j ≤ 4 := le_trans hjd hd4
          have hpow := hall j hj
          have hd_j : j + 1 ≤ d + 1 := by omega
          have hpow' : ((p : ℤ) ^ (j + 1)) ∣ f_shift.coeff j :=
            dvd_trans (pow_dvd_pow (p : ℤ) hd_j) (by simpa using hpow)
          have hpj_ne : ((p : ℤ) ^ j) ≠ 0 := pow_ne_zero j (by exact_mod_cast hp_pos.ne')
          interval_cases j
          · rw [hf_shift_coeff.2.1] at hpow'
            obtain ⟨q, hq⟩ := hpow'
            exact ⟨q, mul_left_cancel₀ (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0) (by split_ifs <;> first | omega | (rw [hq]; ring))⟩
          · rw [hf_shift_coeff.2.2.1] at hpow'
            obtain ⟨q, hq⟩ := hpow'
            exact ⟨q, mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)) (by split_ifs <;> first | omega | (rw [hq]; ring))⟩
          · rw [hf_shift_coeff.2.2.2.1] at hpow'
            obtain ⟨q, hq⟩ := hpow'
            exact ⟨q, mul_left_cancel₀ (pow_ne_zero 3 (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)) (by split_ifs <;> first | omega | (rw [hq]; ring))⟩
          · rw [hf_shift_coeff.2.2.2.2.1] at hpow'
            obtain ⟨q, hq⟩ := hpow'
            exact ⟨q, mul_left_cancel₀ (pow_ne_zero 4 (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)) (by split_ifs <;> first | omega | (rw [hq]; ring))⟩
        have hpa1 : (p : ℤ) ∣ a1 := by simpa using ha_dvd 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hpa2 : (p : ℤ) ∣ a2 := by simpa using ha_dvd 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hpa3 : (p : ℤ) ∣ a3 := by simpa using ha_dvd 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hpa4 : (p : ℤ) ∣ a4 := by
          by_cases hd_eq4 : d = 4
          · simpa using ha_dvd 4 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          · have : a4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [this]; exact dvd_zero _
        have hc4 : (p : ℤ) ∣ f.coeff 4 := hpa4
        have hc3 : (p : ℤ) ∣ f.coeff 3 := by
          have : f.coeff 3 = a3 - 4 * f.coeff 4 * (μ : ℤ) := by dsimp [a3]; ring
          rw [this]; exact dvd_sub hpa3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc4 _) _)
        have hc2 : (p : ℤ) ∣ f.coeff 2 := by
          have : f.coeff 2 = a2 - 3 * f.coeff 3 * (μ : ℤ) - 6 * f.coeff 4 * (μ : ℤ) ^ 2 := by dsimp [a2]; ring
          rw [this]
          exact dvd_sub (dvd_sub hpa2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc3 _) _))
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc4 _) _)
        have hc1 : (p : ℤ) ∣ f.coeff 1 := by
          have ha1_eq : a1 = f.coeff 1 + 2 * f.coeff 2 * (μ : ℤ) + 3 * f.coeff 3 * (μ : ℤ) ^ 2 +
              4 * f.coeff 4 * (μ : ℤ) ^ 3 := poly_deg_le4_deriv_eval f (le_trans hf hd4) (μ : ℤ)
          have : f.coeff 1 = a1 - 2 * f.coeff 2 * (μ : ℤ) - 3 * f.coeff 3 * (μ : ℤ) ^ 2 -
              4 * f.coeff 4 * (μ : ℤ) ^ 3 := by linear_combination ha1_eq.symm
          rw [this]
          exact dvd_sub (dvd_sub (dvd_sub hpa1
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc2 _) _))
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc3 _) _))
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc4 _) _)
        obtain ⟨j0, hj0, hndvd⟩ := hnc
        have hj0_1 := (Finset.mem_Icc.mp hj0).1
        have hj0_d := (Finset.mem_Icc.mp hj0).2
        have hj0_4 : j0 ≤ 4 := le_trans hj0_d hd4
        interval_cases j0
        · exact hndvd hc1
        · exact hndvd hc2
        · exact hndvd hc3
        · exact hndvd hc4
      let σ : ℕ :=
        if ∀ j ∈ Finset.Icc 1 d, ((p ^ 4 : ℤ) ∣ f_shift.coeff j) then 4
        else if ∀ j ∈ Finset.Icc 1 d, ((p ^ 3 : ℤ) ∣ f_shift.coeff j) then 3
        else 2
      have hσ_bounds : 2 ≤ σ ∧ σ ≤ d := by
        dsimp [σ]
        split_ifs with h4 h3
        · constructor
          · omega
          · by_contra hlt
            have hd_eq3 : d = 3 := by omega
            subst hd_eq3
            exact hnot_all_d1 h4
        · omega
        · omega
      have hσ_dvd : ∀ j : ℕ, ((p ^ σ : ℤ) ∣ f_shift.coeff j) := by
        intro j
        by_cases hj : j ∈ Finset.Icc 1 d
        · dsimp [σ]
          split_ifs with h4 h3
          · exact h4 j hj
          · exact h3 j hj
          · exact hp2_dvd_shift j hj
        · by_cases hj0 : j = 0
          · rw [hj0, hf_shift_coeff.1]; exact dvd_zero _
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hf_shift_coeff.2.2.2.2.2; simp only [Finset.mem_Icc] at hj; omega)]
            exact dvd_zero _
      -- Case A: k <= σ (trivial bound)
      by_cases hk_le_σ : k ≤ σ
      · have htriv :
            ‖∑ u ∈ Finset.range (p ^ (k - 1)),
                eC (((f.eval ((μ : ℤ) + (p : ℤ) * (u : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖ ≤
              ((p ^ (k - 1) : ℕ) : ℝ) := by
          calc _ ≤ ∑ u ∈ Finset.range (p ^ (k - 1)),
                  ‖eC (((f.eval ((μ : ℤ) + (p : ℤ) * (u : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖ := norm_sum_le _ _
            _ = ((p ^ (k - 1) : ℕ) : ℝ) := by simp [norm_eC]
        have hpow_le_rpow : ((p ^ (k - 1) : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
          have h1 : ((p ^ (k - 1) : ℕ) : ℝ) = (p : ℝ) ^ ((k - 1 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; norm_cast
          have h2 : ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) = (p : ℝ) ^ ((k : ℝ) * (1 - 1 / (d : ℝ))) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity)]
          rw [h1, h2]
          apply Real.rpow_le_rpow_of_exponent_le hpR
          have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
          rw [hsub]
          have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans hk_le_σ hσ_bounds.2
          have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
          have hdiv1 : (k : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr hkd
          have hmul_eq : (k : ℝ) * (1 - 1 / (d : ℝ)) = (k : ℝ) - (k : ℝ) / (d : ℝ) := by ring
          linarith
        have hmultR : (1 : ℝ) ≤ (Polynomial.rootMultiplicity (μ : ZMod p) gp : ℝ) := by
          exact_mod_cast hmult_pos
        have hd5R : (1 : ℝ) ≤ ((d ^ 5 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow 5 d (by omega)
        calc _ ≤ ((p ^ (k - 1) : ℕ) : ℝ) := htriv
          _ ≤ ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := hpow_le_rpow
          _ = 1 * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by ring
          _ ≤ ((Polynomial.rootMultiplicity (μ : ZMod p) gp : ℝ) * ((d ^ 5 : ℕ) : ℝ)) *
                ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
              exact mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hmultR hd5R) (by positivity)
      -- Case B: σ < k (apply IH on f_μ)
      have hσ_lt_k : σ < k := not_le.mp hk_le_σ
      let f_μ : Polynomial ℤ :=
        Polynomial.C (f_shift.coeff 1 / (p ^ σ : ℤ)) * Polynomial.X +
        Polynomial.C (f_shift.coeff 2 / (p ^ σ : ℤ)) * Polynomial.X ^ 2 +
        Polynomial.C (f_shift.coeff 3 / (p ^ σ : ℤ)) * Polynomial.X ^ 3 +
        Polynomial.C (if d = 4 then f_shift.coeff 4 / (p ^ σ : ℤ) else 0) * Polynomial.X ^ 4
      have hf_μ_coeff : ∀ j : ℕ, f_μ.coeff j =
          if j ∈ Finset.Icc 1 d then f_shift.coeff j / (p ^ σ : ℤ) else 0 := by
        intro j
        dsimp [f_μ]
        by_cases hj4 : j ≤ 4
        · interval_cases j
          · simp only [Finset.mem_Icc, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X]; norm_num
          · simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Finset.mem_Icc]
            norm_num; omega
          · simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Finset.mem_Icc]
            norm_num; omega
          · simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Finset.mem_Icc]
            norm_num; omega
          · simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Finset.mem_Icc]
            by_cases hd_eq4 : d = 4
            · subst hd_eq4; norm_num
            · have h4 : ¬ (4 ≤ d) := by omega
              simp [hd_eq4, h4]
        · have hnot : j ∉ Finset.Icc 1 d := by simp only [Finset.mem_Icc]; omega
          simp only [hnot, ite_false, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
          have h1 : j ≠ 1 := by omega
          have h2 : j ≠ 2 := by omega
          have h3 : j ≠ 3 := by omega
          have h4 : j ≠ 4 := by omega
          simp [h1, h2, h3, h4]
      have hf_μ_deg : f_μ.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        rw [hf_μ_coeff j, ite_eq_right (fun h => by have := (Finset.mem_Icc.mp h).2; omega)]
      have hf_shift_eq : f_shift = Polynomial.C (p ^ σ : ℤ) * f_μ := by
        ext j
        rw [Polynomial.coeff_C_mul, hf_μ_coeff j]
        split_ifs with hj
        · exact (Int.mul_ediv_cancel' (hσ_dvd j)).symm
        · rw [mul_zero]
          by_cases hj0 : j = 0
          · rw [hj0, hf_shift_coeff.1]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hf_shift_coeff.2.2.2.2.2; simp only [Finset.mem_Icc] at hj; omega)]
      have hf_μ_nc : nonconstCoprime p d f_μ := by
        by_contra hnot
        unfold nonconstCoprime at hnot
        push Not at hnot
        have hnext : ∀ j ∈ Finset.Icc 1 d, ((p ^ (σ + 1) : ℤ) ∣ f_shift.coeff j) := by
          intro j hj
          have h1 := hnot j hj
          rw [hf_μ_coeff j] at h1
          simp only [hj, ite_true] at h1
          obtain ⟨q, hq⟩ := h1
          refine ⟨q, ?_⟩
          have heq := Int.mul_ediv_cancel' (hσ_dvd j)
          rw [hq] at heq
          rw [← heq, pow_succ]
          ring
        dsimp [σ] at hnext
        split_ifs at hnext with h4 h3
        · have hd4_eq : d = 4 := by
            have hσ4 : σ = 4 := by dsimp [σ]; rw [if_pos h4]
            omega
          subst hd4_eq
          exact hnot_all_d1 hnext
        · exact h4 hnext
        · exact h3 hnext
      -- Relate the sum over u < p^(k-1) to p^(σ-1) * completeSum (p^(k-σ)) f_μ
      have hsum_reduce :
          ‖∑ u ∈ Finset.range (p ^ (k - 1)),
              eC (((f.eval ((μ : ℤ) + (p : ℤ) * (u : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖ =
            ((p ^ (σ - 1) : ℕ) : ℝ) * ‖completeSum (p ^ (k - σ)) f_μ‖ := by
        have hshift_factor :
            (∑ u ∈ Finset.range (p ^ (k - 1)),
                eC (((f.eval ((μ : ℤ) + (p : ℤ) * (u : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))) =
              eC (((f.eval (μ : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)) *
                ∑ u ∈ Finset.range (p ^ (k - 1)),
                  eC (((f_μ.eval (u : ℤ) : ℤ) : ℝ) / ((p ^ (k - σ) : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hf_shift_eval (u : ℤ), hf_shift_eq, Polynomial.eval_mul, Polynomial.eval_C]
          push_cast
          rw [add_div, eC_add]
          congr 2
          have hpk_split : (p : ℝ) ^ k = (p : ℝ) ^ σ * (p : ℝ) ^ (k - σ) := by
            rw [← pow_add]; congr 1; omega
          rw [hpk_split]
          have hpσR : (p : ℝ) ^ σ ≠ 0 := by positivity
          field_simp [hpσR]
        rw [hshift_factor, norm_mul, norm_eC, one_mul]
        have hmul : p ^ (k - 1) = p ^ (k - σ) * p ^ (σ - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hmul, sum_range_mul_eC_periodic (pow_pos hp_pos (k - σ)) f_μ, norm_mul, Complex.norm_natCast]
      -- Key degree bound: Mdeg p f_μ ≤ rootMultiplicity (μ : ZMod p) gp
      have hMdeg_le : Mdeg p f_μ ≤ Polynomial.rootMultiplicity (μ : ZMod p) gp := by
        set m := Polynomial.rootMultiplicity (μ : ZMod p) gp
        have hf_μ_props := derivValExp_props hp hd3 hd4 f_μ hf_μ_deg hf_μ_nc
        set t_μ := derivValExp p f_μ
        set g_μ := strippedDeriv p f_μ
        -- Relationship between derivatives: p^(σ - 1) * f_μ'(u) = p^t * g(μ + p u)
        have hderiv_rel :
            Polynomial.C ((p ^ (σ - 1) : ℤ) * (p ^ t_μ : ℤ)) * g_μ =
              Polynomial.C (p ^ t : ℤ) * (g.comp (Polynomial.C (p : ℤ) * Polynomial.X + Polynomial.C (μ : ℤ))) := by
          have h1 : f_shift.derivative = Polynomial.C (p : ℤ) *
              (f.derivative.comp (Polynomial.C (p : ℤ) * Polynomial.X + Polynomial.C (μ : ℤ))) := by
            have hdeg_g : g.natDegree ≤ 3 := le_trans hg_deg (by omega)
            ext j
            have hf_shift_d : ∀ u : ℤ,
                f_shift.derivative.eval u = (p : ℤ) * f.derivative.eval ((μ : ℤ) + (p : ℤ) * u) := by
              intro u
              rw [poly_deg_le4_deriv_eval f_shift (le_trans hf_shift_coeff.2.2.2.2.2 hd4),
                  hf_shift_coeff.2.1, hf_shift_coeff.2.2.1, hf_shift_coeff.2.2.2.1, hf_shift_coeff.2.2.2.2.1,
                  poly_deg_le4_deriv_eval f (le_trans hf hd4)]
              dsimp [a1, a2, a3, a4]
              rw [poly_deg_le4_deriv_eval f (le_trans hf hd4)]
              ring
            have hpoly_eq : f_shift.derivative = Polynomial.C (p : ℤ) *
                (f.derivative.comp (Polynomial.C (p : ℤ) * Polynomial.X + Polynomial.C (μ : ℤ))) := by
              apply Polynomial.funext
              intro u
              rw [hf_shift_d u, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              ring_nf
            rw [hpoly_eq]
          have h2 : f_shift.derivative = Polynomial.C (p ^ σ : ℤ) * f_μ.derivative := by
            rw [hf_shift_eq, Polynomial.derivative_C_mul]
          rw [h2, hf_μ_props.2.2.1, hderiv_eq, Polynomial.mul_comp, Polynomial.C_comp] at h1
          have hp_ne : (Polynomial.C (p : ℤ) : Polynomial ℤ) ≠ 0 := by
            intro hc
            have := congrArg (fun r : Polynomial ℤ => r.coeff 0) hc
            simp at this
            exact hp_pos.ne' this
          apply mul_left_cancel₀ hp_ne
          have hσ1 : (p : ℤ) ^ σ = (p : ℤ) * (p : ℤ) ^ (σ - 1) := by
            have : σ = (σ - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          have h1' : Polynomial.C (p : ℤ) * (Polynomial.C ((p ^ (σ - 1) : ℤ) * (p ^ t_μ : ℤ)) * g_μ) =
              Polynomial.C (p ^ σ : ℤ) * (Polynomial.C (p ^ t_μ : ℤ) * g_μ) := by
            rw [hσ1, map_mul, map_mul]; ring
          rw [h1', h1]
        -- Write g_shift(y) = g(μ + y) = ∑ b_r y^r, then g(μ + p u) = ∑ (p^r b_r) u^r
        let g_shift := g.comp (Polynomial.X + Polynomial.C (μ : ℤ))
        have hg_comp_coeff : ∀ r : ℕ,
            (g.comp (Polynomial.C (p : ℤ) * Polynomial.X + Polynomial.C (μ : ℤ))).coeff r =
              (p : ℤ) ^ r * g_shift.coeff r := by
          intro r
          have heq : g.comp (Polynomial.C (p : ℤ) * Polynomial.X + Polynomial.C (μ : ℤ)) =
              g_shift.comp (Polynomial.C (p : ℤ) * Polynomial.X) := by
            dsimp [g_shift]
            rw [Polynomial.comp_assoc]
            simp
          rw [heq]
          -- (h.comp (C p * X)).coeff r = p^r * h.coeff r
          have hscale : ∀ h : Polynomial ℤ, ∀ r : ℕ,
              (h.comp (Polynomial.C (p : ℤ) * Polynomial.X)).coeff r = (p : ℤ) ^ r * h.coeff r := by
            intro h
            induction h using Polynomial.induction_on' with
            | add h1 h2 ih1 ih2 =>
                intro r; rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih1, ih2, mul_add]
            | monomial n c =>
                intro r
                rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
                    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
                by_cases hnr : r = n
                · subst hnr; simp; ring
                · have hnr' : n ≠ r := Ne.symm hnr
                  simp [hnr, hnr']
          exact hscale g_shift r
        -- By definition of rootMultiplicity m of μ in gp: p ∤ g_shift.coeff m!
        have hm_ndvd : ¬ ((p : ℤ) ∣ g_shift.coeff m) := by
          intro hdvd
          have hgp_shift : g_shift.map (Int.castRingHom (ZMod p)) =
              gp.comp (Polynomial.X + Polynomial.C (μ : ZMod p)) := by
            dsimp [g_shift, gp]
            rw [Polynomial.map_comp]
            simp
          have hcoeff_lt : ∀ r < m, (gp.comp (Polynomial.X + Polynomial.C (μ : ZMod p))).coeff r = 0 := by
            intro r hr
            have hdvd_m : (Polynomial.X - Polynomial.C (μ : ZMod p)) ^ m ∣ gp :=
              Polynomial.pow_rootMultiplicity_dvd gp (μ : ZMod p)
            obtain ⟨q, hq⟩ := hdvd_m
            have hq' : gp.comp (Polynomial.X + Polynomial.C (μ : ZMod p)) =
                Polynomial.X ^ m * q.comp (Polynomial.X + Polynomial.C (μ : ZMod p)) := by
              rw [hq, Polynomial.mul_comp, Polynomial.pow_comp]
              simp
            rw [hq', Polynomial.coeff_X_pow_mul']
            rw [ite_eq_right (fun h => by omega)]
          have hcoeff_m : (gp.comp (Polynomial.X + Polynomial.C (μ : ZMod p))).coeff m = 0 := by
            rw [← hgp_shift, Polynomial.coeff_map, eq_intCast]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
          have hXm1_dvd : Polynomial.X ^ (m + 1) ∣ gp.comp (Polynomial.X + Polynomial.C (μ : ZMod p)) := by
            rw [Polynomial.X_pow_dvd_iff]
            intro r hr
            by_cases hrm : r < m
            · exact hcoeff_lt r hrm
            · have : r = m := by omega
              rw [this]; exact hcoeff_m
          obtain ⟨q, hq⟩ := hXm1_dvd
          have hdvd_m1 : (Polynomial.X - Polynomial.C (μ : ZMod p)) ^ (m + 1) ∣ gp := by
            refine ⟨q.comp (Polynomial.X - Polynomial.C (μ : ZMod p)), ?_⟩
            have hcomp := congrArg (fun r => r.comp (Polynomial.X - Polynomial.C (μ : ZMod p))) hq
            rw [Polynomial.comp_assoc] at hcomp
            have hid : (Polynomial.X + Polynomial.C (μ : ZMod p)).comp (Polynomial.X - Polynomial.C (μ : ZMod p)) =
                Polynomial.X := by simp
            rw [hid, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
            exact hcomp
          have hle := (Polynomial.le_rootMultiplicity_iff hg_ne).mpr hdvd_m1
          omega
        -- Compare p-adic exponents: σ - 1 + t_μ ≤ t + m!
        have hexp_le : σ - 1 + t_μ ≤ t + m := by
          by_contra hgt
          have hc := congrArg (fun r : Polynomial ℤ => r.coeff m) hderiv_rel
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hg_comp_coeff m] at hc
          have h1 : (p : ℤ) ^ (t + m + 1) ∣ (p : ℤ) ^ (t + m) * g_shift.coeff m := by
            have hleft : (p : ℤ) ^ (t + m + 1) ∣ (p : ℤ) ^ (σ - 1) * (p : ℤ) ^ t_μ * g_μ.coeff m := by
              rw [← pow_add]
              exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
            have hright : (p : ℤ) ^ t * ((p : ℤ) ^ m * g_shift.coeff m) =
                (p : ℤ) ^ (t + m) * g_shift.coeff m := by rw [pow_add, mul_assoc]
            rw [← hright, ← hc]
            exact hleft
          obtain ⟨q, hq⟩ := h1
          have hne : (p : ℤ) ^ (t + m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp_pos.ne')
          have hdvd_m : (p : ℤ) ∣ g_shift.coeff m := ⟨q, mul_left_cancel₀ hne (by
            have : (p : ℤ) ^ (t + m + 1) = (p : ℤ) ^ (t + m) * (p : ℤ) := pow_succ _ _
            linear_combination hq - q * this)⟩
          exact hm_ndvd hdvd_m
        -- For every r > m, p ∣ g_μ.coeff r!
        unfold Mdeg
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
        rw [Polynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hc := congrArg (fun q : Polynomial ℤ => q.coeff r) hderiv_rel
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hg_comp_coeff r] at hc
        have h1 : (p : ℤ) ^ (σ - 1 + t_μ + 1) ∣ (p : ℤ) ^ (σ - 1 + t_μ) * g_μ.coeff r := by
          have hleft : (p : ℤ) ^ (σ - 1) * (p : ℤ) ^ t_μ * g_μ.coeff r =
              (p : ℤ) ^ (σ - 1 + t_μ) * g_μ.coeff r := by rw [pow_add]
          rw [← hleft, hc]
          have hright : (p : ℤ) ^ t * ((p : ℤ) ^ r * g_shift.coeff r) =
              (p : ℤ) ^ (t + r) * g_shift.coeff r := by rw [pow_add, mul_assoc]
          rw [hright]
          exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
        obtain ⟨q, hq⟩ := h1
        have hne : (p : ℤ) ^ (σ - 1 + t_μ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp_pos.ne')
        exact ⟨q, mul_left_cancel₀ hne (by
          have : (p : ℤ) ^ (σ - 1 + t_μ + 1) = (p : ℤ) ^ (σ - 1 + t_μ) * (p : ℤ) := pow_succ _ _
          linear_combination hq - q * this)⟩
      -- Apply IH on k - σ
      have hIH := ih (k - σ) (by omega) (by omega) f_μ hf_μ_deg hf_μ_nc
      rw [hsum_reduce]
      have hmax_le : (max 1 (Mdeg p f_μ) : ℝ) ≤ (Polynomial.rootMultiplicity (μ : ZMod p) gp : ℝ) := by
        exact_mod_cast max_le hmult_pos hMdeg_le
      have hpow_fac :
          ((p ^ (σ - 1) : ℕ) : ℝ) * ((p ^ (k - σ) : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) ≤
            ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
        have h1 : ((p ^ (σ - 1) : ℕ) : ℝ) * ((p ^ (k - σ) : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) =
            (p : ℝ) ^ (((σ - 1 : ℕ) : ℝ) + ((k - σ : ℕ) : ℝ) * (1 - 1 / (d : ℝ))) := by
          rw [Real.rpow_add (by positivity), Real.rpow_natCast, Nat.cast_pow, Nat.cast_pow,
              ← Real.rpow_natCast (p : ℝ) (k - σ), ← Real.rpow_mul (by positivity)]
        have h2 : ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) = (p : ℝ) ^ ((k : ℝ) * (1 - 1 / (d : ℝ))) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity)]
        rw [h1, h2]
        apply Real.rpow_le_rpow_of_exponent_le hpR
        have hsub1 : ((σ - 1 : ℕ) : ℝ) = (σ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hsub2 : ((k - σ : ℕ) : ℝ) = (k : ℝ) - (σ : ℝ) := by rw [Nat.cast_sub hσ_lt_k.le]
        rw [hsub1, hsub2]
        have hσd : (σ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hσ_bounds.2
        have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
        have : (σ : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr hσd
        have hcalc : (σ : ℝ) - 1 + ((k : ℝ) - (σ : ℝ)) * (1 - 1 / (d : ℝ)) -
            (k : ℝ) * (1 - 1 / (d : ℝ)) = (σ : ℝ) / (d : ℝ) - 1 := by ring
        linarith
      calc
        ((p ^ (σ - 1) : ℕ) : ℝ) * ‖completeSum (p ^ (k - σ)) f_μ‖
            ≤ ((p ^ (σ - 1) : ℕ) : ℝ) * ((max 1 (Mdeg p f_μ) : ℝ) * ((d ^ 5 : ℕ) : ℝ) *
                ((p ^ (k - σ) : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ))) :=
              mul_le_mul_of_nonneg_left hIH (by positivity)
        _ = (max 1 (Mdeg p f_μ) : ℝ) * ((d ^ 5 : ℕ) : ℝ) *
              (((p ^ (σ - 1) : ℕ) : ℝ) * ((p ^ (k - σ) : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ))) := by ring
        _ ≤ (Polynomial.rootMultiplicity (μ : ZMod p) gp : ℝ) * ((d ^ 5 : ℕ) : ℝ) *
              ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
              have hA : (0 : ℝ) ≤ ((d ^ 5 : ℕ) : ℝ) := by positivity
              have hB : (0 : ℝ) ≤ ((p ^ (σ - 1) : ℕ) : ℝ) * ((p ^ (k - σ) : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
              have h1 : (max 1 (Mdeg p f_μ) : ℝ) * ((d ^ 5 : ℕ) : ℝ) ≤
                  (Polynomial.rootMultiplicity (μ : ZMod p) gp : ℝ) * ((d ^ 5 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hmax_le hA
              exact mul_le_mul h1 hpow_fac hB (by positivity)
    -- Step 3: Sum over roots μ and use ∑ rootMultiplicity μ gp ≤ gp.natDegree = Mdeg p f
    rw [hsplit_sum]
    set Sroots := (Finset.range p).filter (fun μ : ℕ => (p : ℤ) ∣ g.eval (μ : ℤ))
    calc
      ‖∑ μ ∈ Sroots,
          ∑ u ∈ Finset.range (p ^ (k - 1)),
            eC (((f.eval ((μ : ℤ) + (p : ℤ) * (u : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖
          ≤ ∑ μ ∈ Sroots,
              ‖∑ u ∈ Finset.range (p ^ (k - 1)),
                eC (((f.eval ((μ : ℤ) + (p : ℤ) * (u : ℤ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ μ ∈ Sroots,
            (Polynomial.rootMultiplicity (μ : ZMod p) gp : ℝ) * ((d ^ 5 : ℕ) : ℝ) *
              ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := Finset.sum_le_sum hμ_bound
      _ = (∑ μ ∈ Sroots,
            (Polynomial.rootMultiplicity (μ : ZMod p) gp : ℝ)) *
            (((d ^ 5 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ))) := by
              simp_rw [mul_assoc, ← Finset.sum_mul]
      _ ≤ (max 1 (Mdeg p f) : ℝ) * (((d ^ 5 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsum_mult :
                ∑ μ ∈ Sroots,
                  Polynomial.rootMultiplicity (μ : ZMod p) gp ≤ Mdeg p f := by
              have hinj : Set.InjOn (fun μ : ℕ => (μ : ZMod p)) (Sroots : Set ℕ) := by
                intro a ha b hb hab
                have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
                have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
                have hval := congrArg ZMod.val hab
                rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
                exact hval
              have hre :
                  ∑ μ ∈ Sroots,
                    Polynomial.rootMultiplicity (μ : ZMod p) gp =
                  ∑ r ∈ Sroots.image (fun μ : ℕ => (μ : ZMod p)),
                    Polynomial.rootMultiplicity r gp :=
                (Finset.sum_image (f := fun r => Polynomial.rootMultiplicity r gp)
                  (g := fun μ : ℕ => (μ : ZMod p)) (fun a ha b hb hab => hinj ha hb hab)).symm
              rw [hre]
              have hsub :
                  Sroots.image (fun μ : ℕ => (μ : ZMod p)) ⊆
                    gp.roots.toFinset := by
                intro r hr
                obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hr
                rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
                dsimp only [gp]
                have hμZ : ((μ : ℕ) : ZMod p) = Int.castRingHom (ZMod p) (μ : ℤ) := by simp
                rw [hμZ, Polynomial.eval_map_apply]
                simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Finset.mem_filter.mp hμ).2
              calc
                _ ≤ ∑ r ∈ gp.roots.toFinset, Polynomial.rootMultiplicity r gp :=
                    Finset.sum_le_sum_of_subset hsub
                _ = ∑ r ∈ gp.roots.toFinset, Multiset.count r gp.roots := by
                    refine Finset.sum_congr rfl fun r _ => (Polynomial.count_roots gp).symm
                _ = gp.roots.card := Multiset.toFinset_sum_count_eq gp.roots
                _ ≤ gp.natDegree := Polynomial.card_roots' gp
            have hle_max :
                ∑ μ ∈ Sroots,
                  Polynomial.rootMultiplicity (μ : ZMod p) gp ≤ max 1 (Mdeg p f) :=
              le_trans hsum_mult (le_max_right 1 (Mdeg p f))
            exact_mod_cast hle_max
      _ = (max 1 (Mdeg p f) : ℝ) * ((d ^ 5 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by ring

/-! ### Section 2C: Composite Hua bound and divisor bound -/

lemma nat_split_minFac {n : ℕ} (hn : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ m < n ∧ n = p ^ k * m ∧
      (p ^ k).Coprime m ∧ ¬ p ∣ m ∧
      n.primeFactors = insert p m.primeFactors ∧ p ∉ m.primeFactors := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  let k := n.factorization p
  have hk1 : 1 ≤ k := by
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩
    have hpos : n.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hmem
    omega
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  let m := n / p ^ k
  have hmul : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hm1 : 1 ≤ m := by
    refine Nat.pos_of_ne_zero fun hm_eq => ?_
    rw [hm_eq, mul_zero] at hmul
    omega
  have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hmlt : m < n := by
    have : 1 * m < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
    omega
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hpm
    have hpk1 : p ^ (k + 1) ∣ n := by
      rw [hmul, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ k) hpm
    have hle := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpk1
    omega
  have hcop : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left k
  have hp_not_mem : p ∉ m.primeFactors := by
    intro hm_mem
    exact hp_ndvd_m (Nat.dvd_of_mem_primeFactors hm_mem)
  have hpf : n.primeFactors = insert p m.primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hqn, _⟩
      rw [hmul] at hqn
      rcases hq.dvd_mul.mp hqn with hqpk | hqm
      · left
        have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpk
        exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      · right
        exact ⟨hq, hqm, by omega⟩
    · rintro (rfl | ⟨hq, hqm, _⟩)
      · exact ⟨hp, hp_dvd, by omega⟩
      · exact ⟨hq, dvd_trans hqm ⟨p ^ k, by rw [hmul, mul_comm]⟩, by omega⟩
  exact ⟨p, k, m, hp, hk1, hm1, hmlt, hmul, hcop, hp_ndvd_m, hpf, hp_not_mem⟩

lemma omega_factor_le_rpow {C0 : ℝ} (hC0 : 1 ≤ C0) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, 1 ≤ r → C0 ^ r.primeFactors.card ≤ K * (r : ℝ) ^ η := by
  obtain ⟨P0, hP0⟩ := exists_nat_gt (C0 ^ (1 / η))
  refine ⟨C0 ^ P0, pow_pos (by linarith) P0, fun r hr => ?_⟩
  let S1 := r.primeFactors.filter (fun p => p ≤ P0)
  let S2 := r.primeFactors.filter (fun p => ¬ p ≤ P0)
  have hcard : r.primeFactors.card = S1.card + S2.card := by
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    have hunion : S1 ∪ S2 = r.primeFactors := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [hcard, pow_add]
  have hS1_le : S1.card ≤ P0 := by
    have hsub : S1 ⊆ Finset.Icc 1 P0 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp'.1).pos, hp'.2⟩
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have h1 : C0 ^ S1.card ≤ C0 ^ P0 := pow_le_pow_right₀ hC0 hS1_le
  have h2 : C0 ^ S2.card ≤ (r : ℝ) ^ η := by
    have hprod_le : C0 ^ S2.card ≤ ((∏ p ∈ S2, p : ℕ) : ℝ) ^ η := by
      have hterm : ∀ p ∈ S2, C0 ≤ (p : ℝ) ^ η := fun p hp => by
        have hpgt : P0 < p := not_le.mp (Finset.mem_filter.mp hp).2
        have hC_le : C0 ^ (1 / η) ≤ (p : ℝ) := le_trans hP0.le (by exact_mod_cast hpgt.le)
        calc C0 = (C0 ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hη.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hC_le hη.le
      clear h1 hS1_le hcard S1
      revert hterm
      induction S2 using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hterm
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha,
            Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        exact mul_le_mul (hterm a (Finset.mem_insert_self a s))
          (ih (fun p hp => hterm p (Finset.mem_insert_of_mem hp))) (by positivity) (by positivity)
    have hprod_dvd : (∏ p ∈ S2, p) ∣ r := by
      have hsub : S2 ⊆ r.primeFactors := Finset.filter_subset _ _
      have h1 : (∏ p ∈ S2, p) ∣ (∏ p ∈ r.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset S2 r.primeFactors id hsub
      exact dvd_trans h1 (Nat.prod_primeFactors_dvd r)
    have hprod_le_r : (∏ p ∈ S2, p) ≤ r := Nat.le_of_dvd (by omega) hprod_dvd
    exact le_trans hprod_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hprod_le_r) hη.le)
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma card_divisors_le_rpow {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ K * (n : ℝ) ^ θ := by
  obtain ⟨P0, hP0⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / θ))
  let δ : ℝ := (2 : ℝ) ^ θ - 1
  have h2θ_gt1 : (1 : ℝ) < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let M : ℝ := max 1 (1 / δ)
  have hM1 : 1 ≤ M := le_max_left 1 (1 / δ)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hsmall_pk : ∀ p k : ℕ, 2 ≤ p → ((k + 1 : ℕ) : ℝ) ≤ M * ((p ^ k : ℕ) : ℝ) ^ θ := by
    intro p k hp2
    have hbern : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
        have h1 : (1 + (m : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ m * (1 + δ) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have h2 : (0 : ℝ) ≤ (m : ℝ) * δ ^ 2 := mul_nonneg hm0 (sq_nonneg δ)
        linarith
    have h1δ : 1 + δ = (2 : ℝ) ^ θ := by dsimp [δ]; ring
    have hpow2 : (1 + δ) ^ k ≤ ((p ^ k : ℕ) : ℝ) ^ θ := by
      rw [h1δ, ← Real.rpow_natCast ((2 : ℝ) ^ θ) k, ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      apply Real.rpow_le_rpow (by positivity) _ hθ.le
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp2) k
    have hM_mul : ((k + 1 : ℕ) : ℝ) ≤ M * (1 + (k : ℝ) * δ) := by
      push_cast
      have hM_inv : 1 / δ ≤ M := le_max_right 1 (1 / δ)
      have hMδ : 1 ≤ M * δ := by
        have := mul_le_mul_of_nonneg_right hM_inv hδ.le
        rwa [one_div_mul_cancel hδ.ne'] at this
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith
    exact le_trans hM_mul (mul_le_mul_of_nonneg_left (le_trans hbern hpow2) hMpos.le)
  have hlarge_pk : ∀ p k : ℕ, P0 < p → ((k + 1 : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ θ := by
    intro p k hpgt
    have hk_pow : k + 1 ≤ 2 ^ k := by
      induction k with
      | zero => decide
      | succ m ih => rw [pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    have h2_le_pθ : (2 : ℝ) ≤ (p : ℝ) ^ θ := by
      have hle : (2 : ℝ) ^ (1 / θ) ≤ (p : ℝ) := le_trans hP0.le (by exact_mod_cast hpgt.le)
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / θ)) ^ θ := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hθ.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ θ := Real.rpow_le_rpow (by positivity) hle hθ.le
    calc ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk_pow
      _ = (2 : ℝ) ^ k := by push_cast; rfl
      _ ≤ ((p : ℝ) ^ θ) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_pθ k
      _ = ((p ^ k : ℕ) : ℝ) ^ θ := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ θ) k, ← Real.rpow_mul (by positivity),
              mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast, Nat.cast_pow]
  have hind : ∀ n : ℕ, 1 ≤ n →
      ((Nat.divisors n).card : ℝ) ≤ M ^ (n.primeFactors.filter (fun p => p ≤ P0)).card * (n : ℝ) ^ θ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      by_cases h1 : n = 1
      · subst h1; simp
      · obtain ⟨p, k, m, hp, hk1, hm1, hmlt, hmul, hcop, _, hpf, hp_not_mem⟩ :=
          nat_split_minFac (by omega : 1 < n)
        have hcard_mul : (Nat.divisors n).card ≤ (k + 1) * (Nat.divisors m).card := by
          rw [hmul]
          have hsub : (p ^ k * m).divisors ⊆
              ((p ^ k).divisors ×ˢ m.divisors).image (fun ab => ab.1 * ab.2) := by
            intro d hd
            rw [Nat.mem_divisors] at hd
            rw [Finset.mem_image]
            refine ⟨(Nat.gcd d (p ^ k), Nat.gcd d m), ?_, ?_⟩
            · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
              exact ⟨⟨Nat.gcd_dvd_right _ _, (pow_pos hp.pos k).ne'⟩, ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩
            · have hgd : Nat.gcd d (p ^ k * m) = d := Nat.gcd_eq_left hd.1
              have h1 := Nat.Coprime.gcd_mul d hcop
              rw [hgd] at h1
              exact h1.symm
          have hle1 := Finset.card_le_card hsub
          have hle2 := Finset.card_image_le (s := (p ^ k).divisors ×ˢ m.divisors) (f := fun ab => ab.1 * ab.2)
          rw [Finset.card_product] at hle2
          have hpk_card : (p ^ k).divisors.card = k + 1 := by
            rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
          rw [hpk_card] at hle2
          exact le_trans hle1 hle2
        have hIH := ih m hmlt hm1
        have hrpow_mul : ((n : ℝ) ^ θ) = ((p ^ k : ℕ) : ℝ) ^ θ * (m : ℝ) ^ θ := by
          rw [hmul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        rw [hrpow_mul]
        by_cases hpP : p ≤ P0
        · have hf_eq : n.primeFactors.filter (fun q => q ≤ P0) =
              insert p (m.primeFactors.filter (fun q => q ≤ P0)) := by
            rw [hpf, Finset.filter_insert]
            simp [hpP]
          have hp_nmem : p ∉ m.primeFactors.filter (fun q => q ≤ P0) := by
            intro hm; exact hp_not_mem (Finset.mem_filter.mp hm).1
          rw [hf_eq, Finset.card_insert_of_notMem hp_nmem, pow_succ]
          have hpk_b := hsmall_pk p k hp.two_le
          calc ((Nat.divisors n).card : ℝ)
              ≤ ((k + 1 : ℕ) : ℝ) * ((Nat.divisors m).card : ℝ) := by exact_mod_cast hcard_mul
            _ ≤ (M * ((p ^ k : ℕ) : ℝ) ^ θ) *
                  (M ^ (m.primeFactors.filter (fun q => q ≤ P0)).card * (m : ℝ) ^ θ) :=
                mul_le_mul hpk_b hIH (by positivity) (by positivity)
            _ = _ := by ring
        · have hf_eq : n.primeFactors.filter (fun q => q ≤ P0) =
              m.primeFactors.filter (fun q => q ≤ P0) := by
            rw [hpf, Finset.filter_insert]
            simp [hpP]
          rw [hf_eq]
          have hpk_b := hlarge_pk p k (not_le.mp hpP)
          calc ((Nat.divisors n).card : ℝ)
              ≤ ((k + 1 : ℕ) : ℝ) * ((Nat.divisors m).card : ℝ) := by exact_mod_cast hcard_mul
            _ ≤ (((p ^ k : ℕ) : ℝ) ^ θ) *
                  (M ^ (m.primeFactors.filter (fun q => q ≤ P0)).card * (m : ℝ) ^ θ) :=
                mul_le_mul hpk_b hIH (by positivity) (by positivity)
            _ = _ := by ring
  refine ⟨M ^ P0, pow_pos hMpos P0, fun n hn => ?_⟩
  have hcard_le : (n.primeFactors.filter (fun p => p ≤ P0)).card ≤ P0 := by
    have hsub : n.primeFactors.filter (fun p => p ≤ P0) ⊆ Finset.Icc 1 P0 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp'.1).pos, hp'.2⟩
    exact le_trans (Finset.card_le_card hsub) (by simp)
  exact le_trans (hind n hn) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hcard_le) (by positivity))

lemma hua_composite_coprime {d : ℕ} (hd3 : 3 ≤ d) (hd4 : d ≤ 4) :
    ∀ r : ℕ, 1 ≤ r →
      ∀ f : Polynomial ℤ, f.natDegree ≤ d →
        (∀ p ∈ r.primeFactors, nonconstCoprime p d f) →
          ‖completeSum r f‖ ≤
            ((d ^ 6 : ℕ) : ℝ) ^ r.primeFactors.card * (r : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr1 f hf hnc_all
    by_cases h1 : r = 1
    · subst h1
      have hcs : completeSum 1 f = 1 := by
        unfold completeSum
        simp [eC_int]
      rw [hcs, norm_one]
      simp
    · obtain ⟨p, k, m, hp, hk1, hm1, hmlt, hmul, hcop, hp_ndvd_m, hpf, hp_not_mem⟩ :=
        nat_split_minFac (by omega : 1 < r)
      have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
      rw [hmul, completeSum_mul_coprime hpk_pos (by omega) hcop f, norm_mul]
      let c1 : ℤ := Nat.gcdA m (p ^ k)
      let c2 : ℤ := Nat.gcdB m (p ^ k)
      have hbez : (m : ℤ) * c1 + ((p ^ k : ℕ) : ℤ) * c2 = 1 := by
        have h := Nat.gcd_eq_gcd_ab m (p ^ k)
        rw [hcop.symm.gcd_eq_one] at h
        exact h.symm
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_ndvd_c1 : ¬ ((p : ℤ) ∣ c1) := by
        intro hc1
        have hd1 : (p : ℤ) ∣ (m : ℤ) * c1 := dvd_mul_of_dvd_right hc1 _
        have hd2 : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) * c2 := by
          apply dvd_mul_of_dvd_left
          exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
        have hd_one : (p : ℤ) ∣ 1 := by rw [← hbez]; exact dvd_add hd1 hd2
        exact hp_int.not_unit (isUnit_of_dvd_one hd_one)
      have hnc1 : nonconstCoprime p d (Polynomial.C c1 * f) := by
        have hp_mem : p ∈ r.primeFactors := by rw [hpf]; exact Finset.mem_insert_self _ _
        obtain ⟨j0, hj0, hndvd⟩ := hnc_all p hp_mem
        refine ⟨j0, hj0, ?_⟩
        rw [Polynomial.coeff_C_mul]
        intro hdvd
        rcases hp_int.dvd_or_dvd hdvd with h | h
        · exact hp_ndvd_c1 h
        · exact hndvd h
      have hnc2 : ∀ q ∈ m.primeFactors, nonconstCoprime q d (Polynomial.C c2 * f) := by
        intro q hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
        have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq
        have hq_ndvd_c2 : ¬ ((q : ℤ) ∣ c2) := by
          intro hc2
          have hd1 : (q : ℤ) ∣ (m : ℤ) * c1 := dvd_mul_of_dvd_left (by exact_mod_cast hq_dvd_m) _
          have hd2 : (q : ℤ) ∣ ((p ^ k : ℕ) : ℤ) * c2 := dvd_mul_of_dvd_right hc2 _
          have hd_one : (q : ℤ) ∣ 1 := by rw [← hbez]; exact dvd_add hd1 hd2
          exact hq_int.not_unit (isUnit_of_dvd_one hd_one)
        have hq_mem : q ∈ r.primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hq
        obtain ⟨j0, hj0, hndvd⟩ := hnc_all q hq_mem
        refine ⟨j0, hj0, ?_⟩
        rw [Polynomial.coeff_C_mul]
        intro hdvd
        rcases hq_int.dvd_or_dvd hdvd with h | h
        · exact hq_ndvd_c2 h
        · exact hndvd h
      have hf1_deg : (Polynomial.C c1 * f).natDegree ≤ d := le_trans (Polynomial.natDegree_C_mul_le c1 f) hf
      have hf2_deg : (Polynomial.C c2 * f).natDegree ≤ d := le_trans (Polynomial.natDegree_C_mul_le c2 f) hf
      have hb1 := hua_prime_power_bound hp hd3 hd4 k hk1 (Polynomial.C c1 * f) hf1_deg hnc1
      have hM_le_d : (max 1 (Mdeg p (Polynomial.C c1 * f)) : ℝ) * ((d ^ 5 : ℕ) : ℝ) ≤ ((d ^ 6 : ℕ) : ℝ) := by
        have hprops := derivValExp_props hp hd3 hd4 (Polynomial.C c1 * f) hf1_deg hnc1
        have hM_nat : Mdeg p (Polynomial.C c1 * f) ≤ d := by
          unfold Mdeg
          exact le_trans Polynomial.natDegree_map_le (le_trans hprops.2.2.2.1 (by omega))
        have hmax_nat : max 1 (Mdeg p (Polynomial.C c1 * f)) ≤ d := max_le (by omega) hM_nat
        have hprod_nat : max 1 (Mdeg p (Polynomial.C c1 * f)) * d ^ 5 ≤ d ^ 6 := by
          calc max 1 (Mdeg p (Polynomial.C c1 * f)) * d ^ 5 ≤ d * d ^ 5 := Nat.mul_le_mul_right _ hmax_nat
            _ = d ^ 6 := by ring
        exact_mod_cast hprod_nat
      have hb1' : ‖completeSum (p ^ k) (Polynomial.C c1 * f)‖ ≤
          ((d ^ 6 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) :=
        le_trans hb1 (mul_le_mul_of_nonneg_right hM_le_d (by positivity))
      have hb2 := ih m hmlt hm1 (Polynomial.C c2 * f) hf2_deg hnc2
      have hcard_eq : (p ^ k * m).primeFactors.card = m.primeFactors.card + 1 := by
        rw [← hmul, hpf, Finset.card_insert_of_notMem hp_not_mem]
      rw [hcard_eq, pow_succ', Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      calc ‖completeSum (p ^ k) (Polynomial.C c1 * f)‖ * ‖completeSum m (Polynomial.C c2 * f)‖
          ≤ (((d ^ 6 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ))) *
              (((d ^ 6 : ℕ) : ℝ) ^ m.primeFactors.card * (m : ℝ) ^ (1 - 1 / (d : ℝ))) :=
            mul_le_mul hb1' hb2 (norm_nonneg _) (by positivity)
        _ = _ := by ring

lemma hua_complete_sum (P : Polynomial ℤ) (hd3 : 3 ≤ P.natDegree) (hd4 : P.natDegree ≤ 4)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ a b : ℤ, a.natAbs.Coprime r →
      ‖completeSum r (Polynomial.C a * P + Polynomial.C b * Polynomial.X)‖ ≤
        C * (r : ℝ) ^ (1 - 1 / (P.natDegree : ℝ) + η) := by
  set d := P.natDegree
  have hPne : P ≠ 0 := by
    intro h0
    have hd0 : d = 0 := by dsimp [d]; rw [h0, Polynomial.natDegree_zero]
    omega
  have hLpos : 0 < P.leadingCoeff.natAbs := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne)
  obtain ⟨K, hKpos, hK⟩ := omega_factor_le_rpow
    (C0 := ((d ^ 6 : ℕ) : ℝ)) (by exact_mod_cast Nat.one_le_pow 6 d (by omega)) hη
  refine ⟨(P.leadingCoeff.natAbs : ℝ) * K, mul_pos (by exact_mod_cast hLpos) hKpos, fun r hr1 a b hcop => ?_⟩
  let f : Polynomial ℤ := Polynomial.C a * P + Polynomial.C b * Polynomial.X
  have hf_deg : f.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact Polynomial.natDegree_C_mul_le a P
    · exact le_trans (Polynomial.natDegree_C_mul_le b Polynomial.X) (by simp; omega)
  have hf_cd : f.coeff d = a * P.leadingCoeff := by
    change (Polynomial.C a * P + Polynomial.C b * Polynomial.X).coeff d = a * P.leadingCoeff
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X,
        ite_eq_right (fun h => by omega), add_zero]
    rfl
  let g : ℕ := Nat.gcd r (Nat.gcd (f.coeff 1).natAbs
    (Nat.gcd (f.coeff 2).natAbs (Nat.gcd (f.coeff 3).natAbs (f.coeff 4).natAbs)))
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left _ _
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_r (by omega)
  have hg_dvd_c : ∀ j ∈ Finset.Icc 1 4, (g : ℤ) ∣ f.coeff j := by
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj4 := (Finset.mem_Icc.mp hj).2
    have h1 : g ∣ (f.coeff j).natAbs := by
      interval_cases j
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
    exact Int.natCast_dvd.mpr h1
  have hg_le_L : g ≤ P.leadingCoeff.natAbs := by
    have hg_dvd_cd : g ∣ (a * P.leadingCoeff).natAbs := by
      rw [← hf_cd]
      exact Int.natCast_dvd.mp (hg_dvd_c d (Finset.mem_Icc.mpr ⟨by omega, hd4⟩))
    rw [Int.natAbs_mul] at hg_dvd_cd
    have hg_cop_a : g.Coprime a.natAbs := (hcop.coprime_dvd_right hg_dvd_r).symm
    exact Nat.le_of_dvd hLpos (hg_cop_a.dvd_of_dvd_mul_left hg_dvd_cd)
  let r' : ℕ := r / g
  have hr_eq : r = r' * g := (Nat.div_mul_cancel hg_dvd_r).symm
  have hr'1 : 1 ≤ r' := by
    refine Nat.pos_of_ne_zero fun hr'0 => ?_
    rw [hr'0, zero_mul] at hr_eq
    omega
  let f' : Polynomial ℤ :=
    Polynomial.C (f.coeff 1 / (g : ℤ)) * Polynomial.X +
    Polynomial.C (f.coeff 2 / (g : ℤ)) * Polynomial.X ^ 2 +
    Polynomial.C (f.coeff 3 / (g : ℤ)) * Polynomial.X ^ 3 +
    Polynomial.C (if d = 4 then f.coeff 4 / (g : ℤ) else 0) * Polynomial.X ^ 4
  have hf'_coeff : ∀ j : ℕ, f'.coeff j =
      if j ∈ Finset.Icc 1 d then f.coeff j / (g : ℤ) else 0 := by
    intro j
    dsimp [f']
    by_cases hj4 : j ≤ 4
    · interval_cases j
      · simp only [Finset.mem_Icc, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]; norm_num
      · simp only [Finset.mem_Icc, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]; norm_num; omega
      · simp only [Finset.mem_Icc, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]; norm_num; omega
      · simp only [Finset.mem_Icc, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]; norm_num; omega
      · simp only [Finset.mem_Icc, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
        by_cases hd_eq4 : d = 4
        · rw [hd_eq4]; norm_num
        · have h4 : ¬ (4 ≤ d) := by omega
          simp [hd_eq4, h4]
    · have hnot : j ∉ Finset.Icc 1 d := by simp only [Finset.mem_Icc]; omega
      simp only [hnot, ite_false, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      have h3 : j ≠ 3 := by omega
      have h4 : j ≠ 4 := by omega
      simp [h1, h2, h3, h4]
  have hf'_deg : f'.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hf'_coeff j, ite_eq_right (fun h => by have := (Finset.mem_Icc.mp h).2; omega)]
  have hf_eq : f = Polynomial.C (f.coeff 0) + Polynomial.C (g : ℤ) * f' := by
    ext j
    conv_rhs => rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, hf'_coeff j]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, ite_false, zero_add]
      split_ifs with hjd
      · exact (Int.mul_ediv_cancel' (hg_dvd_c j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjd).1, le_trans (Finset.mem_Icc.mp hjd).2 hd4⟩))).symm
      · rw [mul_zero]
        have hgt : d < j := by simp only [Finset.mem_Icc] at hjd; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_deg hgt)
  have hnc_r' : ∀ p ∈ r'.primeFactors, nonconstCoprime p d f' := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_r' : p ∣ r' := Nat.dvd_of_mem_primeFactors hp
    by_contra hnot
    unfold nonconstCoprime at hnot
    push Not at hnot
    have hpg_dvd_c : ∀ j ∈ Finset.Icc 1 4, p * g ∣ (f.coeff j).natAbs := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hj4 := (Finset.mem_Icc.mp hj).2
      by_cases hjd : j ≤ d
      · have hj_mem : j ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hj1, hjd⟩
        have hdvd_p : (p : ℤ) ∣ f.coeff j / (g : ℤ) := by
          have := hnot j hj_mem
          rw [hf'_coeff j] at this
          simp only [hj_mem, ite_true] at this
          exact this
        obtain ⟨q, hq⟩ := hdvd_p
        have heq := Int.mul_ediv_cancel' (hg_dvd_c j hj)
        rw [hq] at heq
        have hpgZ : ((p * g : ℕ) : ℤ) ∣ f.coeff j := ⟨q, by rw [← heq]; push_cast; ring⟩
        exact Int.natCast_dvd.mp hpgZ
      · have hzero : f.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, Int.natAbs_zero]; exact dvd_zero _
    have hpg_dvd_r : p * g ∣ r := by
      rw [hr_eq]; exact Nat.mul_dvd_mul_right hp_dvd_r' g
    have hpg_dvd_g : p * g ∣ g := by
      dsimp [g]
      exact Nat.dvd_gcd hpg_dvd_r (Nat.dvd_gcd (hpg_dvd_c 1 (by decide))
        (Nat.dvd_gcd (hpg_dvd_c 2 (by decide)) (Nat.dvd_gcd (hpg_dvd_c 3 (by decide)) (hpg_dvd_c 4 (by decide)))))
    have hle : p * g ≤ g := Nat.le_of_dvd hg_pos hpg_dvd_g
    have hp2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  have hnorm_eq : ‖completeSum r f‖ = (g : ℝ) * ‖completeSum r' f'‖ := by
    rw [hf_eq, add_comm, norm_completeSum_add_C]
    have hterm : ∀ x : ℕ,
        eC ((((Polynomial.C (g : ℤ) * f').eval (x : ℤ) : ℤ) : ℝ) / (r : ℝ)) =
          eC (((f'.eval (x : ℤ) : ℤ) : ℝ) / (r' : ℝ)) := by
      intro x
      rw [Polynomial.eval_mul, Polynomial.eval_C, hr_eq]
      push_cast
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      congr 1
      field_simp [hgR]
    change ‖∑ x ∈ Finset.range r, eC ((((Polynomial.C (g : ℤ) * f').eval (x : ℤ) : ℤ) : ℝ) / (r : ℝ))‖ =
      (g : ℝ) * ‖completeSum r' f'‖
    simp_rw [hterm]
    rw [hr_eq, sum_range_mul_eC_periodic (by omega : 0 < r') f', norm_mul, Complex.norm_natCast]
  rw [hnorm_eq]
  have hcomp := hua_composite_coprime hd3 hd4 r' hr'1 f' hf'_deg hnc_r'
  have hom := hK r' hr'1
  have hr'_le_r : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show r' ≤ r by rw [hr_eq]; exact Nat.le_mul_of_pos_right r' hg_pos)
  have hexp_pos : (0 : ℝ) ≤ 1 - 1 / (d : ℝ) + η := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hd1
    linarith
  calc (g : ℝ) * ‖completeSum r' f'‖
      ≤ (g : ℝ) * (((d ^ 6 : ℕ) : ℝ) ^ r'.primeFactors.card * (r' : ℝ) ^ (1 - 1 / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ ≤ (g : ℝ) * ((K * (r' : ℝ) ^ η) * (r' : ℝ) ^ (1 - 1 / (d : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hom (by positivity)
    _ = ((g : ℝ) * K) * ((r' : ℝ) ^ (1 - 1 / (d : ℝ)) * (r' : ℝ) ^ η) := by ring
    _ = ((g : ℝ) * K) * (r' : ℝ) ^ (1 - 1 / (d : ℝ) + η) := by
        rw [← Real.rpow_add (by exact_mod_cast (show 0 < r' by omega))]
    _ ≤ ((P.leadingCoeff.natAbs : ℝ) * K) * (r : ℝ) ^ (1 - 1 / (d : ℝ) + η) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg_le_L) hKpos.le
        · exact Real.rpow_le_rpow (by positivity) hr'_le_r hexp_pos
        · positivity
        · positivity

/-! ### Section 3: Smooth bump, van der Corput oscillatory bounds, and Poisson summation -/

noncomputable def qPoly (s : ℝ) : ℝ :=
  (4 - (2 * s - 1) ^ 2) ^ 3 / 27

noncomputable def qPoly' (s : ℝ) : ℝ :=
  -(4 / 9 : ℝ) * (2 * s - 1) * (4 - (2 * s - 1) ^ 2) ^ 2

noncomputable def qPoly'' (s : ℝ) : ℝ :=
  (8 / 9 : ℝ) * (4 - (2 * s - 1) ^ 2) * (5 * (2 * s - 1) ^ 2 - 4)

noncomputable def wBump (s : ℝ) : ℝ :=
  if (-1 / 2 : ℝ) ≤ s ∧ s ≤ (3 / 2 : ℝ) then qPoly s else 0

lemma qPoly_endpoints :
    qPoly (-1 / 2) = 0 ∧ qPoly (3 / 2) = 0 ∧
    qPoly' (-1 / 2) = 0 ∧ qPoly' (3 / 2) = 0 := by
  unfold qPoly qPoly'
  norm_num

lemma hasDerivAt_qPoly (s : ℝ) : HasDerivAt qPoly (qPoly' s) s := by
  unfold qPoly qPoly'
  have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => (2 * x - 1) ^ 2) (2 * (2 * s - 1) ^ 1 * 2) s :=
    h1.pow 2
  have h3 : HasDerivAt (fun x : ℝ => 4 - (2 * x - 1) ^ 2) (-(2 * (2 * s - 1) ^ 1 * 2)) s := by
    have hsub := (hasDerivAt_const s (4 : ℝ)).sub h2
    convert hsub using 1
    ring
  have h4 : HasDerivAt (fun x : ℝ => (4 - (2 * x - 1) ^ 2) ^ 3 / 27)
      (3 * (4 - (2 * s - 1) ^ 2) ^ 2 * (-(2 * (2 * s - 1) ^ 1 * 2)) / 27) s :=
    (h3.pow 3).div_const 27
  convert h4 using 1
  ring

lemma hasDerivAt_qPoly' (s : ℝ) : HasDerivAt qPoly' (qPoly'' s) s := by
  have hfun : qPoly' = fun x : ℝ => (-(4 / 9 : ℝ) * (2 * x - 1)) * (4 - (2 * x - 1) ^ 2) ^ 2 := by
    ext x; unfold qPoly'; ring
  rw [hfun]
  unfold qPoly''
  have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => (2 * x - 1) ^ 2) (2 * (2 * s - 1) ^ 1 * 2) s :=
    h1.pow 2
  have h3 : HasDerivAt (fun x : ℝ => 4 - (2 * x - 1) ^ 2) (-(2 * (2 * s - 1) ^ 1 * 2)) s := by
    have hsub := (hasDerivAt_const s (4 : ℝ)).sub h2
    convert hsub using 1
    ring
  have h3sq : HasDerivAt (fun x : ℝ => (4 - (2 * x - 1) ^ 2) ^ 2)
      (2 * (4 - (2 * s - 1) ^ 2) ^ 1 * -(2 * (2 * s - 1) ^ 1 * 2)) s := by
    convert h3.pow 2 using 1
  have h4 := (h1.const_mul (-(4 / 9 : ℝ))).fun_mul h3sq
  convert h4 using 1
  ring

lemma continuous_qPoly : Continuous qPoly := by unfold qPoly; fun_prop
lemma continuous_qPoly' : Continuous qPoly' := by unfold qPoly'; fun_prop
lemma continuous_qPoly'' : Continuous qPoly'' := by unfold qPoly''; fun_prop

lemma qPoly_bounds {s : ℝ} (hs1 : (-1 / 2 : ℝ) ≤ s) (hs2 : s ≤ (3 / 2 : ℝ)) :
    0 ≤ qPoly s ∧ qPoly s ≤ 3 ∧ |qPoly' s| ≤ 16 ∧ |qPoly'' s| ≤ 60 := by
  unfold qPoly qPoly' qPoly''
  have h2s : |2 * s - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hsq : (2 * s - 1) ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |2 * s - 1| ≤ |(2 : ℝ)| by simpa using h2s)
    linarith
  have h4 : 0 ≤ 4 - (2 * s - 1) ^ 2 := by linarith
  have h4le : 4 - (2 * s - 1) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * s - 1)]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have : (4 - (2 * s - 1) ^ 2) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ h4 h4le 3
    linarith
  · rw [abs_mul, abs_mul, abs_of_neg (by norm_num : -(4 / 9 : ℝ) < 0),
        abs_of_nonneg (a := (4 - (2 * s - 1) ^ 2) ^ 2) (sq_nonneg _)]
    have hsq4 : (4 - (2 * s - 1) ^ 2) ^ 2 ≤ 16 := by nlinarith
    have habs_nn : 0 ≤ |2 * s - 1| := abs_nonneg _
    nlinarith
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 9), abs_of_nonneg h4]
    have h5 : |5 * (2 * s - 1) ^ 2 - 4| ≤ 16 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * s - 1)]
    nlinarith

lemma wBump_nonneg (s : ℝ) : 0 ≤ wBump s := by
  unfold wBump
  split_ifs with h
  · exact (qPoly_bounds h.1 h.2).1
  · exact le_rfl

lemma wBump_ge_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 1 ≤ wBump s := by
  unfold wBump
  have h1 : (-1 / 2 : ℝ) ≤ s := by linarith
  have h2 : s ≤ (3 / 2 : ℝ) := by linarith
  simp only [h1, h2, and_self, ite_true]
  unfold qPoly
  have hsq : (2 * s - 1) ^ 2 ≤ 1 := by nlinarith
  have h3 : 3 ≤ 4 - (2 * s - 1) ^ 2 := by linarith
  have h27 : (3 : ℝ) ^ 3 ≤ (4 - (2 * s - 1) ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
  norm_num at h27
  linarith

lemma wBump_eq_zero_of_not_mem {s : ℝ} (h : s < (-1 / 2 : ℝ) ∨ (3 / 2 : ℝ) < s) : wBump s = 0 := by
  unfold wBump
  split_ifs with hs
  · rcases h with h1 | h2 <;> linarith
  · rfl

lemma continuous_wBump : Continuous wBump := by
  have heq : wBump = fun s => qPoly (max (-1 / 2) (min (3 / 2) s)) := by
    ext s
    unfold wBump
    by_cases h1 : s < -1 / 2
    · have hnot : ¬ ((-1 / 2 : ℝ) ≤ s ∧ s ≤ 3 / 2) := fun h => by linarith [h.1]
      simp only [hnot, ite_false]
      have hm : min (3 / 2 : ℝ) s = s := min_eq_right (by linarith)
      rw [hm, max_eq_left h1.le, qPoly_endpoints.1]
    · by_cases h2 : 3 / 2 < s
      · have hnot : ¬ ((-1 / 2 : ℝ) ≤ s ∧ s ≤ 3 / 2) := fun h => by linarith [h.2]
        simp only [hnot, ite_false]
        have hm : min (3 / 2 : ℝ) s = 3 / 2 := min_eq_left h2.le
        rw [hm, max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2), qPoly_endpoints.2.1]
      · have h1' : (-1 / 2 : ℝ) ≤ s := le_of_not_gt h1
        have h2' : s ≤ (3 / 2 : ℝ) := le_of_not_gt h2
        simp only [h1', h2', and_self, ite_true]
        rw [min_eq_right h2', max_eq_right h1']
  rw [heq]
  have hq_cont : Continuous qPoly := by unfold qPoly; fun_prop
  exact hq_cont.comp (continuous_const.max (continuous_const.min continuous_id))

noncomputable def polyR (P : Polynomial ℤ) : Polynomial ℝ :=
  P.map (Int.castRingHom ℝ)

lemma polyR_eval_int (P : Polynomial ℤ) (n : ℤ) :
    (polyR P).eval (n : ℝ) = ((P.eval n : ℤ) : ℝ) := by
  unfold polyR
  simpa using (Polynomial.eval_map_apply (Int.castRingHom ℝ) n).symm

lemma polyR_natDegree (P : Polynomial ℤ) : (polyR P).natDegree = P.natDegree := by
  unfold polyR
  exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective P

lemma hasDerivAt_poly_eval (φ : Polynomial ℝ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => φ.eval x) (φ.derivative.eval s) s :=
  Polynomial.hasDerivAt φ s

lemma hasDerivAt_eC_comp {f : ℝ → ℝ} {v s : ℝ} (hf : HasDerivAt f v s) :
    HasDerivAt (fun x => eC (f x))
      (((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (v : ℂ)) * eC (f s)) s := by
  unfold eC
  have h1 : HasDerivAt (fun x : ℝ => ((f x : ℝ) : ℂ)) (v : ℂ) s := hf.ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (f x : ℂ))
      ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (v : ℂ)) s :=
    h1.const_mul _
  simpa [mul_comm] using h2.cexp

-- Helper: quadratic polynomial splits [a, b] into at most 3 subintervals of constant sign
lemma quad_sign_split (h : Polynomial ℝ) (hdeg : h.natDegree ≤ 2) {a b : ℝ} (hab : a ≤ b) :
    ∃ x1 x2 : ℝ, a ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ b ∧
      ((∀ s ∈ Set.Icc a x1, 0 ≤ h.eval s) ∨ (∀ s ∈ Set.Icc a x1, h.eval s ≤ 0)) ∧
      ((∀ s ∈ Set.Icc x1 x2, 0 ≤ h.eval s) ∨ (∀ s ∈ Set.Icc x1 x2, h.eval s ≤ 0)) ∧
      ((∀ s ∈ Set.Icc x2 b, 0 ≤ h.eval s) ∨ (∀ s ∈ Set.Icc x2 b, h.eval s ≤ 0)) := by
  set c0 := h.coeff 0
  set c1 := h.coeff 1
  set c2 := h.coeff 2
  have heval : ∀ s : ℝ, h.eval s = c2 * s ^ 2 + c1 * s + c0 := by
    intro s
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [Finset.sum_range_succ, c0, c1, c2]; ring
  by_cases hc2 : c2 = 0
  · by_cases hc1 : c1 = 0
    · refine ⟨a, b, le_rfl, hab, le_rfl, ?_, ?_, ?_⟩
      · by_cases hc0 : 0 ≤ c0
        · left; intro s _; rw [heval s, hc2, hc1]; linarith
        · right; intro s _; rw [heval s, hc2, hc1]; linarith
      · by_cases hc0 : 0 ≤ c0
        · left; intro s _; rw [heval s, hc2, hc1]; linarith
        · right; intro s _; rw [heval s, hc2, hc1]; linarith
      · by_cases hc0 : 0 ≤ c0
        · left; intro s _; rw [heval s, hc2, hc1]; linarith
        · right; intro s _; rw [heval s, hc2, hc1]; linarith
    · let r := -c0 / c1
      let x1 := max a (min b r)
      have hax1 : a ≤ x1 := le_max_left _ _
      have hx1b : x1 ≤ b := max_le hab (min_le_left _ _)
      have hlin : ∀ s : ℝ, h.eval s = c1 * (s - r) := by
        intro s; rw [heval s, hc2]; dsimp [r]; field_simp [hc1]; ring
      refine ⟨x1, b, hax1, hx1b, le_rfl, ?_, ?_, ?_⟩
      · by_cases har : a ≤ r
        · have hx1_le : x1 ≤ r := max_le har (min_le_right _ _)
          by_cases hpos : 0 < c1
          · right; intro s hs; rw [hlin s]; have := le_trans hs.2 hx1_le; nlinarith
          · left; intro s hs; rw [hlin s]; have hc1n : c1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc1; have := le_trans hs.2 hx1_le; nlinarith
        · have hx1_eq : x1 = a := by dsimp [x1]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          by_cases h0 : 0 ≤ h.eval a
          · left; intro s hs; have : s = a := le_antisymm (by linarith [hs.2]) hs.1; rw [this]; exact h0
          · right; intro s hs; have : s = a := le_antisymm (by linarith [hs.2]) hs.1; rw [this]; linarith
      · by_cases hrb : r ≤ b
        · have hrx1 : r ≤ x1 := le_trans (by rw [min_eq_right hrb]) (le_max_right _ _)
          by_cases hpos : 0 < c1
          · left; intro s hs; rw [hlin s]; have := le_trans hrx1 hs.1; nlinarith
          · right; intro s hs; rw [hlin s]; have hc1n : c1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc1; have := le_trans hrx1 hs.1; nlinarith
        · have hx1_eq : x1 = b := by dsimp [x1]; rw [min_eq_left (by linarith), max_eq_right hab]
          by_cases h0 : 0 ≤ h.eval b
          · left; intro s hs; have : s = b := le_antisymm hs.2 (by linarith [hs.1]); rw [this]; exact h0
          · right; intro s hs; have : s = b := le_antisymm hs.2 (by linarith [hs.1]); rw [this]; linarith
      · by_cases hpos : 0 ≤ h.eval b
        · left; intro s hs; have : s = b := le_antisymm hs.2 hs.1; rw [this]; exact hpos
        · right; intro s hs; have : s = b := le_antisymm hs.2 hs.1; rw [this]; linarith
  · set Δ := c1 ^ 2 - 4 * c2 * c0
    by_cases hΔ : Δ ≤ 0
    · have hsign : (∀ s : ℝ, 0 ≤ h.eval s) ∨ (∀ s : ℝ, h.eval s ≤ 0) := by
        have hcomp : ∀ s : ℝ, 4 * c2 * h.eval s = (2 * c2 * s + c1) ^ 2 - Δ := by
          intro s; rw [heval s]; dsimp [Δ]; ring
        by_cases hc2p : 0 < c2
        · left; intro s
          have := hcomp s
          nlinarith [sq_nonneg (2 * c2 * s + c1)]
        · right; intro s
          have hc2n : c2 < 0 := lt_of_le_of_ne (not_lt.mp hc2p) hc2
          have := hcomp s
          nlinarith [sq_nonneg (2 * c2 * s + c1)]
      refine ⟨a, b, le_rfl, hab, le_rfl, ?_, ?_, ?_⟩
      · rcases hsign with hp | hn
        · left; intro s _; exact hp s
        · right; intro s _; exact hn s
      · rcases hsign with hp | hn
        · left; intro s _; exact hp s
        · right; intro s _; exact hn s
      · rcases hsign with hp | hn
        · left; intro s _; exact hp s
        · right; intro s _; exact hn s
    · push Not at hΔ
      let sΔ := Real.sqrt Δ
      have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt hΔ.le
      let r1 := (-c1 - sΔ) / (2 * c2)
      let r2 := (-c1 + sΔ) / (2 * c2)
      let u1 := min r1 r2
      let u2 := max r1 r2
      have hu12 : u1 ≤ u2 := le_trans (min_le_left _ _) (le_max_left _ _)
      have hfac : ∀ s : ℝ, h.eval s = c2 * ((s - u1) * (s - u2)) := by
        intro s
        have hmul : (s - u1) * (s - u2) = (s - r1) * (s - r2) := by
          dsimp [u1, u2]
          rcases le_total r1 r2 with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
          · rw [min_eq_right hle, max_eq_left hle]; ring
        have hquad : c2 * ((s - r1) * (s - r2)) = c2 * s ^ 2 + c1 * s + (c1 ^ 2 - sΔ ^ 2) / (4 * c2) := by
          dsimp [r1, r2]
          field_simp [hc2]; ring
        rw [hmul, hquad, hsΔ_sq, heval s]
        dsimp [Δ]
        field_simp [hc2]; ring
      let x1 := max a (min b u1)
      let x2 := max a (min b u2)
      have hax1 : a ≤ x1 := le_max_left _ _
      have hx12 : x1 ≤ x2 := max_le_max_left a (min_le_min_left b hu12)
      have hx2b : x2 ≤ b := max_le hab (min_le_left _ _)
      have hpiece : ∀ p q : ℝ, p ≤ q →
          ((∀ s ∈ Set.Icc p q, s ≤ u1) ∨ (∀ s ∈ Set.Icc p q, u1 ≤ s ∧ s ≤ u2) ∨
           (∀ s ∈ Set.Icc p q, u2 ≤ s) ∨ p = q) →
          ((∀ s ∈ Set.Icc p q, 0 ≤ h.eval s) ∨ (∀ s ∈ Set.Icc p q, h.eval s ≤ 0)) := by
        intro p q _ hcase
        rcases hcase with hL | hM | hR | heq
        · by_cases hc2p : 0 < c2
          · left; intro s hs; rw [hfac s]; have hsu1 := hL s hs
            have hprod : 0 ≤ (s - u1) * (s - u2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            exact mul_nonneg hc2p.le hprod
          · right; intro s hs; rw [hfac s]; have hsu1 := hL s hs
            have hc2n : c2 < 0 := lt_of_le_of_ne (not_lt.mp hc2p) hc2
            have hprod : 0 ≤ (s - u1) * (s - u2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            exact mul_nonpos_of_nonpos_of_nonneg hc2n.le hprod
        · by_cases hc2p : 0 < c2
          · right; intro s hs; rw [hfac s]; have hsu := hM s hs
            have hprod : (s - u1) * (s - u2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hsu.1]) (by linarith [hsu.2])
            exact mul_nonpos_of_nonneg_of_nonpos hc2p.le hprod
          · left; intro s hs; rw [hfac s]; have hsu := hM s hs
            have hc2n : c2 < 0 := lt_of_le_of_ne (not_lt.mp hc2p) hc2
            have hprod : (s - u1) * (s - u2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hsu.1]) (by linarith [hsu.2])
            exact mul_nonneg_of_nonpos_of_nonpos hc2n.le hprod
        · by_cases hc2p : 0 < c2
          · left; intro s hs; rw [hfac s]; have hsu2 := hR s hs
            have hprod : 0 ≤ (s - u1) * (s - u2) := mul_nonneg (by linarith) (by linarith)
            exact mul_nonneg hc2p.le hprod
          · right; intro s hs; rw [hfac s]; have hsu2 := hR s hs
            have hc2n : c2 < 0 := lt_of_le_of_ne (not_lt.mp hc2p) hc2
            have hprod : 0 ≤ (s - u1) * (s - u2) := mul_nonneg (by linarith) (by linarith)
            exact mul_nonpos_of_nonpos_of_nonneg hc2n.le hprod
        · subst heq
          by_cases h0 : 0 ≤ h.eval p
          · left; intro s hs; have : s = p := le_antisymm hs.2 hs.1; rw [this]; exact h0
          · right; intro s hs; have : s = p := le_antisymm hs.2 hs.1; rw [this]; linarith
      refine ⟨x1, x2, hax1, hx12, hx2b, hpiece a x1 hax1 ?_, hpiece x1 x2 hx12 ?_, hpiece x2 b hx2b ?_⟩
      · by_cases hau1 : a ≤ u1
        · left; intro s hs; exact le_trans hs.2 (max_le hau1 (min_le_right _ _))
        · right; right; right; dsimp [x1]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      · by_cases hlt : x1 = x2
        · right; right; right; exact hlt
        · right; left; intro s hs
          have h1 : u1 ≤ x1 := by
            by_cases hbu1 : b ≤ u1
            · exfalso
              have hx1b' : x1 = b := by dsimp [x1]; rw [min_eq_left hbu1, max_eq_right hab]
              have hx2b' : x2 = b := by dsimp [x2]; rw [min_eq_left (le_trans hbu1 hu12), max_eq_right hab]
              exact hlt (hx1b'.trans hx2b'.symm)
            · exact le_trans (by rw [min_eq_right (le_of_not_ge hbu1)]) (le_max_right _ _)
          have h2 : x2 ≤ u2 := by
            by_cases hau2 : a ≤ u2
            · exact max_le hau2 (min_le_right _ _)
            · exfalso
              have hx2a : x2 = a := by dsimp [x2]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
              have hx1a : x1 = a := by dsimp [x1]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
              exact hlt (hx1a.trans hx2a.symm)
          exact ⟨le_trans h1 hs.1, le_trans hs.2 h2⟩
      · by_cases hu2b : u2 ≤ b
        · right; right; left; intro s hs
          have : u2 ≤ x2 := le_trans (by rw [min_eq_right hu2b]) (le_max_right _ _)
          exact le_trans this hs.1
        · right; right; right; dsimp [x2]; rw [min_eq_left (by linarith), max_eq_right hab]

-- Base case of van der Corput on a single interval where φ'' has constant sign
set_option maxHeartbeats 1200000 in
lemma vdc_k1_monotone (φ : Polynomial ℝ) {a b Λ : ℝ}
    (ha : (-1 / 2 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ (3 / 2 : ℝ)) (hΛ : 0 < Λ)
    (hderiv : ∀ s ∈ Set.Icc a b, Λ ≤ |φ.derivative.eval s|)
    (hsign : (∀ s ∈ Set.Icc a b, 0 ≤ φ.derivative.derivative.eval s) ∨
             (∀ s ∈ Set.Icc a b, φ.derivative.derivative.eval s ≤ 0)) :
    ‖∫ s in a..b, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ 20 / Λ := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hne : ∀ s ∈ Set.Icc a b, φ.derivative.eval s ≠ 0 := fun s hs h0 => by
    have := hderiv s hs; rw [h0, abs_zero] at this; linarith
  let c : ℂ := (2 : ℂ) * (Real.pi : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hnorm_c : ‖c‖ = 2 * Real.pi := by
    dsimp [c]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
  let u : ℝ → ℂ := fun s => ((qPoly s / φ.derivative.eval s : ℝ) : ℂ) / c
  let u' : ℝ → ℂ := fun s =>
    (((qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s) /
      (φ.derivative.eval s) ^ 2 : ℝ) : ℂ) / c
  let v : ℝ → ℂ := fun s => eC (φ.eval s)
  let v' : ℝ → ℂ := fun s => (c * ((φ.derivative.eval s : ℝ) : ℂ)) * eC (φ.eval s)
  have hu_deriv : ∀ s ∈ Set.uIcc a b, HasDerivAt u (u' s) s := by
    intro s hs
    rw [huIcc] at hs
    have hdR : HasDerivAt (fun x => qPoly x / φ.derivative.eval x)
        ((qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s) /
          (φ.derivative.eval s) ^ 2) s :=
      (hasDerivAt_qPoly s).div (hasDerivAt_poly_eval φ.derivative s) (hne s hs)
    exact hdR.ofReal_comp.div_const c
  have hv_deriv : ∀ s ∈ Set.uIcc a b, HasDerivAt v (v' s) s := fun s _ =>
    hasDerivAt_eC_comp (hasDerivAt_poly_eval φ s)
  have hu'_cont : ContinuousOn u' (Set.uIcc a b) := by
    rw [huIcc]
    have hnum : Continuous (fun s => qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s) :=
      (continuous_qPoly'.mul φ.derivative.continuous).sub (continuous_qPoly.mul φ.derivative.derivative.continuous)
    have hden : Continuous (fun s => (φ.derivative.eval s) ^ 2) := φ.derivative.continuous.pow 2
    have hdiv : ContinuousOn (fun s => (qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s) /
        (φ.derivative.eval s) ^ 2) (Set.Icc a b) :=
      hnum.continuousOn.div hden.continuousOn (fun s hs => pow_ne_zero 2 (hne s hs))
    exact (Complex.continuous_ofReal.comp_continuousOn hdiv).div_const c
  have hv'_cont : ContinuousOn v' (Set.uIcc a b) := by
    have h1 : Continuous v' := by
      dsimp [v']; unfold eC
      exact (continuous_const.mul (Complex.continuous_ofReal.comp φ.derivative.continuous)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp φ.continuous)))
    exact h1.continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    (hu'_cont.intervalIntegrable) (hv'_cont.intervalIntegrable)
  have hlhs : ∫ s in a..b, (qPoly s : ℂ) * eC (φ.eval s) = ∫ s in a..b, u s * v' s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [huIcc] at hs
    dsimp [u, v']
    have hdne : ((φ.derivative.eval s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne s hs)
    push_cast
    field_simp [hc_ne, hdne]
  rw [hlhs, hibp]
  -- Bound boundary terms
  have hbd_b : ‖u b * v b‖ ≤ 3 / (2 * Real.pi * Λ) := by
    dsimp [u, v]
    rw [norm_mul, norm_eC, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs, hnorm_c, abs_div]
    have hqb := qPoly_bounds (le_trans ha hab) hb
    have hdb := hderiv b ⟨hab, le_rfl⟩
    have hq_le : |qPoly b| ≤ 3 := by rw [abs_of_nonneg hqb.1]; exact hqb.2.1
    rw [div_div]
    have hden_le : 2 * Real.pi * Λ ≤ |φ.derivative.eval b| * (2 * Real.pi) := by nlinarith [Real.pi_pos]
    exact div_le_div₀ (by norm_num) hq_le (by positivity) hden_le
  have hbd_a : ‖u a * v a‖ ≤ 3 / (2 * Real.pi * Λ) := by
    dsimp [u, v]
    rw [norm_mul, norm_eC, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs, hnorm_c, abs_div]
    have hqa := qPoly_bounds ha (le_trans hab hb)
    have hda := hderiv a ⟨le_rfl, hab⟩
    have hq_le : |qPoly a| ≤ 3 := by rw [abs_of_nonneg hqa.1]; exact hqa.2.1
    rw [div_div]
    have hden_le : 2 * Real.pi * Λ ≤ |φ.derivative.eval a| * (2 * Real.pi) := by nlinarith [Real.pi_pos]
    exact div_le_div₀ (by norm_num) hq_le (by positivity) hden_le
  -- Bound integral of u' * v
  have hint_bound : ‖∫ s in a..b, u' s * v s‖ ≤ (32 + 6) / (2 * Real.pi * Λ) := by
    have hle1 : ‖∫ s in a..b, u' s * v s‖ ≤ ∫ s in a..b, ‖u' s * v s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hpw : ∀ s ∈ Set.Icc a b,
        ‖u' s * v s‖ ≤ (1 / (2 * Real.pi)) * (16 / Λ + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2)) := by
      intro s hs
      dsimp [u', v]
      rw [norm_mul, norm_eC, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs, hnorm_c,
          abs_div, abs_of_nonneg (sq_nonneg (φ.derivative.eval s))]
      have hqs := qPoly_bounds (le_trans ha hs.1) (le_trans hs.2 hb)
      have hds := hderiv s hs
      have hnum : |qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s| ≤
          16 * |φ.derivative.eval s| + 3 * |φ.derivative.derivative.eval s| := by
        calc |qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s|
            ≤ |qPoly' s * φ.derivative.eval s| + |qPoly s * φ.derivative.derivative.eval s| := abs_sub _ _
          _ = |qPoly' s| * |φ.derivative.eval s| + |qPoly s| * |φ.derivative.derivative.eval s| := by
                rw [abs_mul, abs_mul]
          _ ≤ 16 * |φ.derivative.eval s| + 3 * |φ.derivative.derivative.eval s| := by
                have hq_abs : |qPoly s| ≤ 3 := by rw [abs_of_nonneg hqs.1]; exact hqs.2.1
                exact add_le_add (mul_le_mul_of_nonneg_right hqs.2.2.1 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hq_abs (abs_nonneg _))
      have hdiv_le : |qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s| /
          (φ.derivative.eval s) ^ 2 ≤
          16 / Λ + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2) := by
        have hsq_pos : 0 < (φ.derivative.eval s) ^ 2 := sq_pos_of_ne_zero (hne s hs)
        calc _ ≤ (16 * |φ.derivative.eval s| + 3 * |φ.derivative.derivative.eval s|) / (φ.derivative.eval s) ^ 2 :=
                div_le_div_of_nonneg_right hnum hsq_pos.le
          _ = 16 / |φ.derivative.eval s| + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2) := by
                rw [add_div, ← sq_abs (φ.derivative.eval s)]
                have ha_ne : |φ.derivative.eval s| ≠ 0 := abs_ne_zero.mpr (hne s hs)
                field_simp [ha_ne]
          _ ≤ 16 / Λ + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2) := by
                have h1 : 16 / |φ.derivative.eval s| ≤ 16 / Λ :=
                  div_le_div_of_nonneg_left (by norm_num) hΛ hds
                linarith
      calc _ ≤ (16 / Λ + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2)) / (2 * Real.pi) :=
              div_le_div_of_nonneg_right hdiv_le (by positivity)
        _ = (1 / (2 * Real.pi)) * (16 / Λ + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2)) := by ring
    have hcont_rhs : ContinuousOn (fun s => |φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2) (Set.Icc a b) :=
      (continuous_abs.comp φ.derivative.derivative.continuous).continuousOn.div
        (φ.derivative.continuous.pow 2).continuousOn (fun s hs => pow_ne_zero 2 (hne s hs))
    have hint_u'v : IntervalIntegrable (fun s => ‖u' s * v s‖) volume a b := by
      have hv_cont : Continuous v := by
        dsimp [v]; unfold eC
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp φ.continuous))
      exact (hu'_cont.mul hv_cont.continuousOn).norm.intervalIntegrable
    have hint_rhs : IntervalIntegrable (fun s => (1 / (2 * Real.pi)) *
        (16 / Λ + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2))) volume a b := by
      have hc : ContinuousOn (fun s => (1 / (2 * Real.pi)) *
          (16 / Λ + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2))) (Set.uIcc a b) := by
        rw [huIcc]
        exact continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hcont_rhs))
      exact hc.intervalIntegrable
    have hle2 : ∫ s in a..b, ‖u' s * v s‖ ≤
        ∫ s in a..b, (1 / (2 * Real.pi)) * (16 / Λ + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2)) :=
      intervalIntegral.integral_mono_on hab hint_u'v hint_rhs hpw
    have hftc : ∫ s in a..b, |φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2 ≤ 2 / Λ := by
      have hderiv_inv : ∀ s ∈ Set.uIcc a b,
          HasDerivAt (fun x => -(1 / φ.derivative.eval x))
            (φ.derivative.derivative.eval s / (φ.derivative.eval s) ^ 2) s := by
        intro s hs
        rw [huIcc] at hs
        have h1 := ((hasDerivAt_poly_eval φ.derivative s).inv (hne s hs)).neg
        convert h1 using 1
        · ext x; simp
        · ring
      have hcont_f : ContinuousOn (fun s => φ.derivative.derivative.eval s / (φ.derivative.eval s) ^ 2) (Set.uIcc a b) := by
        rw [huIcc]
        exact φ.derivative.derivative.continuous.continuousOn.div
          (φ.derivative.continuous.pow 2).continuousOn (fun s hs => pow_ne_zero 2 (hne s hs))
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hcont_f.intervalIntegrable
      have habs_val : |-(1 / φ.derivative.eval b) - -(1 / φ.derivative.eval a)| ≤ 2 / Λ := by
        calc |-(1 / φ.derivative.eval b) - -(1 / φ.derivative.eval a)|
            = |1 / φ.derivative.eval a - 1 / φ.derivative.eval b| := by ring_nf
          _ ≤ |1 / φ.derivative.eval a| + |1 / φ.derivative.eval b| := abs_sub _ _
          _ = 1 / |φ.derivative.eval a| + 1 / |φ.derivative.eval b| := by rw [abs_div, abs_div, abs_one]
          _ ≤ 1 / Λ + 1 / Λ := add_le_add (one_div_le_one_div_of_le hΛ (hderiv a ⟨le_rfl, hab⟩))
                (one_div_le_one_div_of_le hΛ (hderiv b ⟨hab, le_rfl⟩))
          _ = 2 / Λ := by ring
      rcases hsign with hpos | hneg
      · have hcongr : ∫ s in a..b, |φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2 =
            ∫ s in a..b, φ.derivative.derivative.eval s / (φ.derivative.eval s) ^ 2 := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [huIcc] at hs; rw [abs_of_nonneg (hpos s hs)]
        rw [hcongr, hval]
        exact le_trans (le_abs_self _) habs_val
      · have hcongr : ∫ s in a..b, |φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2 =
            -(∫ s in a..b, φ.derivative.derivative.eval s / (φ.derivative.eval s) ^ 2) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [huIcc] at hs; rw [abs_of_nonpos (hneg s hs), neg_div]
        rw [hcongr, hval]
        exact le_trans (neg_le_abs _) habs_val
    have hsplit_int :
        ∫ s in a..b, (1 / (2 * Real.pi)) * (16 / Λ + 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2)) =
        (1 / (2 * Real.pi)) * ((b - a) * (16 / Λ) + 3 * ∫ s in a..b, |φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2) := by
      have h3int : IntervalIntegrable (fun s => 3 * (|φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2)) volume a b :=
        (continuousOn_const.mul hcont_rhs).intervalIntegrable_of_Icc hab
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const h3int,
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    calc ‖∫ s in a..b, u' s * v s‖
        ≤ (1 / (2 * Real.pi)) * ((b - a) * (16 / Λ) +
            3 * ∫ s in a..b, |φ.derivative.derivative.eval s| / (φ.derivative.eval s) ^ 2) := by
          rw [← hsplit_int]; exact le_trans hle1 hle2
      _ ≤ (1 / (2 * Real.pi)) * (2 * (16 / Λ) + 3 * (2 / Λ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hba : b - a ≤ 2 := by linarith
          have h1 : (b - a) * (16 / Λ) ≤ 2 * (16 / Λ) := mul_le_mul_of_nonneg_right hba (by positivity)
          linarith
      _ = (32 + 6) / (2 * Real.pi * Λ) := by ring
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have htot : ‖u b * v b - u a * v a - ∫ s in a..b, u' s * v s‖ ≤ 44 / (2 * Real.pi * Λ) := by
    calc ‖u b * v b - u a * v a - ∫ s in a..b, u' s * v s‖
        ≤ ‖u b * v b - u a * v a‖ + ‖∫ s in a..b, u' s * v s‖ := norm_sub_le _ _
      _ ≤ (‖u b * v b‖ + ‖u a * v a‖) + ‖∫ s in a..b, u' s * v s‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (3 / (2 * Real.pi * Λ) + 3 / (2 * Real.pi * Λ)) + (32 + 6) / (2 * Real.pi * Λ) := by
            exact add_le_add (add_le_add hbd_b hbd_a) hint_bound
      _ = 44 / (2 * Real.pi * Λ) := by ring
  have h44 : 44 / (2 * Real.pi * Λ) ≤ 20 / Λ := by
    have hden : 0 < 2 * Real.pi * Λ := by positivity
    rw [div_le_div_iff₀ hden hΛ]
    nlinarith
  exact le_trans htot h44

lemma vdc_k1 (φ : Polynomial ℝ) (hdeg : φ.natDegree ≤ 4) {a b Λ : ℝ}
    (ha : (-1 / 2 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ (3 / 2 : ℝ)) (hΛ : 0 < Λ)
    (hderiv : ∀ s ∈ Set.Icc a b, Λ ≤ |φ.derivative.eval s|) :
    ‖∫ s in a..b, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ 60 / Λ := by
  have hdeg2 : φ.derivative.derivative.natDegree ≤ 2 := by
    have h1 : φ.derivative.natDegree ≤ 3 := le_trans (Polynomial.natDegree_derivative_le φ) (by omega)
    exact le_trans (Polynomial.natDegree_derivative_le φ.derivative) (by omega)
  obtain ⟨x1, x2, hax1, hx12, hx2b, hs1, hs2, hs3⟩ := quad_sign_split φ.derivative.derivative hdeg2 hab
  have hcont : Continuous (fun s => (qPoly s : ℂ) * eC (φ.eval s)) := by
    have hq : Continuous qPoly := by unfold qPoly; fun_prop
    unfold eC
    exact (Complex.continuous_ofReal.comp hq).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp φ.continuous)))
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) a x1) (hcont.intervalIntegrable (μ := volume) x1 b)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) x1 x2) (hcont.intervalIntegrable (μ := volume) x2 b)).symm
  rw [hsplit1, hsplit2]
  have hb1 := vdc_k1_monotone φ ha hax1 (le_trans (le_trans hx12 hx2b) hb) hΛ
    (fun s hs => hderiv s ⟨hs.1, le_trans hs.2 (le_trans hx12 hx2b)⟩) hs1
  have hb2 := vdc_k1_monotone φ (le_trans ha hax1) hx12 (le_trans hx2b hb) hΛ
    (fun s hs => hderiv s ⟨le_trans hax1 hs.1, le_trans hs.2 hx2b⟩) hs2
  have hb3 := vdc_k1_monotone φ (le_trans ha (le_trans hax1 hx12)) hx2b hb hΛ
    (fun s hs => hderiv s ⟨le_trans (le_trans hax1 hx12) hs.1, hs.2⟩) hs3
  calc ‖(∫ s in a..x1, _) + ((∫ s in x1..x2, _) + (∫ s in x2..b, _))‖
      ≤ ‖∫ s in a..x1, _‖ + ‖(∫ s in x1..x2, _) + (∫ s in x2..b, _)‖ := norm_add_le _ _
    _ ≤ ‖∫ s in a..x1, _‖ + (‖∫ s in x1..x2, _‖ + ‖∫ s in x2..b, _‖) := by
          exact add_le_add le_rfl (norm_add_le _ _)
    _ ≤ 20 / Λ + (20 / Λ + 20 / Λ) := add_le_add hb1 (add_le_add hb2 hb3)
    _ = 60 / Λ := by ring

-- Inductive step for van der Corput: reduces k-th derivative bound to (k-1)-th derivative bound
lemma vdc_step (φ : Polynomial ℝ) (k : ℕ) (hk : 2 ≤ k) {Cprev : ℝ} (hCp : 0 < Cprev)
    (hprev : ∀ a' b' Λ' : ℝ, (-1 / 2 : ℝ) ≤ a' → a' ≤ b' → b' ≤ (3 / 2 : ℝ) → 0 < Λ' →
      (∀ s ∈ Set.Icc a' b', Λ' ≤ |(Polynomial.derivative^[k - 1] φ).eval s|) →
      ‖∫ s in a'..b', (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ Cprev * Λ' ^ (-(1 / ((k - 1 : ℕ) : ℝ))))
    {a b Λ : ℝ} (ha : (-1 / 2 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ (3 / 2 : ℝ)) (hΛ : 0 < Λ)
    (hderiv : ∀ s ∈ Set.Icc a b, Λ ≤ |(Polynomial.derivative^[k] φ).eval s|) :
    ‖∫ s in a..b, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ (6 + 2 * Cprev) * Λ ^ (-(1 / (k : ℝ))) := by
  set g := Polynomial.derivative^[k - 1] φ
  have hg' : g.derivative = Polynomial.derivative^[k] φ := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq, Function.iterate_succ_apply']
  rw [← hg'] at hderiv
  -- g' has constant sign on [a, b] by IVT
  have hsign : (∀ s ∈ Set.Icc a b, Λ ≤ g.derivative.eval s) ∨
      (∀ s ∈ Set.Icc a b, g.derivative.eval s ≤ -Λ) := by
    by_cases ha_pos : 0 ≤ g.derivative.eval a
    · left; intro s hs
      have hne : ∀ x ∈ Set.Icc a b, g.derivative.eval x ≠ 0 := fun x hx h0 => by
        have := hderiv x hx; rw [h0, abs_zero] at this; linarith
      have hs_pos : 0 ≤ g.derivative.eval s := by
        by_contra hneg
        push Not at hneg
        have h0mem : (0 : ℝ) ∈ Set.Icc (g.derivative.eval s) (g.derivative.eval a) := ⟨hneg.le, ha_pos⟩
        have hivt := intermediate_value_Icc' hs.1 g.derivative.continuous.continuousOn h0mem
        obtain ⟨c, hc, hc0⟩ := hivt
        exact hne c ⟨hc.1, le_trans hc.2 hs.2⟩ hc0
      have := hderiv s hs; rwa [abs_of_nonneg hs_pos] at this
    · right; intro s hs
      push Not at ha_pos
      have hne : ∀ x ∈ Set.Icc a b, g.derivative.eval x ≠ 0 := fun x hx h0 => by
        have := hderiv x hx; rw [h0, abs_zero] at this; linarith
      have hs_neg : g.derivative.eval s ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have h0mem : (0 : ℝ) ∈ Set.Icc (g.derivative.eval a) (g.derivative.eval s) := ⟨ha_pos.le, hpos.le⟩
        have hivt := intermediate_value_Icc hs.1 g.derivative.continuous.continuousOn h0mem
        obtain ⟨c, hc, hc0⟩ := hivt
        exact hne c ⟨hc.1, le_trans hc.2 hs.2⟩ hc0
      have := hderiv s hs; rw [abs_of_nonpos hs_neg] at this; linarith
  -- MVT lower bound on |g(x) - g(y)|
  have hmvt : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      Λ * (y - x) ≤ |g.eval y - g.eval x| := by
    intro x y hx hy hxy
    by_cases heq : x = y
    · subst heq; simp
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => g.eval t) (fun t => g.derivative.eval t)
        hlt g.continuous.continuousOn (fun t _ => hasDerivAt_poly_eval g t)
      have hdiff : g.eval y - g.eval x = g.derivative.eval c * (y - x) :=
        (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
      rw [hdiff, abs_mul, abs_of_nonneg (show 0 ≤ y - x by linarith)]
      have hc_mem : c ∈ Set.Icc a b := ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩
      exact mul_le_mul_of_nonneg_right (hderiv c hc_mem) (show 0 ≤ y - x by linarith)
  -- Helper: trivial bound on an interval of length <= L
  have htriv : ∀ u v : ℝ, (-1 / 2 : ℝ) ≤ u → u ≤ v → v ≤ (3 / 2 : ℝ) →
      ‖∫ s in u..v, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ 3 * (v - u) := by
    intro u v hu huv hv
    calc ‖∫ s in u..v, (qPoly s : ℂ) * eC (φ.eval s)‖
        ≤ ∫ s in u..v, ‖(qPoly s : ℂ) * eC (φ.eval s)‖ := intervalIntegral.norm_integral_le_integral_norm huv
      _ ≤ ∫ _ in u..v, (3 : ℝ) := by
          refine intervalIntegral.integral_mono_on huv ?_ intervalIntegrable_const fun s hs => ?_
          · have hq : Continuous qPoly := by unfold qPoly; fun_prop
            have hce : Continuous (fun s => eC (φ.eval s)) := by
              unfold eC
              exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp φ.continuous))
            exact ((Complex.continuous_ofReal.comp hq).mul hce).norm.intervalIntegrable u v
          · rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
            have hqs := qPoly_bounds (le_trans hu hs.1) (le_trans hs.2 hv)
            rw [abs_of_nonneg hqs.1]; exact hqs.2.1
      _ = 3 * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  let δ : ℝ := Λ ^ (-(1 / (k : ℝ)))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hΛ _
  let Λ' : ℝ := Λ * δ
  have hΛ'_pos : 0 < Λ' := mul_pos hΛ hδ_pos
  have hΛ'_rpow : Λ' ^ (-(1 / ((k - 1 : ℕ) : ℝ))) = δ := by
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - 1 ≠ 0 by omega)
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    dsimp [Λ', δ]
    have hprod : Λ * Λ ^ (-(1 / (k : ℝ))) = Λ ^ (1 + -(1 / (k : ℝ))) := by
      rw [Real.rpow_add hΛ, Real.rpow_one]
    rw [hprod, ← Real.rpow_mul hΛ.le]
    congr 1
    rw [hsub]
    field_simp [hk_ne, show (k : ℝ) - 1 ≠ 0 by rw [← hsub]; exact hk1_ne]
    ring
  have hcont : Continuous (fun s => (qPoly s : ℂ) * eC (φ.eval s)) := by
    have hq : Continuous qPoly := by unfold qPoly; fun_prop
    unfold eC
    exact (Complex.continuous_ofReal.comp hq).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp φ.continuous)))
  -- Find a point c in [a, b] where |g(s)| >= Λ * |s - c| for all s in [a, b]!
  have hex_c : ∃ c ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, Λ * |s - c| ≤ |g.eval s| := by
    rcases hsign with hpos | hneg
    · -- g is increasing with slope >= Λ
      have hinc : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
          g.eval x + Λ * (y - x) ≤ g.eval y := by
        intro x y hx hy hxy
        by_cases heq : x = y
        · subst heq; linarith
        · have hlt : x < y := lt_of_le_of_ne hxy heq
          obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => g.eval s) (fun s => g.derivative.eval s)
            hlt g.continuous.continuousOn (fun s _ => hasDerivAt_poly_eval g s)
          have hdiff : g.eval y - g.eval x = g.derivative.eval t * (y - x) := by
            have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
            field_simp [hne] at hslope; linarith
          have ht_mem : t ∈ Set.Icc a b := ⟨le_trans hx.1 ht.1.le, le_trans ht.2.le hy.2⟩
          have := hpos t ht_mem
          nlinarith
      by_cases ha0 : 0 ≤ g.eval a
      · refine ⟨a, ⟨le_rfl, hab⟩, fun s hs => ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have h1 := hinc a s ⟨le_rfl, hab⟩ hs hs.1
        have hs0 : 0 ≤ g.eval s := by nlinarith [hs.1]
        rw [abs_of_nonneg hs0]; linarith
      · by_cases hb0 : g.eval b ≤ 0
        · refine ⟨b, ⟨hab, le_rfl⟩, fun s hs => ?_⟩
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          have h1 := hinc s b hs ⟨hab, le_rfl⟩ hs.2
          have hs0 : g.eval s ≤ 0 := by nlinarith [hs.2]
          rw [abs_of_nonpos hs0]; linarith
        · push Not at ha0 hb0
          obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab g.continuous.continuousOn ⟨ha0.le, hb0.le⟩
          dsimp only at hc0
          refine ⟨c, hc, fun s hs => ?_⟩
          rcases le_total c s with hcs | hsc
          · have := hmvt c s hc hs hcs
            rw [hc0, sub_zero] at this
            rwa [abs_of_nonneg (sub_nonneg.mpr hcs)]
          · have := hmvt s c hs hc hsc
            rw [hc0, zero_sub, abs_neg] at this
            rw [abs_of_nonpos (sub_nonpos.mpr hsc)]; linarith
    · -- g is decreasing with slope <= -Λ
      have hdec : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
          g.eval y + Λ * (y - x) ≤ g.eval x := by
        intro x y hx hy hxy
        by_cases heq : x = y
        · subst heq; linarith
        · have hlt : x < y := lt_of_le_of_ne hxy heq
          obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => g.eval s) (fun s => g.derivative.eval s)
            hlt g.continuous.continuousOn (fun s _ => hasDerivAt_poly_eval g s)
          have hdiff : g.eval y - g.eval x = g.derivative.eval t * (y - x) := by
            have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
            field_simp [hne] at hslope; linarith
          have ht_mem : t ∈ Set.Icc a b := ⟨le_trans hx.1 ht.1.le, le_trans ht.2.le hy.2⟩
          have := hneg t ht_mem
          nlinarith
      by_cases ha0 : g.eval a ≤ 0
      · refine ⟨a, ⟨le_rfl, hab⟩, fun s hs => ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have h1 := hdec a s ⟨le_rfl, hab⟩ hs hs.1
        have hs0 : g.eval s ≤ 0 := by nlinarith [hs.1]
        rw [abs_of_nonpos hs0]; linarith
      · by_cases hb0 : 0 ≤ g.eval b
        · refine ⟨b, ⟨hab, le_rfl⟩, fun s hs => ?_⟩
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          have h1 := hdec s b hs ⟨hab, le_rfl⟩ hs.2
          have hs0 : 0 ≤ g.eval s := by nlinarith [hs.2]
          rw [abs_of_nonneg hs0]; linarith
        · push Not at ha0 hb0
          obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab g.continuous.continuousOn ⟨hb0.le, ha0.le⟩
          dsimp only at hc0
          refine ⟨c, hc, fun s hs => ?_⟩
          rcases le_total c s with hcs | hsc
          · have := hmvt c s hc hs hcs
            rw [hc0, sub_zero] at this
            rwa [abs_of_nonneg (sub_nonneg.mpr hcs)]
          · have := hmvt s c hs hc hsc
            rw [hc0, zero_sub, abs_neg] at this
            rw [abs_of_nonpos (sub_nonpos.mpr hsc)]; linarith
  obtain ⟨c, hc, hc_bound⟩ := hex_c
  let p := max a (c - δ)
  let q := min b (c + δ)
  have hap : a ≤ p := le_max_left _ _
  have hpq : p ≤ q := max_le (le_min hab (by linarith [hc.1])) (le_min (by linarith [hc.2]) (by linarith))
  have hqb : q ≤ b := min_le_left _ _
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) a p) (hcont.intervalIntegrable (μ := volume) p b)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) p q) (hcont.intervalIntegrable (μ := volume) q b)).symm
  rw [hsplit1, hsplit2]
  have hmid : ‖∫ s in p..q, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ 6 * δ := by
    have h1 := htriv p q (le_trans ha hap) hpq (le_trans hqb hb)
    have hqp : q - p ≤ 2 * δ := by
      have h1' : q ≤ c + δ := min_le_right _ _
      have h2' : c - δ ≤ p := le_max_right _ _
      linarith
    linarith
  have hleft : ‖∫ s in a..p, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ Cprev * δ := by
    by_cases heq : a = p
    · rw [heq, intervalIntegral.integral_same, norm_zero]; positivity
    · have hp_eq : p = c - δ := by
        dsimp [p] at heq ⊢
        rcases le_total a (c - δ) with h | h
        · exact max_eq_right h
        · exfalso; exact heq (max_eq_left h).symm
      have hbL := hprev a p Λ' ha hap (le_trans (le_trans hpq hqb) hb) hΛ'_pos fun s hs => by
        have hsc : δ ≤ |s - c| := by
          have : s ≤ c - δ := by rw [← hp_eq]; exact hs.2
          rw [abs_of_nonpos (by linarith)]; linarith
        exact le_trans (mul_le_mul_of_nonneg_left hsc hΛ.le)
          (hc_bound s ⟨hs.1, le_trans hs.2 (le_trans hpq hqb)⟩)
      rwa [hΛ'_rpow] at hbL
  have hright : ‖∫ s in q..b, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ Cprev * δ := by
    by_cases heq : q = b
    · rw [heq, intervalIntegral.integral_same, norm_zero]; positivity
    · have hq_eq : q = c + δ := by
        dsimp [q] at heq ⊢
        rcases le_total b (c + δ) with h | h
        · exfalso; exact heq (min_eq_left h)
        · exact min_eq_right h
      have hbR := hprev q b Λ' (le_trans ha (le_trans hap hpq)) hqb hb hΛ'_pos fun s hs => by
        have hsc : δ ≤ |s - c| := by
          have : c + δ ≤ s := by rw [← hq_eq]; exact hs.1
          rw [abs_of_nonneg (by linarith)]; linarith
        exact le_trans (mul_le_mul_of_nonneg_left hsc hΛ.le)
          (hc_bound s ⟨le_trans (le_trans hap hpq) hs.1, hs.2⟩)
      rwa [hΛ'_rpow] at hbR
  calc ‖(∫ s in a..p, _) + ((∫ s in p..q, _) + (∫ s in q..b, _))‖
      ≤ ‖∫ s in a..p, _‖ + ‖(∫ s in p..q, _) + (∫ s in q..b, _)‖ := norm_add_le _ _
    _ ≤ ‖∫ s in a..p, _‖ + (‖∫ s in p..q, _‖ + ‖∫ s in q..b, _‖) := add_le_add le_rfl (norm_add_le _ _)
    _ ≤ Cprev * δ + (6 * δ + Cprev * δ) := add_le_add hleft (add_le_add hmid hright)
    _ = (6 + 2 * Cprev) * δ := by ring

lemma vdc_poly_bound (φ : Polynomial ℝ) (hdeg : φ.natDegree ≤ 4) {d : ℕ} (hd3 : 3 ≤ d) (hd4 : d ≤ 4)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hderiv : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2), Λ ≤ |(Polynomial.derivative^[d] φ).eval s|) :
    ‖∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (qPoly s : ℂ) * eC (φ.eval s)‖ ≤
      600 * Λ ^ (-(1 / (d : ℝ))) := by
  have hk1 : ∀ a b Λ' : ℝ, (-1 / 2 : ℝ) ≤ a → a ≤ b → b ≤ (3 / 2 : ℝ) → 0 < Λ' →
      (∀ s ∈ Set.Icc a b, Λ' ≤ |(Polynomial.derivative^[1] φ).eval s|) →
      ‖∫ s in a..b, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ 60 * Λ' ^ (-(1 / ((1 : ℕ) : ℝ))) := by
    intro a b Λ' ha hab hb hΛ' hder
    have h1 := vdc_k1 φ hdeg ha hab hb hΛ' (by simpa using hder)
    have hrpow : Λ' ^ (-(1 / ((1 : ℕ) : ℝ))) = 1 / Λ' := by
      simp [Real.rpow_neg_one]
    rw [hrpow]; calc _ ≤ 60 / Λ' := h1
      _ = 60 * (1 / Λ') := by ring
  have hk2 : ∀ a b Λ' : ℝ, (-1 / 2 : ℝ) ≤ a → a ≤ b → b ≤ (3 / 2 : ℝ) → 0 < Λ' →
      (∀ s ∈ Set.Icc a b, Λ' ≤ |(Polynomial.derivative^[2] φ).eval s|) →
      ‖∫ s in a..b, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ 126 * Λ' ^ (-(1 / ((2 : ℕ) : ℝ))) := by
    intro a b Λ' ha hab hb hΛ' hder
    have h2 := vdc_step φ 2 (by omega) (by norm_num : (0 : ℝ) < 60) hk1 ha hab hb hΛ' hder
    linarith
  have hk3 : ∀ a b Λ' : ℝ, (-1 / 2 : ℝ) ≤ a → a ≤ b → b ≤ (3 / 2 : ℝ) → 0 < Λ' →
      (∀ s ∈ Set.Icc a b, Λ' ≤ |(Polynomial.derivative^[3] φ).eval s|) →
      ‖∫ s in a..b, (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ 258 * Λ' ^ (-(1 / ((3 : ℕ) : ℝ))) := by
    intro a b Λ' ha hab hb hΛ' hder
    have h3 := vdc_step φ 3 (by omega) (by norm_num : (0 : ℝ) < 126) hk2 ha hab hb hΛ' hder
    linarith
  interval_cases d
  · have h3 := hk3 (-1 / 2) (3 / 2) Λ le_rfl (by norm_num) le_rfl hΛ hderiv
    have hnn : 0 ≤ Λ ^ (-(1 / ((3 : ℕ) : ℝ))) := by positivity
    linarith
  · have h4 := vdc_step φ 4 (by omega) (by norm_num : (0 : ℝ) < 258) hk3
      le_rfl (by norm_num) le_rfl hΛ hderiv
    have hnn : 0 ≤ Λ ^ (-(1 / ((4 : ℕ) : ℝ))) := by positivity
    linarith

-- Oscillatory integral I_M(β, γ)
noncomputable def oscInt (P : Polynomial ℤ) (M : ℕ) (β γ : ℝ) : ℂ :=
  ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
    (qPoly s : ℂ) * eC (β * (polyR P).eval ((M : ℝ) * s) - γ * (M : ℝ) * s)

-- Phase polynomial φ(s) = β * P_R(M s) - γ M s
noncomputable def phasePoly (P : Polynomial ℤ) (M : ℕ) (β γ : ℝ) : Polynomial ℝ :=
  Polynomial.C β * ((polyR P).comp (Polynomial.C (M : ℝ) * Polynomial.X)) -
  Polynomial.C (γ * (M : ℝ)) * Polynomial.X

lemma phasePoly_eval (P : Polynomial ℤ) (M : ℕ) (β γ s : ℝ) :
    (phasePoly P M β γ).eval s = β * (polyR P).eval ((M : ℝ) * s) - γ * (M : ℝ) * s := by
  unfold phasePoly
  simp [Polynomial.eval_comp]

lemma phasePoly_natDegree (P : Polynomial ℤ) (hdeg : P.natDegree ≤ 4) (M : ℕ) (β γ : ℝ) :
    (phasePoly P M β γ).natDegree ≤ 4 := by
  unfold phasePoly
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans Polynomial.natDegree_comp_le ?_
    have h1 : (Polynomial.C (M : ℝ) * Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    rw [polyR_natDegree]
    exact le_trans (Nat.mul_le_mul_left _ h1) (by omega)
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)

lemma oscInt_vdc_bound (P : Polynomial ℤ) (hd3 : 3 ≤ P.natDegree) (hd4 : P.natDegree ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ β γ : ℝ,
      ‖oscInt P M β γ‖ ≤ C * (1 + (M : ℝ) ^ P.natDegree * |β|) ^ (-(1 / (P.natDegree : ℝ))) := by
  set d := P.natDegree
  have hPne : P ≠ 0 := by
    intro h0; have hd0 : d = 0 := by dsimp [d]; rw [h0, Polynomial.natDegree_zero]
    omega
  have hLpos : 0 < |(P.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hPne)
  let cfac : ℝ := (Nat.factorial d : ℝ) * |(P.leadingCoeff : ℝ)|
  have hcfac_pos : 0 < cfac := mul_pos (by exact_mod_cast Nat.factorial_pos d) hLpos
  refine ⟨max 20 (600 * (2 / cfac) ^ (1 / (d : ℝ))), by positivity, fun M hM β γ => ?_⟩
  have htriv : ‖oscInt P M β γ‖ ≤ 6 := by
    unfold oscInt
    calc ‖∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), _‖
        ≤ ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), ‖(qPoly s : ℂ) * eC _‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ _ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (3 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const fun s hs => ?_
            · have hq : Continuous qPoly := by unfold qPoly; fun_prop
              have he : Continuous (fun s : ℝ => eC (β * (polyR P).eval ((M : ℝ) * s) - γ * (M : ℝ) * s)) := by
                unfold eC
                exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  ((continuous_const.mul ((polyR P).continuous.comp (continuous_const.mul continuous_id))).sub
                    (continuous_const.mul continuous_id))))
              exact ((Complex.continuous_ofReal.comp hq).mul he).norm.intervalIntegrable _ _
            · rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
              have hqs := qPoly_bounds hs.1 hs.2
              rw [abs_of_nonneg hqs.1]; exact hqs.2.1
      _ = 6 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  by_cases hsmall : (M : ℝ) ^ d * |β| ≤ 1
  · have h1le : (1 + (M : ℝ) ^ d * |β|) ≤ 2 := by linarith
    have hpow : (2 : ℝ) ^ (-(1 / (d : ℝ))) ≤ (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h1le (by positivity))
    have h2ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (d : ℝ))) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      apply inv_anti₀ (by positivity)
      have h1d : (1 / (d : ℝ)) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (show 0 < d by omega))]; exact_mod_cast (show 1 ≤ d by omega)
      calc (2 : ℝ) ^ (1 / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1d
        _ = 2 := Real.rpow_one 2
    have hCge : (20 : ℝ) ≤ max 20 (600 * (2 / cfac) ^ (1 / (d : ℝ))) := le_max_left _ _
    have hr_pos : 0 ≤ (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) := by positivity
    calc ‖oscInt P M β γ‖ ≤ 6 := htriv
      _ ≤ 20 * (1 / 2 : ℝ) := by norm_num
      _ ≤ 20 * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans h2ge hpow) (by norm_num)
      _ ≤ max 20 (600 * (2 / cfac) ^ (1 / (d : ℝ))) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hCge hr_pos
  · push Not at hsmall
    -- Compute the d-th derivative of phasePoly P M β γ!
    let φ := phasePoly P M β γ
    have hφ_eval : ∀ s : ℝ, (Polynomial.derivative^[d] φ).eval s =
        (Nat.factorial d : ℝ) * (P.leadingCoeff : ℝ) * (M : ℝ) ^ d * β := by
      intro s
      have hpr_deg : (polyR P).natDegree = d := polyR_natDegree P
      have hpr_eval : ∀ x : ℝ, (polyR P).eval x =
          (P.coeff 0 : ℝ) + (P.coeff 1 : ℝ) * x + (P.coeff 2 : ℝ) * x ^ 2 +
          (P.coeff 3 : ℝ) * x ^ 3 + (P.coeff 4 : ℝ) * x ^ 4 := by
        intro x
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by omega : (polyR P).natDegree ≤ 4))]
        simp [Finset.sum_range_succ, polyR]
      -- Compute derivative^d explicitly for d = 3 and d = 4
      have hφ_eq : φ =
          Polynomial.C (β * (P.coeff 0 : ℝ)) +
          Polynomial.C (β * (P.coeff 1 : ℝ) * (M : ℝ) - γ * (M : ℝ)) * Polynomial.X +
          Polynomial.C (β * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (β * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C (β * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4) * Polynomial.X ^ 4 := by
        apply Polynomial.funext
        intro x
        rw [phasePoly_eval, hpr_eval ((M : ℝ) * x)]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
        ring
      have hderiv_step : ∀ a0 a1 a2 a3 a4 : ℝ,
          (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 +
            Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a4 * Polynomial.X ^ 4).derivative =
          Polynomial.C a1 + Polynomial.C (2 * a2) * Polynomial.X +
            Polynomial.C (3 * a3) * Polynomial.X ^ 2 + Polynomial.C (4 * a4) * Polynomial.X ^ 3 := by
        intro a0 a1 a2 a3 a4
        apply Polynomial.funext; intro x
        simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
          Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
          Nat.cast_ofNat]
        ring
      have hderiv3 : ∀ a0 a1 a2 a3 a4 : ℝ,
          (Polynomial.derivative^[3] (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X +
            Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a3 * Polynomial.X ^ 3 +
            Polynomial.C a4 * Polynomial.X ^ 4)) =
          Polynomial.C (6 * a3) + Polynomial.C (24 * a4) * Polynomial.X := by
        intro a0 a1 a2 a3 a4
        have hstep1 := hderiv_step a0 a1 a2 a3 a4
        have hstep2 := hderiv_step a1 (2 * a2) (3 * a3) (4 * a4) 0
        have hstep3 := hderiv_step (2 * a2) (2 * (3 * a3)) (3 * (4 * a4)) 0 0
        simp only [mul_zero, map_zero, zero_mul, add_zero] at hstep2 hstep3
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [hstep1, hstep2, hstep3]
        apply Polynomial.funext; intro x
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hd_cases : d = 3 ∨ d = 4 := by omega
      rcases hd_cases with hd3' | hd4'
      · have hc4 : P.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hc3 : P.coeff 3 = P.leadingCoeff := by
          unfold Polynomial.leadingCoeff; rw [show P.natDegree = 3 from hd3']
        rw [hd3', hφ_eq, hderiv3, hc4, hc3]
        simp only [Int.cast_zero, mul_zero, zero_mul, map_zero, add_zero, Polynomial.eval_C]
        have hf3 : (Nat.factorial 3 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.factorial 3 = 6)
        rw [hf3]; ring
      · have hc4 : P.coeff 4 = P.leadingCoeff := by
          unfold Polynomial.leadingCoeff; rw [show P.natDegree = 4 from hd4']
        have hderiv4 : ∀ a0 a1 a2 a3 a4 : ℝ,
            (Polynomial.derivative^[4] (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X +
              Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a3 * Polynomial.X ^ 3 +
              Polynomial.C a4 * Polynomial.X ^ 4)) = Polynomial.C (24 * a4) := by
          intro a0 a1 a2 a3 a4
          change (Polynomial.derivative^[3] _).derivative = _
          rw [hderiv3]
          simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
            Polynomial.derivative_X, zero_mul, zero_add, mul_one]
        rw [hd4', hφ_eq, hderiv4, hc4]
        simp only [Polynomial.eval_C]
        have hf4 : (Nat.factorial 4 : ℝ) = 24 := by exact_mod_cast (by decide : Nat.factorial 4 = 24)
        rw [hf4]; ring
    let Λ : ℝ := cfac * ((M : ℝ) ^ d * |β|)
    have hΛ_pos : 0 < Λ := mul_pos hcfac_pos (lt_trans zero_lt_one hsmall)
    have hosc_eq : oscInt P M β γ = ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (qPoly s : ℂ) * eC (φ.eval s) := by
      unfold oscInt
      refine intervalIntegral.integral_congr fun s _ => by rw [phasePoly_eval]
    rw [hosc_eq]
    have hvdc := vdc_poly_bound φ (phasePoly_natDegree P hd4 M β γ) hd3 hd4 hΛ_pos fun s _ => by
      rw [hφ_eval s, abs_mul, abs_mul, abs_mul, abs_of_pos (by exact_mod_cast Nat.factorial_pos d),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ d)]
      dsimp [Λ, cfac]; linarith
    have h1_le : 1 + (M : ℝ) ^ d * |β| ≤ 2 * ((M : ℝ) ^ d * |β|) := by linarith
    have hΛ_ge : (cfac / 2) * (1 + (M : ℝ) ^ d * |β|) ≤ Λ := by
      dsimp [Λ]; nlinarith
    have hrpow_le : Λ ^ (-(1 / (d : ℝ))) ≤
        (2 / cfac) ^ (1 / (d : ℝ)) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) := by
      rw [Real.rpow_neg hΛ_pos.le, Real.rpow_neg (by positivity)]
      have h1 : ((cfac / 2) * (1 + (M : ℝ) ^ d * |β|)) ^ (1 / (d : ℝ)) ≤ Λ ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hΛ_ge (by positivity)
      have h2 := inv_anti₀ (by positivity) h1
      have hprod : (((cfac / 2) * (1 + (M : ℝ) ^ d * |β|)) ^ (1 / (d : ℝ)))⁻¹ =
          (2 / cfac) ^ (1 / (d : ℝ)) * ((1 + (M : ℝ) ^ d * |β|) ^ (1 / (d : ℝ)))⁻¹ := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_inv_rev, mul_comm,
            ← Real.inv_rpow (by positivity), inv_div]
      rwa [hprod] at h2
    have hCge : 600 * (2 / cfac) ^ (1 / (d : ℝ)) ≤ max 20 (600 * (2 / cfac) ^ (1 / (d : ℝ))) := le_max_right _ _
    calc ‖∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (qPoly s : ℂ) * eC (φ.eval s)‖
        ≤ 600 * Λ ^ (-(1 / (d : ℝ))) := hvdc
      _ ≤ 600 * ((2 / cfac) ^ (1 / (d : ℝ)) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
      _ = (600 * (2 / cfac) ^ (1 / (d : ℝ))) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) := by ring
      _ ≤ max 20 (600 * (2 / cfac) ^ (1 / (d : ℝ))) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hCge (by positivity)

-- Two-fold integration by parts for oscInt when |φ'(s)| >= L > 0 and |φ''|, |φ'''| <= A * |φ'|
set_option maxHeartbeats 1200000 in
lemma oscInt_ibp2_general (φ : Polynomial ℝ) {L A : ℝ} (hL : 0 < L) (hA : 1 ≤ A)
    (h1 : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2), L ≤ |φ.derivative.eval s|)
    (h2 : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2), |φ.derivative.derivative.eval s| ≤ A * |φ.derivative.eval s|)
    (h3 : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2), |φ.derivative.derivative.derivative.eval s| ≤ A * |φ.derivative.eval s|) :
    ‖∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (qPoly s : ℂ) * eC (φ.eval s)‖ ≤ 500 * A ^ 2 / L ^ 2 := by
  have hab : (-1 / 2 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num
  have huIcc : Set.uIcc (-1 / 2 : ℝ) (3 / 2 : ℝ) = Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) := Set.uIcc_of_le hab
  have hne : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2), φ.derivative.eval s ≠ 0 := fun s hs h0 => by
    have := h1 s hs; rw [h0, abs_zero] at this; linarith
  let c : ℂ := (2 : ℂ) * (Real.pi : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hnorm_c : ‖c‖ = 2 * Real.pi := by
    dsimp [c]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
  -- Define h1R = q / φ', h1R' = (q' φ' - q φ'') / (φ')^2
  let g1 : ℝ → ℝ := fun s => qPoly s / φ.derivative.eval s
  let g1' : ℝ → ℝ := fun s =>
    (qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s) / (φ.derivative.eval s) ^ 2
  let g2 : ℝ → ℝ := fun s => g1' s / φ.derivative.eval s
  let g2' : ℝ → ℝ := fun s =>
    ((qPoly'' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.derivative.eval s) * φ.derivative.eval s -
      (qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s) * (3 * φ.derivative.derivative.eval s)) /
    (φ.derivative.eval s) ^ 4
  have hg1_deriv : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2), HasDerivAt g1 (g1' s) s := fun s hs =>
    (hasDerivAt_qPoly s).div (hasDerivAt_poly_eval φ.derivative s) (hne s hs)
  have hg2_deriv : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2), HasDerivAt g2 (g2' s) s := by
    intro s hs
    have hnum_d : HasDerivAt (fun x => qPoly' x * φ.derivative.eval x - qPoly x * φ.derivative.derivative.eval x)
        (qPoly'' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.derivative.eval s) s := by
      have ha := (hasDerivAt_qPoly' s).mul (hasDerivAt_poly_eval φ.derivative s)
      have hb := (hasDerivAt_qPoly s).mul (hasDerivAt_poly_eval φ.derivative.derivative s)
      convert ha.sub hb using 1; ring
    have hden_d : HasDerivAt (fun x => (φ.derivative.eval x) ^ 3)
        (3 * (φ.derivative.eval s) ^ 2 * φ.derivative.derivative.eval s) s :=
      (hasDerivAt_poly_eval φ.derivative s).pow 3
    have hg2_eq : g2 = fun x =>
        (qPoly' x * φ.derivative.eval x - qPoly x * φ.derivative.derivative.eval x) / (φ.derivative.eval x) ^ 3 := by
      ext x; dsimp [g2, g1']; ring
    rw [hg2_eq]
    have hd := hnum_d.div hden_d (pow_ne_zero 3 (hne s hs))
    convert hd using 1
    have hns := hne s hs
    dsimp [g2']
    field_simp [hns]
  have hcont_g1' : ContinuousOn g1' (Set.uIcc (-1 / 2 : ℝ) (3 / 2)) := by
    rw [huIcc]
    exact ((continuous_qPoly'.mul φ.derivative.continuous).sub
      (continuous_qPoly.mul φ.derivative.derivative.continuous)).continuousOn.div
      (φ.derivative.continuous.pow 2).continuousOn (fun s hs => pow_ne_zero 2 (hne s hs))
  have hcont_g2' : ContinuousOn g2' (Set.uIcc (-1 / 2 : ℝ) (3 / 2)) := by
    rw [huIcc]
    have hnum : Continuous (fun s =>
        (qPoly'' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.derivative.eval s) * φ.derivative.eval s -
        (qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s) *
          (3 * φ.derivative.derivative.eval s)) :=
      (((continuous_qPoly''.mul φ.derivative.continuous).sub
        (continuous_qPoly.mul φ.derivative.derivative.derivative.continuous)).mul
        φ.derivative.continuous).sub
      (((continuous_qPoly'.mul φ.derivative.continuous).sub
        (continuous_qPoly.mul φ.derivative.derivative.continuous)).mul
        (continuous_const.mul φ.derivative.derivative.continuous))
    exact hnum.continuousOn.div (φ.derivative.continuous.pow 4).continuousOn (fun s hs => pow_ne_zero 4 (hne s hs))
  have hv_deriv : ∀ s ∈ Set.uIcc (-1 / 2 : ℝ) (3 / 2),
      HasDerivAt (fun x => eC (φ.eval x)) ((c * ((φ.derivative.eval s : ℝ) : ℂ)) * eC (φ.eval s)) s := fun s _ =>
    hasDerivAt_eC_comp (hasDerivAt_poly_eval φ s)
  have hv'_cont : ContinuousOn (fun s => (c * ((φ.derivative.eval s : ℝ) : ℂ)) * eC (φ.eval s)) (Set.uIcc (-1 / 2 : ℝ) (3 / 2)) := by
    have h : Continuous (fun s => (c * ((φ.derivative.eval s : ℝ) : ℂ)) * eC (φ.eval s)) := by
      unfold eC
      exact (continuous_const.mul (Complex.continuous_ofReal.comp φ.derivative.continuous)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp φ.continuous)))
    exact h.continuousOn
  -- First IBP
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun s => (g1 s : ℂ) / c) (u' := fun s => (g1' s : ℂ) / c)
    (fun s hs => (hg1_deriv s (huIcc ▸ hs)).ofReal_comp.div_const c)
    hv_deriv ((Complex.continuous_ofReal.comp_continuousOn hcont_g1').div_const c).intervalIntegrable
    hv'_cont.intervalIntegrable
  have hg1_end : g1 (-1 / 2) = 0 ∧ g1 (3 / 2) = 0 := by
    dsimp [g1]; rw [qPoly_endpoints.1, qPoly_endpoints.2.1]; simp
  have hstep1 : (∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (qPoly s : ℂ) * eC (φ.eval s)) =
      -(1 / c) * ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (g1' s : ℂ) * eC (φ.eval s) := by
    have hlhs : ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (qPoly s : ℂ) * eC (φ.eval s) =
        ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), ((g1 s : ℂ) / c) * ((c * ((φ.derivative.eval s : ℝ) : ℂ)) * eC (φ.eval s)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [huIcc] at hs
      dsimp [g1]
      have hdne : ((φ.derivative.eval s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne s hs)
      push_cast; field_simp [hc_ne, hdne]
    rw [hlhs, hibp1, hg1_end.1, hg1_end.2]
    simp only [Complex.ofReal_zero, zero_div, zero_mul, sub_self, zero_sub]
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => by ring
  -- Second IBP
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun s => (g2 s : ℂ) / c) (u' := fun s => (g2' s : ℂ) / c)
    (fun s hs => (hg2_deriv s (huIcc ▸ hs)).ofReal_comp.div_const c)
    hv_deriv ((Complex.continuous_ofReal.comp_continuousOn hcont_g2').div_const c).intervalIntegrable
    hv'_cont.intervalIntegrable
  have hg2_end : g2 (-1 / 2) = 0 ∧ g2 (3 / 2) = 0 := by
    dsimp [g2, g1']
    rw [qPoly_endpoints.1, qPoly_endpoints.2.1, qPoly_endpoints.2.2.1, qPoly_endpoints.2.2.2]
    simp
  have hstep2 : (∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (g1' s : ℂ) * eC (φ.eval s)) =
      -(1 / c) * ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (g2' s : ℂ) * eC (φ.eval s) := by
    have hlhs : ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (g1' s : ℂ) * eC (φ.eval s) =
        ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), ((g2 s : ℂ) / c) * ((c * ((φ.derivative.eval s : ℝ) : ℂ)) * eC (φ.eval s)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [huIcc] at hs
      dsimp [g2]
      have hdne : ((φ.derivative.eval s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne s hs)
      push_cast; field_simp [hc_ne, hdne]
    rw [hlhs, hibp2, hg2_end.1, hg2_end.2]
    simp only [Complex.ofReal_zero, zero_div, zero_mul, sub_self, zero_sub]
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => by ring
  rw [hstep1, hstep2]
  have hnorm_fac : ‖-(1 / c) * (-(1 / c) * ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (g2' s : ℂ) * eC (φ.eval s))‖ =
      (1 / (2 * Real.pi) ^ 2) * ‖∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (g2' s : ℂ) * eC (φ.eval s)‖ := by
    rw [norm_mul, norm_mul, norm_neg, norm_div, norm_one, hnorm_c]; ring
  rw [hnorm_fac]
  -- Pointwise bound on |g2' s|
  have hpw : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2), ‖(g2' s : ℂ) * eC (φ.eval s)‖ ≤ 120 * A ^ 2 / L ^ 2 := by
    intro s hs
    rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hqs := qPoly_bounds hs.1 hs.2
    have hq_abs : |qPoly s| ≤ 3 := by rw [abs_of_nonneg hqs.1]; exact hqs.2.1
    have hd1 := h1 s hs
    have hd2 := h2 s hs
    have hd3 := h3 s hs
    set D := |φ.derivative.eval s|
    have hD_pos : 0 < D := lt_of_lt_of_le hL hd1
    have hnum_le :
        |(qPoly'' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.derivative.eval s) * φ.derivative.eval s -
          (qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s) *
            (3 * φ.derivative.derivative.eval s)| ≤
        120 * A ^ 2 * D ^ 2 := by
      have hterm1 : |qPoly'' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.derivative.eval s| ≤
          60 * D + 3 * (A * D) := by
        calc _ ≤ |qPoly'' s * φ.derivative.eval s| + |qPoly s * φ.derivative.derivative.derivative.eval s| := abs_sub _ _
          _ = |qPoly'' s| * D + |qPoly s| * |φ.derivative.derivative.derivative.eval s| := by rw [abs_mul, abs_mul]
          _ ≤ 60 * D + 3 * (A * D) := add_le_add (mul_le_mul_of_nonneg_right hqs.2.2.2 hD_pos.le)
                (mul_le_mul hq_abs hd3 (abs_nonneg _) (by norm_num))
      have hterm2 : |qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s| ≤
          16 * D + 3 * (A * D) := by
        calc _ ≤ |qPoly' s * φ.derivative.eval s| + |qPoly s * φ.derivative.derivative.eval s| := abs_sub _ _
          _ = |qPoly' s| * D + |qPoly s| * |φ.derivative.derivative.eval s| := by rw [abs_mul, abs_mul]
          _ ≤ 16 * D + 3 * (A * D) := add_le_add (mul_le_mul_of_nonneg_right hqs.2.2.1 hD_pos.le)
                (mul_le_mul hq_abs hd2 (abs_nonneg _) (by norm_num))
      have hterm3 : |3 * φ.derivative.derivative.eval s| ≤ 3 * (A * D) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left hd2 (by norm_num)
      have hA_le_A2 : A ≤ A ^ 2 := by nlinarith
      have h1_le_A2 : 1 ≤ A ^ 2 := by nlinarith
      have hpart1 : |(qPoly'' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.derivative.eval s) *
          φ.derivative.eval s| ≤ 63 * A ^ 2 * D ^ 2 := by
        rw [abs_mul]
        have h1' : 60 * D + 3 * (A * D) ≤ 63 * A ^ 2 * D := by nlinarith
        have h2' := mul_le_mul_of_nonneg_right (le_trans hterm1 h1') hD_pos.le
        linarith
      have hpart2 : |(qPoly' s * φ.derivative.eval s - qPoly s * φ.derivative.derivative.eval s) *
          (3 * φ.derivative.derivative.eval s)| ≤ 57 * A ^ 2 * D ^ 2 := by
        rw [abs_mul]
        have hmul := mul_le_mul hterm2 hterm3 (abs_nonneg _) (by positivity)
        have h1' : (16 * D + 3 * (A * D)) * (3 * (A * D)) = (48 * A + 9 * A ^ 2) * D ^ 2 := by ring
        have h2' : 48 * A + 9 * A ^ 2 ≤ 57 * A ^ 2 := by nlinarith
        have h3' := mul_le_mul_of_nonneg_right h2' (sq_nonneg D)
        linarith
      exact le_trans (abs_sub _ _) (by linarith)
    dsimp [g2']
    rw [abs_div, abs_pow]
    have hD4 : D ^ 4 = D ^ 2 * D ^ 2 := by ring
    have hleD : L ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hL.le hd1 2
    calc _ ≤ 120 * A ^ 2 * D ^ 2 / D ^ 4 := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 120 * A ^ 2 / D ^ 2 := by rw [hD4]; field_simp [hD_pos.ne']
      _ ≤ 120 * A ^ 2 / L ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hleD
  have hint_le : ‖∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (g2' s : ℂ) * eC (φ.eval s)‖ ≤ 240 * A ^ 2 / L ^ 2 := by
    calc ‖∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (g2' s : ℂ) * eC (φ.eval s)‖
        ≤ ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), ‖(g2' s : ℂ) * eC (φ.eval s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (120 * A ^ 2 / L ^ 2) := by
            refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const hpw
            have he : Continuous (fun s => eC (φ.eval s)) := by
              unfold eC
              exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp φ.continuous))
            exact ((Complex.continuous_ofReal.comp_continuousOn hcont_g2').mul he.continuousOn).norm.intervalIntegrable
      _ = 240 * A ^ 2 / L ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  calc (1 / (2 * Real.pi) ^ 2) * ‖∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (g2' s : ℂ) * eC (φ.eval s)‖
      ≤ (1 / (2 * Real.pi) ^ 2) * (240 * A ^ 2 / L ^ 2) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ 1 * (240 * A ^ 2 / L ^ 2) := by
          have h36 : (1 : ℝ) / (2 * Real.pi) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          exact mul_le_mul_of_nonneg_right h36 (by positivity)
    _ ≤ 500 * A ^ 2 / L ^ 2 := by
          have hpos : (0 : ℝ) ≤ A ^ 2 / L ^ 2 := by positivity
          have h1 : 1 * (240 * A ^ 2 / L ^ 2) = 240 * (A ^ 2 / L ^ 2) := by ring
          have h2 : 500 * A ^ 2 / L ^ 2 = 500 * (A ^ 2 / L ^ 2) := by ring
          linarith

noncomputable def polyDerConst (P : Polynomial ℤ) : ℝ :=
  1 + |(P.coeff 1 : ℝ)| + 3 * |(P.coeff 2 : ℝ)| + 9 * |(P.coeff 3 : ℝ)| + 36 * |(P.coeff 4 : ℝ)|

lemma polyDerConst_pos (P : Polynomial ℤ) : 1 ≤ polyDerConst P := by
  unfold polyDerConst
  have h1 : 0 ≤ |(P.coeff 1 : ℝ)| := abs_nonneg _
  have h2 : 0 ≤ |(P.coeff 2 : ℝ)| := abs_nonneg _
  have h3 : 0 ≤ |(P.coeff 3 : ℝ)| := abs_nonneg _
  have h4 : 0 ≤ |(P.coeff 4 : ℝ)| := abs_nonneg _
  linarith

set_option maxHeartbeats 1000000 in
lemma oscInt_ibp2_for_poly (P : Polynomial ℤ) (hd3 : 3 ≤ P.natDegree) (hd4 : P.natDegree ≤ 4)
    {M : ℕ} (hM : 1 ≤ M) {β γ : ℝ} (hγ : γ ≠ 0)
    (hdom : 2 * |β| * polyDerConst P * (M : ℝ) ^ P.natDegree ≤ |γ| * (M : ℝ)) :
    ‖oscInt P M β γ‖ ≤ 2000 / (γ ^ 2 * (M : ℝ) ^ 2) := by
  set d := P.natDegree
  let φ := phasePoly P M β γ
  have hosc_eq : oscInt P M β γ = ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (qPoly s : ℂ) * eC (φ.eval s) := by
    unfold oscInt; refine intervalIntegral.integral_congr fun s _ => by rw [phasePoly_eval]
  rw [hosc_eq]
  have hpr_deg : (polyR P).natDegree = d := polyR_natDegree P
  have hpr_eval : ∀ x : ℝ, (polyR P).eval x =
      (P.coeff 0 : ℝ) + (P.coeff 1 : ℝ) * x + (P.coeff 2 : ℝ) * x ^ 2 +
      (P.coeff 3 : ℝ) * x ^ 3 + (P.coeff 4 : ℝ) * x ^ 4 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by omega : (polyR P).natDegree ≤ 4))]
    simp [Finset.sum_range_succ, polyR]
  have hφ_eq : φ =
      Polynomial.C (β * (P.coeff 0 : ℝ)) +
      Polynomial.C (β * (P.coeff 1 : ℝ) * (M : ℝ) - γ * (M : ℝ)) * Polynomial.X +
      Polynomial.C (β * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (β * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3) * Polynomial.X ^ 3 +
      Polynomial.C (β * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4) * Polynomial.X ^ 4 := by
    apply Polynomial.funext; intro x
    rw [phasePoly_eval, hpr_eval ((M : ℝ) * x)]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hφ1 : ∀ s : ℝ, φ.derivative.eval s =
      β * ((P.coeff 1 : ℝ) * (M : ℝ) + 2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 * s +
        3 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s ^ 2 + 4 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 3) - γ * (M : ℝ) := by
    intro s
    rw [hφ_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_ofNat]
    ring
  have hφ2 : ∀ s : ℝ, φ.derivative.derivative.eval s =
      β * (2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 + 6 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s +
        12 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 2) := by
    intro s
    have h1 : φ.derivative =
        Polynomial.C (β * (P.coeff 1 : ℝ) * (M : ℝ) - γ * (M : ℝ)) +
        Polynomial.C (2 * (β * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2)) * Polynomial.X +
        Polynomial.C (3 * (β * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3)) * Polynomial.X ^ 2 +
        Polynomial.C (4 * (β * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4)) * Polynomial.X ^ 3 := by
      apply Polynomial.funext; intro x; rw [hφ1 x]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      ring
    rw [h1]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_ofNat]
    ring
  have hφ3 : ∀ s : ℝ, φ.derivative.derivative.derivative.eval s =
      β * (6 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 + 24 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s) := by
    intro s
    have h2 : φ.derivative.derivative =
        Polynomial.C (2 * (β * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2)) +
        Polynomial.C (6 * (β * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3)) * Polynomial.X +
        Polynomial.C (12 * (β * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4)) * Polynomial.X ^ 2 := by
      apply Polynomial.funext; intro x; rw [hφ2 x]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      ring
    rw [h2]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_ofNat]
    ring
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_le : ∀ j ≤ d, (M : ℝ) ^ j ≤ (M : ℝ) ^ d := fun j hj => pow_le_pow_right₀ hM1 hj
  have hc4_zero_of_3 : d = 3 → P.coeff 4 = 0 := fun h3 => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hM4_c4 : |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 ≤ |(P.coeff 4 : ℝ)| * (M : ℝ) ^ d := by
    by_cases h3 : d = 3
    · rw [hc4_zero_of_3 h3]; simp
    · have : d = 4 := by omega
      rw [this]
  have hK1 : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2),
      |β * ((P.coeff 1 : ℝ) * (M : ℝ) + 2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 * s +
        3 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s ^ 2 + 4 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 3)| ≤
      |β| * polyDerConst P * (M : ℝ) ^ d := by
    intro s hs
    have hs_abs : |s| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hs2 : |s ^ 2| ≤ 9 / 4 := by rw [abs_pow]; nlinarith [abs_nonneg s]
    have hs3 : |s ^ 3| ≤ 27 / 8 := by rw [abs_pow]; nlinarith [abs_nonneg s, sq_nonneg |s|]
    rw [abs_mul]
    have htri : |(P.coeff 1 : ℝ) * (M : ℝ) + 2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 * s +
        3 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s ^ 2 + 4 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 3| ≤
        polyDerConst P * (M : ℝ) ^ d := by
      have ht1 : |(P.coeff 1 : ℝ) * (M : ℝ)| ≤ |(P.coeff 1 : ℝ)| * (M : ℝ) ^ d := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < (M : ℝ) by positivity)]
        exact mul_le_mul_of_nonneg_left (by simpa using hM_le 1 (by omega)) (abs_nonneg _)
      have ht2 : |2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 * s| ≤ 3 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ d := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (show (0 : ℝ) < (M : ℝ) ^ 2 by positivity)]
        have h1 : 2 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ 2 * |s| ≤ 3 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ 2 := by
          have hnn : (0 : ℝ) ≤ 2 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ 2 := by positivity
          calc 2 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ 2 * |s|
              ≤ (2 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ 2) * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hs_abs hnn
            _ = 3 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ 2 := by ring
        have h2 : 3 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ 2 ≤ 3 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (hM_le 2 (by omega)) (by positivity)
        exact le_trans h1 h2
      have ht3 : |3 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s ^ 2| ≤ 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ d := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (show (0 : ℝ) < (M : ℝ) ^ 3 by positivity)]
        have h1 : 3 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 * |s ^ 2| ≤ 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 := by
          have hnn : (0 : ℝ) ≤ 3 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 := by positivity
          calc 3 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 * |s ^ 2|
              ≤ (3 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3) * (9 / 4 : ℝ) := mul_le_mul_of_nonneg_left hs2 hnn
            _ ≤ 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 := by
                have : (0 : ℝ) ≤ |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 := by positivity
                linarith
        have h2 : 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 ≤ 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (hM_le 3 (by omega)) (by positivity)
        exact le_trans h1 h2
      have ht4 : |4 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 3| ≤ 36 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ d := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (show (0 : ℝ) < (M : ℝ) ^ 4 by positivity)]
        have h1 : 4 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 * |s ^ 3| ≤ 36 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by
          have hnn : (0 : ℝ) ≤ 4 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by positivity
          calc 4 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 * |s ^ 3|
              ≤ (4 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4) * (27 / 8 : ℝ) := mul_le_mul_of_nonneg_left hs3 hnn
            _ ≤ 36 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by
                have : (0 : ℝ) ≤ |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by positivity
                linarith
        linarith [hM4_c4]
      have hMd_nn : (0 : ℝ) ≤ (M : ℝ) ^ d := by positivity
      have ha1 := abs_add_le ((P.coeff 1 : ℝ) * (M : ℝ) + 2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 * s +
          3 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s ^ 2) (4 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 3)
      have ha2 := abs_add_le ((P.coeff 1 : ℝ) * (M : ℝ) + 2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 * s)
          (3 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s ^ 2)
      have ha3 := abs_add_le ((P.coeff 1 : ℝ) * (M : ℝ)) (2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 * s)
      unfold polyDerConst
      linarith
    calc |β| * _ ≤ |β| * (polyDerConst P * (M : ℝ) ^ d) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = |β| * polyDerConst P * (M : ℝ) ^ d := by ring
  have hK2 : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2),
      |φ.derivative.derivative.eval s| ≤ |β| * polyDerConst P * (M : ℝ) ^ d := by
    intro s hs
    have hs_abs : |s| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hs2 : |s ^ 2| ≤ 9 / 4 := by rw [abs_pow]; nlinarith [abs_nonneg s]
    rw [hφ2 s, abs_mul]
    have htri : |2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 + 6 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s +
        12 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 2| ≤ polyDerConst P * (M : ℝ) ^ d := by
      have ht2 : |2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2| ≤ 3 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ d := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (show (0 : ℝ) < (M : ℝ) ^ 2 by positivity)]
        have h2 : 3 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ 2 ≤ 3 * |(P.coeff 2 : ℝ)| * (M : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (hM_le 2 (by omega)) (by positivity)
        have hnn : (0 : ℝ) ≤ |(P.coeff 2 : ℝ)| * (M : ℝ) ^ 2 := by positivity
        linarith
      have ht3 : |6 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s| ≤ 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ d := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos (show (0 : ℝ) < (M : ℝ) ^ 3 by positivity)]
        have h1 : 6 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 * |s| ≤ 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 := by
          have hnn : (0 : ℝ) ≤ 6 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 := by positivity
          calc 6 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 * |s|
              ≤ (6 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3) * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hs_abs hnn
            _ = 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 := by ring
        have h2 : 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 ≤ 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (hM_le 3 (by omega)) (by positivity)
        exact le_trans h1 h2
      have ht4 : |12 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 2| ≤ 36 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ d := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
            abs_of_pos (show (0 : ℝ) < (M : ℝ) ^ 4 by positivity)]
        have h1 : 12 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 * |s ^ 2| ≤ 36 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by
          have hnn : (0 : ℝ) ≤ 12 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by positivity
          calc 12 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 * |s ^ 2|
              ≤ (12 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4) * (9 / 4 : ℝ) := mul_le_mul_of_nonneg_left hs2 hnn
            _ ≤ 36 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by
                have : (0 : ℝ) ≤ |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by positivity
                linarith
        linarith [hM4_c4]
      have hMd_nn : (0 : ℝ) ≤ (M : ℝ) ^ d := by positivity
      have hc1_nn : (0 : ℝ) ≤ |(P.coeff 1 : ℝ)| * (M : ℝ) ^ d := by positivity
      have ha1 := abs_add_le (2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 + 6 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s)
          (12 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 2)
      have ha2 := abs_add_le (2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2) (6 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s)
      unfold polyDerConst
      linarith
    calc |β| * _ ≤ |β| * (polyDerConst P * (M : ℝ) ^ d) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = |β| * polyDerConst P * (M : ℝ) ^ d := by ring
  have hK3 : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2),
      |φ.derivative.derivative.derivative.eval s| ≤ |β| * polyDerConst P * (M : ℝ) ^ d := by
    intro s hs
    have hs_abs : |s| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    rw [hφ3 s, abs_mul]
    have htri : |6 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 + 24 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s| ≤
        polyDerConst P * (M : ℝ) ^ d := by
      have ht3 : |6 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3| ≤ 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ d := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos (show (0 : ℝ) < (M : ℝ) ^ 3 by positivity)]
        have h2 : 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 ≤ 9 * |(P.coeff 3 : ℝ)| * (M : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (hM_le 3 (by omega)) (by positivity)
        have hnn : (0 : ℝ) ≤ |(P.coeff 3 : ℝ)| * (M : ℝ) ^ 3 := by positivity
        linarith
      have ht4 : |24 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s| ≤ 36 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ d := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
            abs_of_pos (show (0 : ℝ) < (M : ℝ) ^ 4 by positivity)]
        have h1 : 24 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 * |s| ≤ 36 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by
          have hnn : (0 : ℝ) ≤ 24 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by positivity
          calc 24 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 * |s|
              ≤ (24 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4) * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hs_abs hnn
            _ = 36 * |(P.coeff 4 : ℝ)| * (M : ℝ) ^ 4 := by ring
        linarith [hM4_c4]
      have hMd_nn : (0 : ℝ) ≤ (M : ℝ) ^ d := by positivity
      have hc1_nn : (0 : ℝ) ≤ |(P.coeff 1 : ℝ)| * (M : ℝ) ^ d := by positivity
      have hc2_nn : (0 : ℝ) ≤ |(P.coeff 2 : ℝ)| * (M : ℝ) ^ d := by positivity
      unfold polyDerConst
      exact le_trans (abs_add_le _ _) (by linarith)
    calc |β| * _ ≤ |β| * (polyDerConst P * (M : ℝ) ^ d) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = |β| * polyDerConst P * (M : ℝ) ^ d := by ring
  let L := |γ| * (M : ℝ) / 2
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hlb : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2), L ≤ |φ.derivative.eval s| := by
    intro s hs
    rw [hφ1 s]
    have htri := abs_sub_abs_le_abs_sub (γ * (M : ℝ))
      (β * ((P.coeff 1 : ℝ) * (M : ℝ) + 2 * (P.coeff 2 : ℝ) * (M : ℝ) ^ 2 * s +
        3 * (P.coeff 3 : ℝ) * (M : ℝ) ^ 3 * s ^ 2 + 4 * (P.coeff 4 : ℝ) * (M : ℝ) ^ 4 * s ^ 3))
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ))] at htri
    have hk := hK1 s hs
    dsimp [L]; linarith
  have hbound := oscInt_ibp2_general φ hL_pos le_rfl hlb
    (fun s hs => by have := hK2 s hs; have := hlb s hs; dsimp [L] at this; linarith)
    (fun s hs => by have := hK3 s hs; have := hlb s hs; dsimp [L] at this; linarith)
  have heq : 500 * (1 : ℝ) ^ 2 / L ^ 2 = 2000 / (γ ^ 2 * (M : ℝ) ^ 2) := by
    dsimp [L]; rw [div_pow, mul_pow, sq_abs]; ring
  rwa [heq] at hbound

-- Smoothed Weyl kernel F_M(t)
noncomputable def smoothKernel (P : Polynomial ℤ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)),
    (wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (t * ((P.eval n : ℤ) : ℝ))

lemma smoothKernel_neg (P : Polynomial ℤ) (M : ℕ) (t : ℝ) :
    smoothKernel P M (-t) = starRingEnd ℂ (smoothKernel P M t) := by
  unfold smoothKernel
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_ofReal, neg_mul, eC_neg]

set_option maxHeartbeats 1200000 in
lemma smoothKernel_poisson (P : Polynomial ℤ) (hd3 : 3 ≤ P.natDegree) (hd4 : P.natDegree ≤ 4)
    {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) (a : ℤ) (β : ℝ) :
    smoothKernel P M ((a : ℝ) / (r : ℝ) + β) =
      ((M : ℂ) / (r : ℂ)) *
        ∑' b : ℤ, completeSum r (Polynomial.C a * P + Polynomial.C b * Polynomial.X) *
          oscInt P M β ((b : ℝ) / (r : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  -- Define g_x(u) = wBump((x + r * u)/M) * eC(β * polyR(P)(x + r * u))
  let gx : ℕ → ℝ → ℂ := fun x u =>
    (wBump (((x : ℝ) + (r : ℝ) * u) / (M : ℝ)) : ℂ) *
      eC (β * (polyR P).eval ((x : ℝ) + (r : ℝ) * u))
  -- Step 1: Compute the Fourier transform of gx x at b : ℝ
  have hfourier_gx : ∀ (x : ℕ) (b : ℤ),
      FourierTransform.fourier (gx x) (b : ℝ) =
        ((M : ℂ) / (r : ℂ)) * eC (((b : ℝ) * (x : ℝ)) / (r : ℝ)) * oscInt P M β ((b : ℝ) / (r : ℝ)) := by
    intro x b
    rw [Real.fourier_eq]
    have hrew : (∫ v : ℝ, Real.fourierChar (-inner ℝ v (b : ℝ)) • gx x v) =
        ∫ v : ℝ, (wBump (((x : ℝ) + (r : ℝ) * v) / (M : ℝ)) : ℂ) *
          eC (β * (polyR P).eval ((x : ℝ) + (r : ℝ) * v) - (b : ℝ) * v) := by
      congr 1; ext v
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      have hinner : inner ℝ v (b : ℝ) = (b : ℝ) * v := by simp [inner]
      rw [hinner]
      have hfc : Complex.exp (↑(2 * Real.pi * -((b : ℝ) * v)) * Complex.I) = eC (-(b : ℝ) * v) := by
        unfold eC; congr 1; push_cast; ring
      rw [hfc]; dsimp [gx]
      rw [mul_left_comm, ← eC_add]; congr 2; ring
    rw [hrew]
    -- Change of variable y = r * v + x, then y = M * s!
    let H : ℝ → ℂ := fun y =>
      (wBump (y / (M : ℝ)) : ℂ) *
        eC (β * (polyR P).eval y - ((b : ℝ) / (r : ℝ)) * y)
    have hshift : (∫ v : ℝ, (wBump (((x : ℝ) + (r : ℝ) * v) / (M : ℝ)) : ℂ) *
        eC (β * (polyR P).eval ((x : ℝ) + (r : ℝ) * v) - (b : ℝ) * v)) =
        eC (((b : ℝ) * (x : ℝ)) / (r : ℝ)) * ∫ v : ℝ, H ((r : ℝ) * v + (x : ℝ)) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext v
      dsimp [H]
      rw [add_comm ((r : ℝ) * v) (x : ℝ)]
      rw [mul_left_comm, ← eC_add]
      congr 2
      field_simp [hrpos.ne']; ring
    rw [hshift]
    have hcov1 : (∫ v : ℝ, H ((r : ℝ) * v + (x : ℝ))) = ((r : ℝ)⁻¹ : ℝ) • ∫ y : ℝ, H y := by
      have h1 := MeasureTheory.Measure.integral_comp_mul_left (fun t => H (t + (x : ℝ))) (r : ℝ)
      rw [abs_of_pos (inv_pos.mpr hrpos)] at h1
      rw [h1, MeasureTheory.integral_add_right_eq_self H (x : ℝ)]
    have hcov2 : (∫ y : ℝ, H y) = (M : ℝ) • ∫ s : ℝ, H ((M : ℝ) * s) := by
      have h1 := MeasureTheory.Measure.integral_comp_mul_left H (M : ℝ)
      rw [abs_of_pos (inv_pos.mpr hMpos)] at h1
      rw [h1, smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]
    rw [hcov1, hcov2, smul_smul, Complex.real_smul]
    have hint_eq : (∫ s : ℝ, H ((M : ℝ) * s)) = oscInt P M β ((b : ℝ) / (r : ℝ)) := by
      have hsupp : ∀ s ∉ Set.Ioc (-1 / 2 : ℝ) (3 / 2), H ((M : ℝ) * s) = 0 := by
        intro s hs
        dsimp [H]
        rw [mul_div_cancel_left₀ s hMpos.ne']
        by_cases hlt : s < -1 / 2
        · rw [wBump_eq_zero_of_not_mem (Or.inl hlt)]; simp
        · by_cases hgt : 3 / 2 < s
          · rw [wBump_eq_zero_of_not_mem (Or.inr hgt)]; simp
          · have heq : s = -1 / 2 := by
              have hlt' : (-1 / 2 : ℝ) ≤ s := le_of_not_gt hlt
              have hgt' : s ≤ (3 / 2 : ℝ) := le_of_not_gt hgt
              have hle : s ≤ -1 / 2 := le_of_not_gt fun hpos => hs ⟨hpos, hgt'⟩
              linarith
            rw [heq]; unfold wBump
            have h1' : (-1 / 2 : ℝ) ≤ (-1 / 2 : ℝ) := le_rfl
            have h2' : (-1 / 2 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num
            simp only [h1', h2', and_self, ite_true, qPoly_endpoints.1, Complex.ofReal_zero, zero_mul]
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)]
      unfold oscInt
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      dsimp [H]
      rw [mul_div_cancel_left₀ s hMpos.ne']
      unfold wBump
      simp only [hs.1, hs.2, and_self, ite_true]
      congr 2; ring
    rw [hint_eq]
    push_cast; ring
  -- Step 2: Summability of oscInt P M β (b / r) and Fourier coefficients
  have hinv_sq_int : Summable (fun b : ℤ => (1 : ℝ) / ((b : ℝ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using h1, by simpa using h1⟩
  have hsumm_osc : Summable (fun b : ℤ => ‖oscInt P M β ((b : ℝ) / (r : ℝ))‖) := by
    obtain ⟨B, hB⟩ := exists_nat_gt (2 * |β| * polyDerConst P * (M : ℝ) ^ P.natDegree * (r : ℝ) / (M : ℝ) + 1)
    let maj : ℤ → ℝ := fun b =>
      (if b ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) then (6 : ℝ) else 0) +
      (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * ((1 : ℝ) / ((b : ℝ) ^ 2))
    have hsumm_maj : Summable maj := by
      refine Summable.add ?_ (hinv_sq_int.mul_left _)
      exact summable_of_ne_finset_zero (s := Finset.Icc (-(B : ℤ)) (B : ℤ)) fun b hb => by
        simp [hb]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_) hsumm_maj
    dsimp [maj]
    by_cases hb : b ∈ Finset.Icc (-(B : ℤ)) (B : ℤ)
    · simp only [hb, ite_true]
      have htriv : ‖oscInt P M β ((b : ℝ) / (r : ℝ))‖ ≤ 6 := by
        unfold oscInt
        calc ‖∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), _‖
            ≤ ∫ s in (-1 / 2 : ℝ)..(3 / 2 : ℝ), ‖(qPoly s : ℂ) * eC _‖ :=
                intervalIntegral.norm_integral_le_integral_norm (by norm_num)
          _ ≤ ∫ _ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), (3 : ℝ) := by
                refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const fun s hs => ?_
                · have hq : Continuous qPoly := by unfold qPoly; fun_prop
                  have he : Continuous (fun s : ℝ => eC (β * (polyR P).eval ((M : ℝ) * s) - ((b : ℝ) / (r : ℝ)) * (M : ℝ) * s)) := by
                    unfold eC
                    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                      ((continuous_const.mul ((polyR P).continuous.comp (continuous_const.mul continuous_id))).sub
                        (continuous_const.mul continuous_id))))
                  exact ((Complex.continuous_ofReal.comp hq).mul he).norm.intervalIntegrable _ _
                · rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
                  have hqs := qPoly_bounds hs.1 hs.2
                  rw [abs_of_nonneg hqs.1]; exact hqs.2.1
          _ = 6 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      have h2 : (0 : ℝ) ≤ (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / (b : ℝ) ^ 2) := by positivity
      linarith
    · simp only [hb, ite_false, zero_add]
      have hb_abs : (B : ℝ) < |(b : ℝ)| := by
        simp only [Finset.mem_Icc, not_and, not_le] at hb
        by_cases hneg : -(B : ℤ) ≤ b
        · have : (B : ℤ) < b := hb hneg
          have hR : (B : ℝ) < (b : ℝ) := by exact_mod_cast this
          rw [abs_of_pos (by linarith : (0 : ℝ) < (b : ℝ))]; exact hR
        · push Not at hneg
          have hR : (b : ℝ) < -(B : ℝ) := by exact_mod_cast hneg
          rw [abs_of_neg (by linarith : (b : ℝ) < 0)]; linarith
      have hb_ne : (b : ℝ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hb_abs; linarith [Nat.cast_nonneg (α := ℝ) B]
      have hγ_ne : (b : ℝ) / (r : ℝ) ≠ 0 := div_ne_zero hb_ne hrpos.ne'
      have hdom : 2 * |β| * polyDerConst P * (M : ℝ) ^ P.natDegree ≤ |(b : ℝ) / (r : ℝ)| * (M : ℝ) := by
        rw [abs_div, abs_of_pos hrpos]
        have h1 : 2 * |β| * polyDerConst P * (M : ℝ) ^ P.natDegree * (r : ℝ) / (M : ℝ) < |(b : ℝ)| := by linarith
        have h2 := mul_lt_mul_of_pos_right h1 (div_pos hMpos hrpos)
        have h3 : (2 * |β| * polyDerConst P * (M : ℝ) ^ P.natDegree * (r : ℝ) / (M : ℝ)) * ((M : ℝ) / (r : ℝ)) =
            2 * |β| * polyDerConst P * (M : ℝ) ^ P.natDegree := by
          field_simp [hMpos.ne', hrpos.ne']
        rw [h3] at h2
        have h4 : |(b : ℝ)| * ((M : ℝ) / (r : ℝ)) = |(b : ℝ)| / (r : ℝ) * (M : ℝ) := by ring
        linarith
      have hibp := oscInt_ibp2_for_poly P hd3 hd4 hM hγ_ne hdom
      have heq : 2000 / (((b : ℝ) / (r : ℝ)) ^ 2 * (M : ℝ) ^ 2) =
          (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / (b : ℝ) ^ 2) := by
        field_simp [hrpos.ne', hMpos.ne', hb_ne]
      rwa [heq] at hibp
  -- Step 3: Apply Poisson summation to gx x for each x < r
  have hpois_x : ∀ x : ℕ,
      (∑' k : ℤ, gx x (k : ℝ)) =
        ∑' b : ℤ, ((M : ℂ) / (r : ℂ)) * eC (((b : ℝ) * (x : ℝ)) / (r : ℝ)) *
          oscInt P M β ((b : ℝ) / (r : ℝ)) := by
    intro x
    have hcont : Continuous (gx x) := by
      dsimp [gx]; unfold eC
      have harg : Continuous (fun u : ℝ => ((x : ℝ) + (r : ℝ) * u) / (M : ℝ)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).div_const _
      have harg2 : Continuous (fun u : ℝ => (x : ℝ) + (r : ℝ) * u) :=
        continuous_const.add (continuous_const.mul continuous_id)
      exact (Complex.continuous_ofReal.comp (continuous_wBump.comp harg)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul ((polyR P).continuous.comp harg2)))))
    have hdecay : gx x =O[Filter.cocompact ℝ] fun u : ℝ => |u| ^ (-(2 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      let R : ℝ := (2 * (M : ℝ) + (x : ℝ)) / (r : ℝ) + 1
      have hmem : (Set.Icc (-R) R)ᶜ ∈ Filter.cocompact ℝ := isCompact_Icc.compl_mem_cocompact
      filter_upwards [hmem] with u hu
      have hu_gt : u < -R ∨ R < u := by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le] at hu
        by_cases h1 : -R ≤ u
        · exact Or.inr (hu h1)
        · exact Or.inl (not_le.mp h1)
      have hzero : gx x u = 0 := by
        dsimp [gx]
        have hw0 : wBump (((x : ℝ) + (r : ℝ) * u) / (M : ℝ)) = 0 := by
          apply wBump_eq_zero_of_not_mem
          rcases hu_gt with hlt | hgt
          · left
            have h1 : (r : ℝ) * u < -(2 * (M : ℝ) + (x : ℝ) + (r : ℝ)) := by
              have := mul_lt_mul_of_pos_left hlt hrpos
              have hRmul : (r : ℝ) * (-R) = -(2 * (M : ℝ) + (x : ℝ) + (r : ℝ)) := by
                dsimp [R]; field_simp [hrpos.ne']
              linarith
            rw [div_lt_iff₀ hMpos]; linarith
          · right
            have h1 : 2 * (M : ℝ) + (x : ℝ) + (r : ℝ) < (r : ℝ) * u := by
              have := mul_lt_mul_of_pos_left hgt hrpos
              have hRmul : (r : ℝ) * R = 2 * (M : ℝ) + (x : ℝ) + (r : ℝ) := by
                dsimp [R]; field_simp [hrpos.ne']
              linarith
            rw [lt_div_iff₀ hMpos]; linarith [Nat.cast_nonneg (α := ℝ) x]
        rw [hw0]; simp
      rw [hzero, norm_zero]
      positivity
    have hsumm_f : Summable (fun b : ℤ => FourierTransform.fourier (gx x) (b : ℝ)) := by
      refine Summable.of_norm_bounded (g := fun b => ((M : ℝ) / (r : ℝ)) * ‖oscInt P M β ((b : ℝ) / (r : ℝ))‖)
        (hsumm_osc.mul_left _) fun b => ?_
      rw [hfourier_gx x b, norm_mul, norm_mul, norm_eC, mul_one, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcont (by norm_num : (1 : ℝ) < 2) hdecay hsumm_f 0
    have h0_eq : (∑' k : ℤ, gx x (k : ℝ)) = ∑' b : ℤ, FourierTransform.fourier (gx x) (b : ℝ) := by
      simpa using hp
    rw [h0_eq]
    congr 1; ext b; exact hfourier_gx x b
  -- Step 4: Split smoothKernel by residue classes mod r and combine with hpois_x
  have hsplit : smoothKernel P M ((a : ℝ) / (r : ℝ) + β) =
      ∑ x ∈ Finset.range r, eC (((a : ℝ) * ((P.eval (x : ℤ) : ℤ) : ℝ)) / (r : ℝ)) * (∑' k : ℤ, gx x (k : ℝ)) := by
    let B : ℤ := 2 * (M : ℤ) + (r : ℤ) + 1
    have htsum_eq_fin : ∀ x ∈ Finset.range r,
        (∑' k : ℤ, gx x (k : ℝ)) = ∑ k ∈ Finset.Icc (-B) B, gx x (k : ℝ) := by
      intro x hx
      have hxlt : x < r := Finset.mem_range.mp hx
      refine tsum_eq_sum fun k hk => ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hk
      dsimp [gx]
      have hw0 : wBump (((x : ℝ) + (r : ℝ) * (k : ℝ)) / (M : ℝ)) = 0 := by
        apply wBump_eq_zero_of_not_mem
        by_cases h1 : -B ≤ k
        · right
          have hkgt : B < k := hk h1
          have hkR : (2 * (M : ℝ) + (r : ℝ) + 1) < (k : ℝ) := by exact_mod_cast hkgt
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hprod : 2 * (M : ℝ) + (r : ℝ) + 1 ≤ (r : ℝ) * (k : ℝ) := by nlinarith
          rw [lt_div_iff₀ hMpos]; linarith [Nat.cast_nonneg (α := ℝ) x]
        · left
          have hklt : k < -B := not_le.mp h1
          have hkR : (k : ℝ) < -(2 * (M : ℝ) + (r : ℝ) + 1) := by exact_mod_cast hklt
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hxr : (x : ℝ) < (r : ℝ) := by exact_mod_cast hxlt
          have hprod : (r : ℝ) * (k : ℝ) ≤ -(2 * (M : ℝ) + (r : ℝ) + 1) := by nlinarith
          rw [div_lt_iff₀ hMpos]; linarith
      rw [hw0]; simp
    rw [Finset.sum_congr rfl fun x hx => by rw [htsum_eq_fin x hx, Finset.mul_sum]]
    rw [← Finset.sum_product']
    unfold smoothKernel
    -- Rewrite both sides as sums over the same support using Finset.sum_bij' (or sum over larger box)
    have hterm_eq : ∀ (x : ℕ) (k : ℤ),
        eC (((a : ℝ) * ((P.eval (x : ℤ) : ℤ) : ℝ)) / (r : ℝ)) * gx x (k : ℝ) =
        (wBump ((((x : ℤ) + (r : ℤ) * k : ℤ) : ℝ) / (M : ℝ)) : ℂ) *
          eC (((a : ℝ) / (r : ℝ) + β) * ((P.eval ((x : ℤ) + (r : ℤ) * k) : ℤ) : ℝ)) := by
      intro x k
      dsimp [gx]
      have hcast : (((x : ℤ) + (r : ℤ) * k : ℤ) : ℝ) = (x : ℝ) + (r : ℝ) * (k : ℝ) := by push_cast; ring
      have hdvd : (r : ℤ) ∣ a * P.eval (x : ℤ) - a * P.eval ((x : ℤ) + (r : ℤ) * k) := by
        rw [← mul_sub]
        apply dvd_mul_of_dvd_right
        apply poly_eval_sub_dvd_of_dvd P
        exact ⟨-k, by ring⟩
      have heq := eC_div_eq_of_dvd (by omega : 0 < r) hdvd
      have h1 : (((a * P.eval (x : ℤ) : ℤ) : ℝ) / (r : ℝ)) = (a : ℝ) * ((P.eval (x : ℤ) : ℤ) : ℝ) / (r : ℝ) := by
        push_cast; ring
      have h2 : (((a * P.eval ((x : ℤ) + (r : ℤ) * k) : ℤ) : ℝ) / (r : ℝ)) =
          (a : ℝ) / (r : ℝ) * ((P.eval ((x : ℤ) + (r : ℤ) * k) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h1, h2] at heq
      rw [← hcast, polyR_eval_int, heq, add_mul, eC_add]
      ring
    conv_rhs => rw [Finset.sum_congr rfl fun xk _ => hterm_eq xk.1 xk.2]
    let fN : ℤ → ℂ := fun n =>
      (wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (((a : ℝ) / (r : ℝ) + β) * ((P.eval n : ℤ) : ℝ))
    change ∑ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)), fN n =
      ∑ xk ∈ Finset.range r ×ˢ Finset.Icc (-B) B, fN ((xk.1 : ℤ) + (r : ℤ) * xk.2)
    have hre_img : (∑ xk ∈ Finset.range r ×ˢ Finset.Icc (-B) B, fN ((xk.1 : ℤ) + (r : ℤ) * xk.2)) =
        ∑ n ∈ (Finset.range r ×ˢ Finset.Icc (-B) B).image (fun xk : ℕ × ℤ => (xk.1 : ℤ) + (r : ℤ) * xk.2), fN n := by
      refine (Finset.sum_image (f := fN) (g := fun xk : ℕ × ℤ => (xk.1 : ℤ) + (r : ℤ) * xk.2)
        fun xk1 h1 xk2 h2 heq => ?_).symm
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      have hdvd : (r : ℤ) ∣ (xk1.1 : ℤ) - (xk2.1 : ℤ) := ⟨xk2.2 - xk1.2, by linarith⟩
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by
        by_contra hqnz
        have h1' : (1 : ℤ) ≤ |q| := Int.one_le_abs hqnz
        have h2' : (r : ℤ) ≤ (r : ℤ) * |q| := by nlinarith
        have h3' : |(xk1.1 : ℤ) - (xk2.1 : ℤ)| = (r : ℤ) * |q| := by
          rw [hq, abs_mul, abs_of_pos (by exact_mod_cast (show 0 < r by omega))]
        have h4' : |(xk1.1 : ℤ) - (xk2.1 : ℤ)| < (r : ℤ) := by rw [abs_lt]; constructor <;> omega
        linarith
      rw [hq0, mul_zero] at hq
      have hx_eq : xk1.1 = xk2.1 := by omega
      have hk_eq : xk1.2 = xk2.2 := by
        have : (r : ℤ) * xk1.2 = (r : ℤ) * xk2.2 := by linarith
        exact mul_left_cancel₀ (by exact_mod_cast (show r ≠ 0 by omega)) this
      exact Prod.ext hx_eq hk_eq
    rw [hre_img]
    have hsub : Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)) ⊆
        (Finset.range r ×ˢ Finset.Icc (-B) B).image (fun xk : ℕ × ℤ => (xk.1 : ℤ) + (r : ℤ) * xk.2) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_image]
      have hrZ_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast (show 0 < r by omega)
      let xZ : ℤ := Int.emod n (r : ℤ)
      let k : ℤ := Int.ediv n (r : ℤ)
      have hx0 : 0 ≤ xZ := Int.emod_nonneg n hrZ_pos.ne'
      have hxlt : xZ < (r : ℤ) := Int.emod_lt_of_pos n hrZ_pos
      let x : ℕ := xZ.toNat
      have hxcast : (x : ℤ) = xZ := Int.toNat_of_nonneg hx0
      have hdiv : (r : ℤ) * k + xZ = n := Int.mul_ediv_add_emod n (r : ℤ)
      have hk_bound : -B ≤ k ∧ k ≤ B := by
        have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
        dsimp [B]
        constructor
        · by_contra hlt; push Not at hlt
          have : (r : ℤ) * k ≤ (r : ℤ) * (-(2 * (M : ℤ) + (r : ℤ) + 2)) :=
            mul_le_mul_of_nonneg_left (by omega) hrZ_pos.le
          nlinarith
        · by_contra hgt; push Not at hgt
          have : (r : ℤ) * (2 * (M : ℤ) + (r : ℤ) + 2) ≤ (r : ℤ) * k :=
            mul_le_mul_of_nonneg_left (by omega) hrZ_pos.le
          nlinarith
      refine ⟨(x, k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr hk_bound⟩, ?_⟩
      dsimp; linarith
    refine Finset.sum_subset hsub fun n _ hn_not => ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hn_not
    dsimp [fN]
    have hw0 : wBump ((n : ℝ) / (M : ℝ)) = 0 := by
      apply wBump_eq_zero_of_not_mem
      by_cases h1 : -(M : ℤ) ≤ n
      · right
        have hgt : 2 * (M : ℤ) < n := hn_not h1
        have hgtR : 2 * (M : ℝ) < (n : ℝ) := by exact_mod_cast hgt
        rw [lt_div_iff₀ hMpos]; linarith
      · left
        have hlt : n < -(M : ℤ) := not_le.mp h1
        have hltR : (n : ℝ) < -(M : ℝ) := by exact_mod_cast hlt
        rw [div_lt_iff₀ hMpos]; linarith
    rw [hw0]; simp
  rw [hsplit]
  simp_rw [hpois_x]
  -- Pull constant eC(a P(x) / r) inside tsum and swap finite sum over x with tsum over b
  have hsumm_term : ∀ x ∈ Finset.range r,
      Summable (fun b : ℤ => eC (((a : ℝ) * ((P.eval (x : ℤ) : ℤ) : ℝ)) / (r : ℝ)) *
        (((M : ℂ) / (r : ℂ)) * eC (((b : ℝ) * (x : ℝ)) / (r : ℝ)) * oscInt P M β ((b : ℝ) / (r : ℝ)))) := by
    intro x _
    refine Summable.of_norm_bounded (g := fun b => ((M : ℝ) / (r : ℝ)) * ‖oscInt P M β ((b : ℝ) / (r : ℝ))‖)
      (hsumm_osc.mul_left _) fun b => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_eC, norm_eC, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    ring_nf; exact le_rfl
  have h1 : (∑ x ∈ Finset.range r, eC (((a : ℝ) * ((P.eval (x : ℤ) : ℤ) : ℝ)) / (r : ℝ)) *
      (∑' b : ℤ, ((M : ℂ) / (r : ℂ)) * eC (((b : ℝ) * (x : ℝ)) / (r : ℝ)) * oscInt P M β ((b : ℝ) / (r : ℝ)))) =
      ∑ x ∈ Finset.range r, ∑' b : ℤ, eC (((a : ℝ) * ((P.eval (x : ℤ) : ℤ) : ℝ)) / (r : ℝ)) *
        (((M : ℂ) / (r : ℂ)) * eC (((b : ℝ) * (x : ℝ)) / (r : ℝ)) * oscInt P M β ((b : ℝ) / (r : ℝ))) := by
    refine Finset.sum_congr rfl fun x _ => (tsum_mul_left).symm
  rw [h1, ← Summable.tsum_finsetSum hsumm_term, ← tsum_mul_left]
  congr 1; ext b
  unfold completeSum
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hec : eC (((a : ℝ) * ((P.eval (x : ℤ) : ℤ) : ℝ)) / (r : ℝ)) * eC (((b : ℝ) * (x : ℝ)) / (r : ℝ)) =
      eC ((((Polynomial.C a * P + Polynomial.C b * Polynomial.X).eval (x : ℤ) : ℤ) : ℝ) / (r : ℝ)) := by
    rw [← eC_add]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast; ring
  rw [← hec]; ring

-- Elementary bound: ∑' (b : ℤ), (if b = 0 then 0 else 1 / b^2) <= 4
lemma tsum_inv_sq_int_le :
    (∑' b : ℤ, if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2)) ≤ 4 := by
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have hinv_int : Summable (fun b : ℤ => (1 : ℝ) / ((b : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using h1, by simpa using h1⟩
  have hint_s : Summable (fun b : ℤ => if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun b => by split_ifs <;> positivity) (fun b => ?_) hinv_int
    split_ifs
    · positivity
    · exact le_rfl
  have htele : ∀ m : ℕ, (∑ n ∈ Finset.range (m + 1), if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2)) ≤
      if m = 0 then 0 else 2 - 1 / (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      by_cases hk0 : k = 0
      · subst hk0; simp; norm_num
      · simp only [hk0, ite_false] at ih
        have hk1_ne : k + 1 ≠ 0 := by omega
        simp only [hk1_ne, ite_false]
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hstep : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          have h1' : (1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            field_simp [hkpos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
          rw [h1']
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        linarith
  have hfin_bound : ∀ s : Finset ℤ, (∑ b ∈ s, if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2)) ≤ 4 := by
    intro s
    let N : ℕ := s.sup Int.natAbs
    have hsub : s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro b hb
      have hle : b.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hb
      rw [Finset.mem_Icc]
      omega
    have hle1 : (∑ b ∈ s, if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2)) ≤
        ∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => by split_ifs <;> positivity)
    have hsplit_box :
        (∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2)) ≤
          2 * (∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2)) := by
      have hcov : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆
          (Finset.range (N + 1)).image (fun n : ℕ => (n : ℤ)) ∪
          (Finset.range (N + 1)).image (fun n : ℕ => -(n : ℤ)) := by
        intro b hb
        rw [Finset.mem_Icc] at hb
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        by_cases hb0 : 0 ≤ b
        · left; refine ⟨b.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hb0⟩
        · right; refine ⟨(-b).toNat, Finset.mem_range.mpr (by omega), by have := Int.toNat_of_nonneg (show 0 ≤ -b by omega); omega⟩
      calc _ ≤ ∑ b ∈ (Finset.range (N + 1)).image (fun n : ℕ => (n : ℤ)) ∪
                  (Finset.range (N + 1)).image (fun n : ℕ => -(n : ℤ)),
                (if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by split_ifs <;> positivity)
        _ ≤ (∑ b ∈ (Finset.range (N + 1)).image (fun n : ℕ => (n : ℤ)), if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2)) +
            (∑ b ∈ (Finset.range (N + 1)).image (fun n : ℕ => -(n : ℤ)), if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2)) := by
              have hui := Finset.sum_union_inter
                (s₁ := (Finset.range (N + 1)).image (fun n : ℕ => (n : ℤ)))
                (s₂ := (Finset.range (N + 1)).image (fun n : ℕ => -(n : ℤ)))
                (f := fun b : ℤ => if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2))
              have hinter : 0 ≤ ∑ b ∈ (Finset.range (N + 1)).image (fun n : ℕ => (n : ℤ)) ∩
                  (Finset.range (N + 1)).image (fun n : ℕ => -(n : ℤ)),
                  if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2) :=
                Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
              linarith
        _ = (∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2)) +
            (∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2)) := by
              congr 1
              · rw [Finset.sum_image (f := fun b : ℤ => if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2))
                    (g := fun n : ℕ => (n : ℤ)) (fun a _ b _ h => Int.ofNat.inj h)]
                refine Finset.sum_congr rfl fun n _ => by simp
              · rw [Finset.sum_image (f := fun b : ℤ => if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2))
                    (g := fun n : ℕ => -(n : ℤ)) (fun a _ b _ h => Int.ofNat.inj (neg_inj.mp h))]
                refine Finset.sum_congr rfl fun n _ => by simp
        _ = _ := by ring
    have ht := htele N
    have hle2 : (∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2)) ≤ 2 := by
      split_ifs at ht with hN0
      · linarith
      · have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith
    linarith
  exact le_of_tendsto hint_s.hasSum (Filter.Eventually.of_forall hfin_bound)

-- Main Section 3 theorem: sharp bound on the smoothed Weyl kernel on major arcs
lemma smooth_kernel_bound (P : Polynomial ℤ) (hd3 : 3 ≤ P.natDegree) (hd4 : P.natDegree ≤ 4)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ r : ℕ, 1 ≤ r → r ≤ P.leadingCoeff.natAbs * M →
      ∀ a : ℤ, a.natAbs.Coprime r → ∀ β : ℝ,
        |β| ≤ 2 / ((r : ℝ) * (M : ℝ) ^ (P.natDegree - 1)) →
        ‖smoothKernel P M ((a : ℝ) / (r : ℝ) + β)‖ ≤
          C * (M : ℝ) * (r : ℝ) ^ (-(1 / (P.natDegree : ℝ)) + η) *
            (1 + (M : ℝ) ^ P.natDegree * |β|) ^ (-(1 / (P.natDegree : ℝ))) := by
  set d := P.natDegree
  have hPne : P ≠ 0 := by
    intro h0; have hd0 : d = 0 := by dsimp [d]; rw [h0, Polynomial.natDegree_zero]
    omega
  have hLpos : 0 < P.leadingCoeff.natAbs := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne)
  obtain ⟨CH, hCH_pos, hHua⟩ := hua_complete_sum P hd3 hd4 hη
  obtain ⟨CV, hCV_pos, hVdc⟩ := oscInt_vdc_bound P hd3 hd4
  obtain ⟨B0, hB0⟩ := exists_nat_gt (4 * polyDerConst P)
  let Lnat := P.leadingCoeff.natAbs
  let Ctail : ℝ := 8000 * ((Lnat : ℝ) ^ 2) * ((Lnat : ℝ) + 2)
  let Ctot : ℝ := CH * ((2 * (B0 : ℝ) + 1) * CV + Ctail)
  have hCtot_pos : 0 < Ctot := by
    have hL1 : (1 : ℝ) ≤ (Lnat : ℝ) := by exact_mod_cast hLpos
    have hCt : 0 < Ctail := by dsimp [Ctail]; positivity
    dsimp [Ctot]; positivity
  refine ⟨Ctot, hCtot_pos, fun M hM r hr hrL a hcop β hβ => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [smoothKernel_poisson P hd3 hd4 (by omega) hr a β, norm_mul, norm_div,
      Complex.norm_natCast, Complex.norm_natCast]
  -- Bound the tsum term-by-term!
  let maj : ℤ → ℝ := fun b =>
    (CH * (r : ℝ) ^ (1 - 1 / (d : ℝ) + η)) *
      ((if b ∈ Finset.Icc (-(B0 : ℤ)) (B0 : ℤ) then CV * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) else 0) +
       (if b = 0 then (0 : ℝ) else (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / ((b : ℝ) ^ 2))))
  have hinv_s : Summable (fun b : ℤ => if b = 0 then (0 : ℝ) else (1 : ℝ) / ((b : ℝ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    have hinv_int : Summable (fun b : ℤ => (1 : ℝ) / ((b : ℝ) ^ 2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using h1, by simpa using h1⟩
    refine Summable.of_nonneg_of_le (fun b => by split_ifs <;> positivity) (fun b => ?_) hinv_int
    split_ifs
    · positivity
    · exact le_rfl
  have hfin_s : Summable (fun b : ℤ =>
      if b ∈ Finset.Icc (-(B0 : ℤ)) (B0 : ℤ) then CV * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(B0 : ℤ)) (B0 : ℤ)) fun b hb => by simp [hb]
  have htail_s : Summable (fun b : ℤ =>
      if b = 0 then (0 : ℝ) else (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / ((b : ℝ) ^ 2))) := by
    have := hinv_s.mul_left (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2)
    refine this.congr fun b => by split_ifs <;> simp
  have hmaj_s : Summable maj := (hfin_s.add htail_s).mul_left _
  have hterm_le : ∀ b : ℤ,
      ‖completeSum r (Polynomial.C a * P + Polynomial.C b * Polynomial.X) *
          oscInt P M β ((b : ℝ) / (r : ℝ))‖ ≤ maj b := by
    intro b
    rw [norm_mul]
    have hH := hHua r hr a b hcop
    dsimp [maj]
    refine mul_le_mul hH ?_ (norm_nonneg _) (by positivity)
    by_cases hb : b ∈ Finset.Icc (-(B0 : ℤ)) (B0 : ℤ)
    · simp only [hb, ite_true]
      have h1 := hVdc M (by omega) β ((b : ℝ) / (r : ℝ))
      have h2 : (0 : ℝ) ≤ if b = 0 then 0 else 2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2 * (1 / (b : ℝ) ^ 2) := by
        split_ifs <;> positivity
      linarith
    · simp only [hb, ite_false, zero_add]
      have hb_abs : (B0 : ℝ) < |(b : ℝ)| := by
        simp only [Finset.mem_Icc, not_and, not_le] at hb
        by_cases hneg : -(B0 : ℤ) ≤ b
        · have : (B0 : ℤ) < b := hb hneg
          have hR : (B0 : ℝ) < (b : ℝ) := by exact_mod_cast this
          rw [abs_of_pos (by linarith : (0 : ℝ) < (b : ℝ))]; exact hR
        · push Not at hneg
          have hR : (b : ℝ) < -(B0 : ℝ) := by exact_mod_cast hneg
          rw [abs_of_neg (by linarith : (b : ℝ) < 0)]; linarith
      have hb_neZ : b ≠ 0 := fun h0 => by rw [h0, Int.cast_zero, abs_zero] at hb_abs; linarith [Nat.cast_nonneg (α := ℝ) B0]
      have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb_neZ
      simp only [hb_neZ, ite_false]
      have hγ_ne : (b : ℝ) / (r : ℝ) ≠ 0 := div_ne_zero hb_ne hrpos.ne'
      have hdom : 2 * |β| * polyDerConst P * (M : ℝ) ^ d ≤ |(b : ℝ) / (r : ℝ)| * (M : ℝ) := by
        rw [abs_div, abs_of_pos hrpos]
        have hMd : (M : ℝ) ^ d = (M : ℝ) ^ (d - 1) * (M : ℝ) := by
          have : d = (d - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        have hβM : |β| * (M : ℝ) ^ d ≤ 2 * (M : ℝ) / (r : ℝ) := by
          rw [hMd, ← mul_assoc]
          have h1 := mul_le_mul_of_nonneg_right hβ (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ (d - 1) * (M : ℝ))
          have h2 : (2 / ((r : ℝ) * (M : ℝ) ^ (d - 1))) * ((M : ℝ) ^ (d - 1) * (M : ℝ)) = 2 * (M : ℝ) / (r : ℝ) := by
            field_simp [hrpos.ne', (show (M : ℝ) ^ (d - 1) ≠ 0 by positivity)]
          linarith
        have h1 : 2 * |β| * polyDerConst P * (M : ℝ) ^ d = (2 * polyDerConst P) * (|β| * (M : ℝ) ^ d) := by ring
        rw [h1]
        have h2 : (2 * polyDerConst P) * (|β| * (M : ℝ) ^ d) ≤ (2 * polyDerConst P) * (2 * (M : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hβM (by linarith [polyDerConst_pos P])
        have h3 : (2 * polyDerConst P) * (2 * (M : ℝ) / (r : ℝ)) = (4 * polyDerConst P) * ((M : ℝ) / (r : ℝ)) := by ring
        have h4 : (4 * polyDerConst P) * ((M : ℝ) / (r : ℝ)) ≤ |(b : ℝ)| * ((M : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_trans hB0.le hb_abs.le) (by positivity)
        have h5 : |(b : ℝ)| * ((M : ℝ) / (r : ℝ)) = |(b : ℝ)| / (r : ℝ) * (M : ℝ) := by ring
        linarith
      have hibp := oscInt_ibp2_for_poly P hd3 hd4 (by omega) hγ_ne hdom
      have heq : 2000 / (((b : ℝ) / (r : ℝ)) ^ 2 * (M : ℝ) ^ 2) =
          (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / (b : ℝ) ^ 2) := by
        field_simp [hrpos.ne', hMpos.ne', hb_ne]
      rwa [heq] at hibp
  have hsumm_norm : Summable (fun b : ℤ =>
      ‖completeSum r (Polynomial.C a * P + Polynomial.C b * Polynomial.X) *
          oscInt P M β ((b : ℝ) / (r : ℝ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_s
  have hnorm_tsum : ‖∑' b : ℤ, completeSum r (Polynomial.C a * P + Polynomial.C b * Polynomial.X) *
      oscInt P M β ((b : ℝ) / (r : ℝ))‖ ≤ ∑' b : ℤ, maj b :=
    le_trans (norm_tsum_le_tsum_norm hsumm_norm) (Summable.tsum_le_tsum hterm_le hsumm_norm hmaj_s)
  -- Evaluate ∑' b, maj b
  have htsum_maj : (∑' b : ℤ, maj b) ≤
      (CH * (r : ℝ) ^ (1 - 1 / (d : ℝ) + η)) *
        ((2 * (B0 : ℝ) + 1) * CV * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) +
          8000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
    dsimp [maj]
    rw [tsum_mul_left, Summable.tsum_add hfin_s htail_s]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · rw [tsum_eq_sum (s := Finset.Icc (-(B0 : ℤ)) (B0 : ℤ)) (fun b hb => by simp [hb])]
      have hcardN : (Finset.Icc (-(B0 : ℤ)) (B0 : ℤ)).card = 2 * B0 + 1 := by
        rw [Int.card_Icc]; omega
      have hcard : ((Finset.Icc (-(B0 : ℤ)) (B0 : ℤ)).card : ℝ) = 2 * (B0 : ℝ) + 1 := by
        rw [hcardN]; push_cast; ring
      have hcongr : (∑ b ∈ Finset.Icc (-(B0 : ℤ)) (B0 : ℤ),
          if b ∈ Finset.Icc (-(B0 : ℤ)) (B0 : ℤ) then CV * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) else 0) =
          ∑ _ ∈ Finset.Icc (-(B0 : ℤ)) (B0 : ℤ), CV * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) :=
        Finset.sum_congr rfl fun b hb => by simp [hb]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]
    · have heq : (∑' b : ℤ, if b = 0 then (0 : ℝ) else (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / (b : ℝ) ^ 2)) =
          (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * (∑' b : ℤ, if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2)) := by
        rw [← tsum_mul_left]; congr 1; ext b; split_ifs <;> simp
      rw [heq]
      have h4 := tsum_inv_sq_int_le
      have hnn : (0 : ℝ) ≤ 2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2 := by positivity
      calc (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * (∑' b : ℤ, if b = 0 then (0 : ℝ) else 1 / ((b : ℝ) ^ 2))
          ≤ (2000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2) * 4 := mul_le_mul_of_nonneg_left h4 hnn
        _ = 8000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2 := by ring
  -- Compare (r/M)^2 to (1 + M^d |β|)^(-1/d)
  have htail_le : 8000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤
      Ctail * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) := by
    have hL1 : (1 : ℝ) ≤ (Lnat : ℝ) := by exact_mod_cast hLpos
    have hrM_le : (r : ℝ) / (M : ℝ) ≤ (Lnat : ℝ) := by
      rw [div_le_iff₀ hMpos]; exact_mod_cast hrL
    have hMd : (M : ℝ) ^ d = (M : ℝ) ^ (d - 1) * (M : ℝ) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hβM : (M : ℝ) ^ d * |β| ≤ 2 * (M : ℝ) / (r : ℝ) := by
      rw [hMd, mul_comm ((M : ℝ) ^ (d - 1) * (M : ℝ))]
      have h1 := mul_le_mul_of_nonneg_right hβ (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ (d - 1) * (M : ℝ))
      have h2 : (2 / ((r : ℝ) * (M : ℝ) ^ (d - 1))) * ((M : ℝ) ^ (d - 1) * (M : ℝ)) = 2 * (M : ℝ) / (r : ℝ) := by
        field_simp [hrpos.ne', (show (M : ℝ) ^ (d - 1) ≠ 0 by positivity)]
      linarith
    have h1_le_L : 1 ≤ (Lnat : ℝ) * ((M : ℝ) / (r : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hrM_le (div_nonneg hMpos.le hrpos.le)
      have h2 : (r : ℝ) / (M : ℝ) * ((M : ℝ) / (r : ℝ)) = 1 := by field_simp [hMpos.ne', hrpos.ne']
      linarith
    have hsum_le : 1 + (M : ℝ) ^ d * |β| ≤ ((Lnat : ℝ) + 2) * ((M : ℝ) / (r : ℝ)) := by
      have h2eq : 2 * (M : ℝ) / (r : ℝ) = 2 * ((M : ℝ) / (r : ℝ)) := by ring
      linarith
    have h1d_le1 : (1 / (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < d by omega))]; exact_mod_cast (show 1 ≤ d by omega)
    have hinv_le : (1 + (M : ℝ) ^ d * |β|) ^ (1 / (d : ℝ)) ≤
        ((Lnat : ℝ) + 2) * ((M : ℝ) / (r : ℝ)) := by
      have hbase_ge1 : (1 : ℝ) ≤ 1 + (M : ℝ) ^ d * |β| := by
        have : 0 ≤ (M : ℝ) ^ d * |β| := by positivity
        linarith
      calc (1 + (M : ℝ) ^ d * |β|) ^ (1 / (d : ℝ))
          ≤ (1 + (M : ℝ) ^ d * |β|) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase_ge1 h1d_le1
        _ = 1 + (M : ℝ) ^ d * |β| := Real.rpow_one _
        _ ≤ ((Lnat : ℝ) + 2) * ((M : ℝ) / (r : ℝ)) := hsum_le
    have hinv_ge : (1 : ℝ) / (((Lnat : ℝ) + 2) * ((M : ℝ) / (r : ℝ))) ≤
        (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) := by
      rw [Real.rpow_neg (by positivity), one_div]
      exact inv_anti₀ (by positivity) hinv_le
    have hrm_sq : (r : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ (Lnat : ℝ) ^ 2 * ((r : ℝ) / (M : ℝ)) := by
      have h1 : (r : ℝ) / (M : ℝ) ≤ (Lnat : ℝ) ^ 2 := le_trans hrM_le (by nlinarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hrpos.le hMpos.le)
      have h3 : (r : ℝ) / (M : ℝ) * ((r : ℝ) / (M : ℝ)) = (r : ℝ) ^ 2 / (M : ℝ) ^ 2 := by ring
      linarith
    have hfac : (r : ℝ) / (M : ℝ) = ((Lnat : ℝ) + 2) * (1 / (((Lnat : ℝ) + 2) * ((M : ℝ) / (r : ℝ)))) := by
      have hL2 : (Lnat : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hMpos.ne', hrpos.ne', hL2]
    dsimp [Ctail]
    calc 8000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2
        = 8000 * ((r : ℝ) ^ 2 / (M : ℝ) ^ 2) := by ring
      _ ≤ 8000 * ((Lnat : ℝ) ^ 2 * ((r : ℝ) / (M : ℝ))) := mul_le_mul_of_nonneg_left hrm_sq (by norm_num)
      _ = 8000 * (Lnat : ℝ) ^ 2 * ((Lnat : ℝ) + 2) * (1 / (((Lnat : ℝ) + 2) * ((M : ℝ) / (r : ℝ)))) := by
            rw [hfac]; ring
      _ ≤ 8000 * (Lnat : ℝ) ^ 2 * ((Lnat : ℝ) + 2) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_ge (by positivity)
  have hcombine : (M : ℝ) / (r : ℝ) * (CH * (r : ℝ) ^ (1 - 1 / (d : ℝ) + η)) =
      CH * (M : ℝ) * (r : ℝ) ^ (-(1 / (d : ℝ)) + η) := by
    have hr_rpow : (r : ℝ) ^ (1 - 1 / (d : ℝ) + η) / (r : ℝ) = (r : ℝ) ^ (-(1 / (d : ℝ)) + η) := by
      rw [div_eq_iff hrpos.ne', ← Real.rpow_add_one hrpos.ne']
      congr 1; ring
    calc (M : ℝ) / (r : ℝ) * (CH * (r : ℝ) ^ (1 - 1 / (d : ℝ) + η))
        = CH * (M : ℝ) * ((r : ℝ) ^ (1 - 1 / (d : ℝ) + η) / (r : ℝ)) := by ring
      _ = CH * (M : ℝ) * (r : ℝ) ^ (-(1 / (d : ℝ)) + η) := by rw [hr_rpow]
  calc (M : ℝ) / (r : ℝ) *
        ‖∑' b : ℤ, completeSum r (Polynomial.C a * P + Polynomial.C b * Polynomial.X) *
            oscInt P M β ((b : ℝ) / (r : ℝ))‖
      ≤ (M : ℝ) / (r : ℝ) *
          ((CH * (r : ℝ) ^ (1 - 1 / (d : ℝ) + η)) *
            ((2 * (B0 : ℝ) + 1) * CV * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) +
              8000 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_trans hnorm_tsum htsum_maj) (by positivity)
    _ ≤ (M : ℝ) / (r : ℝ) *
          ((CH * (r : ℝ) ^ (1 - 1 / (d : ℝ) + η)) *
            ((2 * (B0 : ℝ) + 1) * CV * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) +
              Ctail * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = ((M : ℝ) / (r : ℝ) * (CH * (r : ℝ) ^ (1 - 1 / (d : ℝ) + η))) *
          (((2 * (B0 : ℝ) + 1) * CV + Ctail) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ)))) := by ring
    _ = (CH * (M : ℝ) * (r : ℝ) ^ (-(1 / (d : ℝ)) + η)) *
          (((2 * (B0 : ℝ) + 1) * CV + Ctail) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ)))) := by rw [hcombine]
    _ = Ctot * (M : ℝ) * (r : ℝ) ^ (-(1 / (d : ℝ)) + η) *
          (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) := by dsimp [Ctot]; ring

/-! ### Section 4: Periodic majorant, Fourier bounds, L2 Parseval, TT* + Holder -/

noncomputable def distInt (t : ℝ) : ℝ := |t - (round t : ℝ)|

lemma distInt_nonneg (t : ℝ) : 0 ≤ distInt t := abs_nonneg _

lemma distInt_le_abs_sub (t : ℝ) (k : ℤ) : distInt t ≤ |t - (k : ℝ)| := round_le t k

lemma distInt_periodic : Function.Periodic distInt 1 := by
  intro t
  unfold distInt
  have h1 : round (t + 1) = round t + 1 := by
    simpa using round_add_intCast t (1 : ℤ)
  rw [h1]
  push_cast
  ring_nf

lemma distInt_eq_abs_on {t : ℝ} (h1 : (-1 / 2 : ℝ) ≤ t) (h2 : t ≤ (1 / 2 : ℝ)) :
    distInt t = |t| := by
  apply le_antisymm
  · simpa using distInt_le_abs_sub t 0
  · unfold distInt
    by_cases h0 : round t = 0
    · rw [h0]; simp
    · have hge1 : (1 : ℝ) ≤ |(round t : ℝ)| := by
        have h1' : (1 : ℤ) ≤ |round t| := Int.one_le_abs h0
        exact_mod_cast h1'
      have htri : |(round t : ℝ)| - |t| ≤ |t - (round t : ℝ)| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub (round t : ℝ) t
      have ht_le : |t| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      linarith

lemma continuous_distInt : Continuous distInt := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 : distInt y ≤ distInt x + |y - x| := by
    calc distInt y ≤ |y - (round x : ℝ)| := distInt_le_abs_sub y (round x)
      _ = |(y - x) + (x - (round x : ℝ))| := by ring_nf
      _ ≤ |y - x| + |x - (round x : ℝ)| := abs_add_le _ _
      _ = distInt x + |y - x| := by unfold distInt; ring
  have h2 : distInt x ≤ distInt y + |y - x| := by
    calc distInt x ≤ |x - (round y : ℝ)| := distInt_le_abs_sub x (round y)
      _ = |(x - y) + (y - (round y : ℝ))| := by ring_nf
      _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _
      _ = distInt y + |y - x| := by unfold distInt; rw [abs_sub_comm]; ring
  rw [abs_lt]; constructor <;> linarith

noncomputable def zM (d M : ℕ) (t : ℝ) : ℝ :=
  1 / (1 + (M : ℝ) ^ d * distInt t)

lemma zM_pos (d M : ℕ) (t : ℝ) : 0 < zM d M t := by
  unfold zM
  have h : 0 ≤ (M : ℝ) ^ d * distInt t := mul_nonneg (by positivity) (distInt_nonneg t)
  positivity

lemma zM_le_one (d M : ℕ) (t : ℝ) : zM d M t ≤ 1 := by
  unfold zM
  have h : 0 ≤ (M : ℝ) ^ d * distInt t := mul_nonneg (by positivity) (distInt_nonneg t)
  rw [div_le_one (by linarith)]
  linarith

lemma zM_periodic (d M : ℕ) : Function.Periodic (zM d M) 1 := by
  intro t
  unfold zM
  rw [distInt_periodic t]

lemma wBump_le_three (s : ℝ) : wBump s ≤ 3 := by
  unfold wBump
  split_ifs with h
  · exact (qPoly_bounds h.1 h.2).2.1
  · norm_num

lemma cont_finset_sum {α E ι : Type*} [TopologicalSpace α] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : α => (0 : E)))
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma int_finset_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hint_all : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x => ∑ i ∈ t, f i x) μ := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simpa using (integrable_zero α E μ)
    | insert b t hb iht =>
      have h2 : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_insert hb
      rw [h2]
      exact (ht b (Finset.mem_insert_self b t)).add
        (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    have hsum_int := hint_all s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma intervalInt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hint_all : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => exact IntervalIntegrable.zero
    | insert d t hd iht =>
      have h2 : (fun x => ∑ i ∈ insert d t, f i x) = fun x => f d x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_insert hd
      rw [h2]
      exact (ht d (Finset.mem_insert_self d t)).add
        (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have h1 : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hc
    have hsum_int := hint_all s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [h1, intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hsum_int,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hc]

lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

lemma continuous_zM (d M : ℕ) : Continuous (zM d M) := by
  unfold zM
  refine continuous_const.div (continuous_const.add (continuous_const.mul continuous_distInt)) fun t => ?_
  have h : 0 ≤ (M : ℝ) ^ d * distInt t := mul_nonneg (by positivity) (distInt_nonneg t)
  have hpos : (0 : ℝ) < 1 + (M : ℝ) ^ d * distInt t := by linarith
  exact hpos.ne'

noncomputable def majV (P : Polynomial ℤ) (M : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (P.leadingCoeff.natAbs * M),
    (1 / (r : ℝ)) * ∑ a ∈ Finset.range r, zM P.natDegree M (t - (a : ℝ) / (r : ℝ))

lemma majV_nonneg (P : Polynomial ℤ) (M : ℕ) (t : ℝ) : 0 ≤ majV P M t := by
  unfold majV
  refine Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun a _ => (zM_pos P.natDegree M _).le

lemma majV_periodic (P : Polynomial ℤ) (M : ℕ) : Function.Periodic (majV P M) 1 := by
  intro t
  unfold majV
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : t + 1 - (a : ℝ) / (r : ℝ) = (t - (a : ℝ) / (r : ℝ)) + 1 := by ring
  rw [h, zM_periodic]

lemma continuous_majV (P : Polynomial ℤ) (M : ℕ) : Continuous (majV P M) := by
  unfold majV
  have hinner : ∀ r : ℕ, Continuous (fun t : ℝ => ∑ a ∈ Finset.range r, zM P.natDegree M (t - (a : ℝ) / (r : ℝ))) :=
    fun r => cont_finset_sum (Finset.range r) fun a _ => (continuous_zM P.natDegree M).comp (continuous_id.sub continuous_const)
  exact cont_finset_sum _ fun r _ => continuous_const.mul (hinner r)

lemma fourierCoeffOn_zero_one (f : ℝ → ℂ) (ℓ : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f ℓ =
      ∫ x in (0 : ℝ)..1, eC (-(ℓ : ℝ) * x) * f x := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [smul_eq_mul, fourier_coe_apply]
  unfold eC
  congr 2
  push_cast
  ring

lemma fourierCoeffOn_zero_one_add {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) (ℓ : ℤ) :
    fourierCoeffOn zero_lt_one (fun x => f x + g x) ℓ =
      fourierCoeffOn zero_lt_one f ℓ + fourierCoeffOn zero_lt_one g ℓ := by
  rw [fourierCoeffOn_zero_one, fourierCoeffOn_zero_one, fourierCoeffOn_zero_one]
  have hcont : Continuous (fun x : ℝ => eC (-(ℓ : ℝ) * x)) := by
    unfold eC
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)))
  have h1 : IntervalIntegrable (fun x => eC (-(ℓ : ℝ) * x) * f x) volume 0 1 :=
    hf.continuousOn_mul hcont.continuousOn
  have h2 : IntervalIntegrable (fun x => eC (-(ℓ : ℝ) * x) * g x) volume 0 1 :=
    hg.continuousOn_mul hcont.continuousOn
  rw [← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun x _ => mul_add _ _ _

lemma fourierCoeffOn_zero_one_sub {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) (ℓ : ℤ) :
    fourierCoeffOn zero_lt_one (fun x => f x - g x) ℓ =
      fourierCoeffOn zero_lt_one f ℓ - fourierCoeffOn zero_lt_one g ℓ := by
  rw [fourierCoeffOn_zero_one, fourierCoeffOn_zero_one, fourierCoeffOn_zero_one]
  have hcont : Continuous (fun x : ℝ => eC (-(ℓ : ℝ) * x)) := by
    unfold eC
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)))
  have h1 : IntervalIntegrable (fun x => eC (-(ℓ : ℝ) * x) * f x) volume 0 1 :=
    hf.continuousOn_mul hcont.continuousOn
  have h2 : IntervalIntegrable (fun x => eC (-(ℓ : ℝ) * x) * g x) volume 0 1 :=
    hg.continuousOn_mul hcont.continuousOn
  rw [← intervalIntegral.integral_sub h1 h2]
  refine intervalIntegral.integral_congr fun x _ => mul_sub _ _ _

-- Summability of |fourierCoeffOn|^2 for any L2 function on (0, 1]
lemma summable_sq_fourierCoeffOn_zero_one {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    Summable (fun ℓ : ℤ => ‖fourierCoeffOn zero_lt_one f ℓ‖ ^ 2) := by
  have hpars := tsum_sq_fourierCoeffOn zero_lt_one hf
  simp only [sub_zero, inv_one, one_smul] at hpars
  by_cases h0 : (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) = 0
  · have hIoc : (∫ x in Set.Ioc (0 : ℝ) 1, ‖f x‖ ^ 2) = 0 := by
      rwa [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h0
    have hint_sq : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      hf.norm.integrable_sq
    have hae0 : (fun x => ‖f x‖ ^ 2) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _) hint_sq).mp hIoc
    have hcoeff0 : ∀ ℓ : ℤ, ‖fourierCoeffOn zero_lt_one f ℓ‖ ^ 2 = 0 := by
      intro ℓ
      rw [fourierCoeffOn_zero_one, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hae_mul : (fun x => eC (-(ℓ : ℝ) * x) * f x) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (fun _ => (0 : ℂ)) := by
        filter_upwards [hae0] with x hx
        have hfx : f x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
        simp [hfx]
      rw [integral_congr_ae hae_mul, integral_zero, norm_zero, zero_pow (by decide)]
    simp_rw [hcoeff0]
    exact summable_zero
  · by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hpars
    exact h0 hpars.symm

-- Real-valued L2 Parseval inner product on (0, 1] by polarization
lemma parseval_real_inner_Ioc {f g : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∫ x in (0 : ℝ)..1, f x * g x =
      ∑' ℓ : ℤ,
        (fourierCoeffOn zero_lt_one (fun x => (f x : ℂ)) ℓ *
          starRingEnd ℂ (fourierCoeffOn zero_lt_one (fun x => (g x : ℂ)) ℓ)).re := by
  have hf_int : IntervalIntegrable (fun x => (f x : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hf.integrable one_le_two
  have hg_int : IntervalIntegrable (fun x => (g x : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hg.integrable one_le_two
  have hfg_add : MemLp (fun x => ((f x : ℂ) + (g x : ℂ))) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hf.add hg
  have hfg_sub : MemLp (fun x => ((f x : ℂ) - (g x : ℂ))) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hf.sub hg
  have hp_add := tsum_sq_fourierCoeffOn zero_lt_one hfg_add
  have hp_sub := tsum_sq_fourierCoeffOn zero_lt_one hfg_sub
  simp only [sub_zero, inv_one, one_smul] at hp_add hp_sub
  have hs_add := summable_sq_fourierCoeffOn_zero_one hfg_add
  have hs_sub := summable_sq_fourierCoeffOn_zero_one hfg_sub
  have h4int : (∫ x in (0 : ℝ)..1, ‖(f x : ℂ) + (g x : ℂ)‖ ^ 2) -
      (∫ x in (0 : ℝ)..1, ‖(f x : ℂ) - (g x : ℂ)‖ ^ 2) =
      4 * ∫ x in (0 : ℝ)..1, f x * g x := by
    have hi1 : IntervalIntegrable (fun x => ‖(f x : ℂ) + (g x : ℂ)‖ ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact hfg_add.norm.integrable_sq
    have hi2 : IntervalIntegrable (fun x => ‖(f x : ℂ) - (g x : ℂ)‖ ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact hfg_sub.norm.integrable_sq
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h4sum : (∑' ℓ : ℤ, ‖fourierCoeffOn zero_lt_one (fun x => (f x : ℂ) + (g x : ℂ)) ℓ‖ ^ 2) -
      (∑' ℓ : ℤ, ‖fourierCoeffOn zero_lt_one (fun x => (f x : ℂ) - (g x : ℂ)) ℓ‖ ^ 2) =
      4 * ∑' ℓ : ℤ,
        (fourierCoeffOn zero_lt_one (fun x => (f x : ℂ)) ℓ *
          starRingEnd ℂ (fourierCoeffOn zero_lt_one (fun x => (g x : ℂ)) ℓ)).re := by
    rw [← hs_add.tsum_sub hs_sub, ← tsum_mul_left]
    congr 1; ext ℓ
    rw [fourierCoeffOn_zero_one_add hf_int hg_int, fourierCoeffOn_zero_one_sub hf_int hg_int]
    set z := fourierCoeffOn zero_lt_one (fun x => (f x : ℂ)) ℓ
    set w := fourierCoeffOn zero_lt_one (fun x => (g x : ℂ)) ℓ
    have hnormSq : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := fun u => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnormSq (z + w), hnormSq (z - w)]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  linarith

-- Orthogonality of roots of unity over Finset.range r
lemma sum_range_eC_div_eq (r : ℕ) (hr : 1 ≤ r) (ℓ : ℤ) :
    (∑ a ∈ Finset.range r, eC (-(ℓ : ℝ) * (a : ℝ) / (r : ℝ))) =
      if (r : ℤ) ∣ ℓ then (r : ℂ) else 0 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have hterm : ∀ a ∈ Finset.range r, eC (-(ℓ : ℝ) * (a : ℝ) / (r : ℝ)) = 1 := by
      intro a _
      have harg : -(ℓ : ℝ) * (a : ℝ) / (r : ℝ) = ((-(k * (a : ℤ)) : ℤ) : ℝ) := by
        have hℓ : (ℓ : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast hk
        rw [hℓ]; push_cast; field_simp [hrpos.ne']
      rw [harg, eC_int]
    rw [Finset.sum_congr rfl hterm]; simp
  · set ζ : ℂ := eC (-(ℓ : ℝ) / (r : ℝ))
    have hpow : ∀ a : ℕ, eC (-(ℓ : ℝ) * (a : ℝ) / (r : ℝ)) = ζ ^ a := by
      intro a
      induction a with
      | zero => simp [eC]
      | succ n ih =>
        rw [pow_succ, ← ih, ← eC_add]
        congr 1; push_cast; ring
    have hsum_eq : (∑ a ∈ Finset.range r, eC (-(ℓ : ℝ) * (a : ℝ) / (r : ℝ))) = ∑ a ∈ Finset.range r, ζ ^ a :=
      Finset.sum_congr rfl fun a _ => hpow a
    rw [hsum_eq]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      unfold eC at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have harg_eq : ((-(ℓ : ℝ) / (r : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((-(ℓ : ℝ) / (r : ℝ) : ℝ) : ℂ)
            = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
          _ = (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
      have hargR : -(ℓ : ℝ) / (r : ℝ) = (n : ℝ) := by exact_mod_cast harg_eq
      have hℓR : (ℓ : ℝ) = ((r : ℤ) * (-n) : ℤ) := by
        have hmul : -(ℓ : ℝ) = (n : ℝ) * (r : ℝ) := (div_eq_iff hrpos.ne').mp hargR
        push_cast; linarith
      have hℓZ : ℓ = (r : ℤ) * (-n) := by exact_mod_cast hℓR
      exact hdvd ⟨-n, hℓZ⟩
    have hζr : ζ ^ r = 1 := by
      rw [← hpow r]
      have harg : -(ℓ : ℝ) * (r : ℝ) / (r : ℝ) = ((-ℓ : ℤ) : ℝ) := by
        push_cast; field_simp [hrpos.ne']
      rw [harg, eC_int]
    have hgeom := geom_sum_mul ζ r
    rw [hζr, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

-- Bounds on Fourier coefficients of zM d M
lemma fourierCoeff_zM_bound_all (d M : ℕ) (hd : 1 ≤ d) (hM : 2 ≤ M) (ℓ : ℤ) :
    ‖fourierCoeffOn zero_lt_one (fun t => (zM d M t : ℂ)) ℓ‖ ≤
      (2 / (M : ℝ) ^ d) * Real.log (1 + (M : ℝ) ^ d / 2) := by
  have hMd_pos : (0 : ℝ) < (M : ℝ) ^ d := by positivity
  rw [fourierCoeffOn_zero_one]
  -- Shift integral from [0, 1] to [-1/2, 1/2] using 1-periodicity
  have hper : Function.Periodic (fun t : ℝ => eC (-(ℓ : ℝ) * t) * (zM d M t : ℂ)) 1 := by
    intro t
    dsimp only
    rw [zM_periodic d M t]
    congr 1
    have harg : -(ℓ : ℝ) * (t + 1) = -(ℓ : ℝ) * t + ((-ℓ : ℤ) : ℝ) := by push_cast; ring
    rw [harg, eC_add_int]
  have hshift : (∫ x in (0 : ℝ)..1, eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ) := by
    have h := hper.intervalIntegral_add_eq 0 (-1 / 2)
    have h0 : (0 : ℝ) + 1 = 1 := by norm_num
    have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h0, h1] at h
    exact h
  rw [hshift]
  have hcont_z : Continuous (fun x : ℝ => zM d M x) := continuous_zM d M
  have hcont_f : Continuous (fun x : ℝ => eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)) := by
    have he : Continuous (fun x : ℝ => eC (-(ℓ : ℝ) * x)) := by
      unfold eC
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))
    exact he.mul (Complex.continuous_ofReal.comp hcont_z)
  have hle1 : ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)‖ ≤
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), zM d M x := by
    calc ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)‖
        ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), zM d M x := by
            refine intervalIntegral.integral_congr fun x _ => ?_
            rw [norm_mul, norm_eC, one_mul, Complex.norm_real, Real.norm_of_nonneg (zM_pos d M x).le]
  -- Split [-1/2, 1/2] = [-1/2, 0] + [0, 1/2] and use evenness
  have heval_pos : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), zM d M x =
      (1 / (M : ℝ) ^ d) * Real.log (1 + (M : ℝ) ^ d / 2) := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), zM d M x =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), 1 / (1 + (M : ℝ) ^ d * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      unfold zM
      rw [distInt_eq_abs_on (by linarith [hx.1]) hx.2, abs_of_nonneg hx.1]
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ => Real.log (1 + (M : ℝ) ^ d * t) / (M : ℝ) ^ d)
          (1 / (1 + (M : ℝ) ^ d * x)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      have harg_pos : 0 < 1 + (M : ℝ) ^ d * x := by
        have : 0 ≤ (M : ℝ) ^ d * x := mul_nonneg hMd_pos.le hx.1
        linarith
      have hlin : HasDerivAt (fun t : ℝ => 1 + (M : ℝ) ^ d * t) ((M : ℝ) ^ d) x := by
        simpa using ((hasDerivAt_id x).const_mul ((M : ℝ) ^ d)).const_add 1
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + (M : ℝ) ^ d * t))
          (((M : ℝ) ^ d) / (1 + (M : ℝ) ^ d * x)) x :=
        hlin.log harg_pos.ne'
      have hdiv := hlog.div_const ((M : ℝ) ^ d)
      convert hdiv using 1
      field_simp [hMd_pos.ne', harg_pos.ne']
    have hcont_g : ContinuousOn (fun x : ℝ => 1 / (1 + (M : ℝ) ^ d * x)) (Set.uIcc (0 : ℝ) (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun x hx => ?_
      have hnn : 0 ≤ (M : ℝ) ^ d * x := mul_nonneg hMd_pos.le hx.1
      have hpos : (0 : ℝ) < 1 + (M : ℝ) ^ d * x := by linarith
      exact hpos.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable]
    simp only [mul_zero, add_zero, Real.log_one, zero_div, sub_zero]
    rw [show (M : ℝ) ^ d * (1 / 2 : ℝ) = (M : ℝ) ^ d / 2 by ring]
    ring
  have heval_neg : ∫ x in (-1 / 2 : ℝ)..(0 : ℝ), zM d M x = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), zM d M x := by
    have heven : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) 0, zM d M (-x) = zM d M x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hx
      unfold zM
      rw [distInt_eq_abs_on hx.1 (by linarith [hx.2]),
          distInt_eq_abs_on (by linarith [hx.2]) (by linarith [hx.1]), abs_neg]
    have h2 : ∫ x in (-1 / 2 : ℝ)..(0 : ℝ), zM d M x = ∫ x in (-1 / 2 : ℝ)..(0 : ℝ), zM d M (-x) :=
      intervalIntegral.integral_congr fun x hx => (heven x hx).symm
    have h3 : (∫ x in (-1 / 2 : ℝ)..(0 : ℝ), zM d M (-x)) = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), zM d M x := by
      have hneg := intervalIntegral.integral_comp_neg (f := zM d M) (a := (-1 / 2 : ℝ)) (b := (0 : ℝ))
      have h0 : -(0 : ℝ) = 0 := by norm_num
      have h1 : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [h0, h1] at hneg
      exact hneg
    rw [h2, h3]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_z.intervalIntegrable (μ := volume) (-1 / 2) 0)
    (hcont_z.intervalIntegrable (μ := volume) 0 (1 / 2))).symm
  rw [hsplit, heval_neg, heval_pos] at hle1
  have hsum : (1 / (M : ℝ) ^ d) * Real.log (1 + (M : ℝ) ^ d / 2) +
      (1 / (M : ℝ) ^ d) * Real.log (1 + (M : ℝ) ^ d / 2) =
      (2 / (M : ℝ) ^ d) * Real.log (1 + (M : ℝ) ^ d / 2) := by ring
  linarith

-- 1x IBP bound on fourierCoeffOn of zM for ℓ != 0: ‖c_M(ℓ)‖ <= 2 / |ℓ|
set_option maxHeartbeats 600000 in
lemma fourierCoeff_zM_bound_nonzero (d M : ℕ) (hM : 2 ≤ M) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    ‖fourierCoeffOn zero_lt_one (fun t => (zM d M t : ℂ)) ℓ‖ ≤ 2 / |(ℓ : ℝ)| := by
  have hMd_pos : (0 : ℝ) < (M : ℝ) ^ d := by positivity
  have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ
  have hℓabs : 0 < |(ℓ : ℝ)| := abs_pos.mpr hℓR
  rw [fourierCoeffOn_zero_one]
  have hper : Function.Periodic (fun t : ℝ => eC (-(ℓ : ℝ) * t) * (zM d M t : ℂ)) 1 := by
    intro t
    dsimp only
    rw [zM_periodic d M t]
    congr 1
    have harg : -(ℓ : ℝ) * (t + 1) = -(ℓ : ℝ) * t + ((-ℓ : ℤ) : ℝ) := by push_cast; ring
    rw [harg, eC_add_int]
  have hshift : (∫ x in (0 : ℝ)..1, eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ) := by
    have h := hper.intervalIntegral_add_eq 0 (-1 / 2)
    have h0 : (0 : ℝ) + 1 = 1 := by norm_num
    have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h0, h1] at h
    exact h
  rw [hshift]
  have hcont_f : Continuous (fun x : ℝ => eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)) := by
    have he : Continuous (fun x : ℝ => eC (-(ℓ : ℝ) * x)) := by
      unfold eC
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))
    exact he.mul (Complex.continuous_ofReal.comp (continuous_zM d M))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_f.intervalIntegrable (-1 / 2) 0) (hcont_f.intervalIntegrable 0 (1 / 2))]
  -- Bound integral on [0, 1/2] for any nonzero integer k
  have hhalf : ∀ k : ℤ, k ≠ 0 →
      ‖∫ x in (0 : ℝ)..(1 / 2 : ℝ), eC (-(k : ℝ) * x) * (zM d M x : ℂ)‖ ≤ 1 / |(k : ℝ)| := by
    intro k hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hkabs : 0 < |(k : ℝ)| := abs_pos.mpr hkR
    let c : ℂ := (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (-(k : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hkR))
    have hnorm_c : ‖c‖ = 2 * Real.pi * |(k : ℝ)| := by
      dsimp [c]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          norm_neg, Complex.norm_intCast]
    let u : ℝ → ℂ := fun x => ((1 / (1 + (M : ℝ) ^ d * x) : ℝ) : ℂ)
    let u' : ℝ → ℂ := fun x => ((-(M : ℝ) ^ d / (1 + (M : ℝ) ^ d * x) ^ 2 : ℝ) : ℂ)
    let v : ℝ → ℂ := fun x => eC (-(k : ℝ) * x) / c
    let v' : ℝ → ℂ := fun x => eC (-(k : ℝ) * x)
    have hpos_den : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < 1 + (M : ℝ) ^ d * x := fun x hx => by
      have : 0 ≤ (M : ℝ) ^ d * x := mul_nonneg hMd_pos.le hx.1
      linarith
    have hu_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt u (u' x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      have hden := (hpos_den x hx).ne'
      have hlin : HasDerivAt (fun t : ℝ => 1 + (M : ℝ) ^ d * t) ((M : ℝ) ^ d) x := by
        simpa using ((hasDerivAt_id x).const_mul ((M : ℝ) ^ d)).const_add 1
      have hinv := (hasDerivAt_const x (1 : ℝ)).div hlin hden
      have hdR : HasDerivAt (fun t : ℝ => 1 / (1 + (M : ℝ) ^ d * t))
          (-(M : ℝ) ^ d / (1 + (M : ℝ) ^ d * x) ^ 2) x := by
        convert hinv using 1; ring
      exact hdR.ofReal_comp
    have hv_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt v (v' x) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => -(k : ℝ) * t) (-(k : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (-(k : ℝ))
      have h1 := (hasDerivAt_eC_comp hlin).div_const c
      convert h1 using 1
      dsimp [v', c]
      have hc' : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (-(k : ℝ) : ℂ) ≠ 0 := hc_ne
      field_simp [hc']
      push_cast; ring
    have hu'_cont : ContinuousOn u' (Set.uIcc (0 : ℝ) (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 : ContinuousOn (fun x : ℝ => -(M : ℝ) ^ d / (1 + (M : ℝ) ^ d * x) ^ 2) (Set.Icc 0 (1 / 2)) :=
        continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
          fun x hx => pow_ne_zero 2 (hpos_den x hx).ne'
      exact Complex.continuous_ofReal.comp_continuousOn h1
    have hv'_cont : ContinuousOn v' (Set.uIcc (0 : ℝ) (1 / 2)) := by
      have h : Continuous v' := by
        dsimp [v']; unfold eC
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))
      exact h.continuousOn
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
      hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
    have hlhs : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), eC (-(k : ℝ) * x) * (zM d M x : ℂ)) =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), u x * v' x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      dsimp [u, v']; unfold zM
      rw [distInt_eq_abs_on (by linarith [hx.1]) hx.2, abs_of_nonneg hx.1, mul_comm]
    rw [hlhs, hibp]
    have hbd1 : ‖u (1 / 2) * v (1 / 2)‖ ≤ 1 / (2 * Real.pi * |(k : ℝ)|) := by
      dsimp [u, v]
      rw [norm_mul, norm_div, norm_eC, hnorm_c, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hle : 1 / (1 + (M : ℝ) ^ d * (1 / 2 : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ (M : ℝ) ^ d * (1 / 2) by positivity]
      calc 1 / (1 + (M : ℝ) ^ d * (1 / 2 : ℝ)) * (1 / (2 * Real.pi * |(k : ℝ)|))
          ≤ 1 * (1 / (2 * Real.pi * |(k : ℝ)|)) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 / (2 * Real.pi * |(k : ℝ)|) := one_mul _
    have hbd0 : ‖u 0 * v 0‖ ≤ 1 / (2 * Real.pi * |(k : ℝ)|) := by
      dsimp [u, v]
      rw [norm_mul, norm_div, norm_eC, hnorm_c, mul_zero, add_zero, div_one,
          Complex.norm_real, norm_one, one_mul]
    have hint_le : ‖∫ x in (0 : ℝ)..(1 / 2 : ℝ), u' x * v x‖ ≤ 1 / (2 * Real.pi * |(k : ℝ)|) := by
      have h1 : ‖∫ x in (0 : ℝ)..(1 / 2 : ℝ), u' x * v x‖ ≤
          ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ‖u' x * v x‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      have h2 : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ‖u' x * v x‖ =
          (1 / (2 * Real.pi * |(k : ℝ)|)) *
            ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (M : ℝ) ^ d / (1 + (M : ℝ) ^ d * x) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
        dsimp [u', v]
        rw [norm_mul, norm_div, norm_eC, hnorm_c, Complex.norm_real, Real.norm_eq_abs,
            abs_div, abs_neg, abs_of_pos hMd_pos, abs_of_pos (sq_pos_of_pos (hpos_den x hx))]
        ring
      have hftc : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (M : ℝ) ^ d / (1 + (M : ℝ) ^ d * x) ^ 2 ≤ 1 := by
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
            HasDerivAt (fun t : ℝ => -(1 / (1 + (M : ℝ) ^ d * t)))
              ((M : ℝ) ^ d / (1 + (M : ℝ) ^ d * x) ^ 2) x := by
          intro x hx
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
          have hlin : HasDerivAt (fun t : ℝ => 1 + (M : ℝ) ^ d * t) ((M : ℝ) ^ d) x := by
            simpa using ((hasDerivAt_id x).const_mul ((M : ℝ) ^ d)).const_add 1
          have hinv := ((hasDerivAt_const x (1 : ℝ)).div hlin (hpos_den x hx).ne').neg
          convert hinv using 1; ring
        have hcont : ContinuousOn (fun x : ℝ => (M : ℝ) ^ d / (1 + (M : ℝ) ^ d * x) ^ 2) (Set.uIcc (0 : ℝ) (1 / 2)) := by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
            fun x hx => pow_ne_zero 2 (hpos_den x hx).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
        simp only [mul_zero, add_zero, div_one, sub_neg_eq_add]
        have : (0 : ℝ) ≤ 1 / (1 + (M : ℝ) ^ d * (1 / 2 : ℝ)) := by positivity
        linarith
      calc ‖∫ x in (0 : ℝ)..(1 / 2 : ℝ), u' x * v x‖
          ≤ (1 / (2 * Real.pi * |(k : ℝ)|)) *
              ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (M : ℝ) ^ d / (1 + (M : ℝ) ^ d * x) ^ 2 := by rw [← h2]; exact h1
        _ ≤ (1 / (2 * Real.pi * |(k : ℝ)|)) * 1 := mul_le_mul_of_nonneg_left hftc (by positivity)
        _ = 1 / (2 * Real.pi * |(k : ℝ)|) := mul_one _
    have htot : ‖u (1 / 2) * v (1 / 2) - u 0 * v 0 - ∫ x in (0 : ℝ)..(1 / 2 : ℝ), u' x * v x‖ ≤
        3 / (2 * Real.pi * |(k : ℝ)|) := by
      calc ‖u (1 / 2) * v (1 / 2) - u 0 * v 0 - ∫ x in (0 : ℝ)..(1 / 2 : ℝ), u' x * v x‖
          ≤ ‖u (1 / 2) * v (1 / 2) - u 0 * v 0‖ + ‖∫ x in (0 : ℝ)..(1 / 2 : ℝ), u' x * v x‖ := norm_sub_le _ _
        _ ≤ (‖u (1 / 2) * v (1 / 2)‖ + ‖u 0 * v 0‖) + ‖∫ x in (0 : ℝ)..(1 / 2 : ℝ), u' x * v x‖ := by
              exact add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (1 / (2 * Real.pi * |(k : ℝ)|) + 1 / (2 * Real.pi * |(k : ℝ)|)) + 1 / (2 * Real.pi * |(k : ℝ)|) := by
              exact add_le_add (add_le_add hbd1 hbd0) hint_le
        _ = 3 / (2 * Real.pi * |(k : ℝ)|) := by ring
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h3 : 3 / (2 * Real.pi * |(k : ℝ)|) ≤ 1 / |(k : ℝ)| := by
      rw [div_le_div_iff₀ (by positivity) hkabs]
      nlinarith
    exact le_trans htot h3
  have hneg_part : ‖∫ x in (-1 / 2 : ℝ)..(0 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)‖ ≤ 1 / |(ℓ : ℝ)| := by
    have h1 := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => eC (-((-ℓ : ℤ) : ℝ) * x) * (zM d M x : ℂ)) (a := (-1 / 2 : ℝ)) (b := (0 : ℝ))
    have h0 : -(0 : ℝ) = 0 := by norm_num
    have h2 : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h0, h2] at h1
    have hcongr : (∫ x in (-1 / 2 : ℝ)..(0 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)) =
        ∫ x in (-1 / 2 : ℝ)..(0 : ℝ), eC (-((-ℓ : ℤ) : ℝ) * (-x)) * (zM d M (-x) : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hx
      congr 1
      · congr 1; push_cast; ring
      · congr 1; unfold zM
        rw [distInt_eq_abs_on hx.1 (by linarith [hx.2]),
            distInt_eq_abs_on (by linarith [hx.2]) (by linarith [hx.1]), abs_neg]
    rw [hcongr, h1]
    have hbound := hhalf (-ℓ) (neg_ne_zero.mpr hℓ)
    simpa [Int.cast_neg, abs_neg] using hbound
  have hpos_part := hhalf ℓ hℓ
  calc ‖(∫ x in (-1 / 2 : ℝ)..(0 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)) +
          ∫ x in (0 : ℝ)..(1 / 2 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)‖
      ≤ ‖∫ x in (-1 / 2 : ℝ)..(0 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)‖ +
        ‖∫ x in (0 : ℝ)..(1 / 2 : ℝ), eC (-(ℓ : ℝ) * x) * (zM d M x : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 / |(ℓ : ℝ)| + 1 / |(ℓ : ℝ)| := add_le_add hneg_part hpos_part
    _ = 2 / |(ℓ : ℝ)| := by ring

-- Elementary log <= C * x^δ bound
lemma log_le_rpow_const {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    Real.log x ≤ (1 / δ) * x ^ δ := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)
  rw [Real.log_rpow hxpos] at h1
  have h2 : δ * Real.log x ≤ x ^ δ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ.le)
  have h4 : δ⁻¹ * (δ * Real.log x) = Real.log x := by field_simp [hδ.ne']
  rw [h4, ← one_div] at h3
  exact h3

-- Uniform Fourier coefficient bounds on majV P M
lemma fourierCoeff_majV_bounds (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      ‖fourierCoeffOn zero_lt_one (fun t => (majV P M t : ℂ)) 0‖ ≤
        C * (M : ℝ) ^ (1 - (P.natDegree : ℝ) + θ) ∧
      ∀ ℓ : ℤ, ℓ ≠ 0 →
        ‖fourierCoeffOn zero_lt_one (fun t => (majV P M t : ℂ)) ℓ‖ ≤
          C * (M : ℝ) ^ (-(P.natDegree : ℝ) + θ) := by
  set d := P.natDegree
  have hL0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero_of_deg_ge hP
  have hLpos : 0 < P.leadingCoeff.natAbs := Int.natAbs_pos.mpr hL0
  let Lnat := P.leadingCoeff.natAbs
  have hθ2 : 0 < θ / (2 * ((d : ℝ) + 2)) := by positivity
  obtain ⟨Kdiv, hKdiv_pos, hDiv⟩ := card_divisors_le_rpow hθ2
  let C0 : ℝ := 4 * (2 / (θ / (2 * (d : ℝ))))
  let Ctot : ℝ := max (C0 * (Lnat : ℝ)) (max (Kdiv * C0) (2 * (Lnat : ℝ)))
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  have hCtot_pos : 0 < Ctot := by
    dsimp [Ctot]
    have : 0 < 2 * (Lnat : ℝ) := by positivity
    exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Ctot, hCtot_pos, fun M hM => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  -- Express fourierCoeffOn of majV as a sum over r | ℓ times c_M(ℓ)
  have hV_coeff : ∀ ℓ : ℤ,
      fourierCoeffOn zero_lt_one (fun t => (majV P M t : ℂ)) ℓ =
        (((Finset.Icc 1 (Lnat * M)).filter (fun r : ℕ => (r : ℤ) ∣ ℓ)).card : ℂ) *
          fourierCoeffOn zero_lt_one (fun t => (zM d M t : ℂ)) ℓ := by
    intro ℓ
    rw [fourierCoeffOn_zero_one]
    have hfun : (fun x : ℝ => eC (-(ℓ : ℝ) * x) * (majV P M x : ℂ)) =
        fun x : ℝ => ∑ r ∈ Finset.Icc 1 (Lnat * M),
          ((1 / (r : ℝ) : ℝ) : ℂ) *
            ∑ a ∈ Finset.range r, eC (-(ℓ : ℝ) * x) * (zM d M (x - (a : ℝ) / (r : ℝ)) : ℂ) := by
      ext x
      unfold majV
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, mul_comm (eC (-(ℓ : ℝ) * x)), mul_assoc, Finset.mul_sum]
    rw [hfun, intervalInt_finset_sum]
    swap
    · intro r _
      have hcont : Continuous (fun x : ℝ => ((1 / (r : ℝ) : ℝ) : ℂ) *
          ∑ a ∈ Finset.range r, eC (-(ℓ : ℝ) * x) * (zM d M (x - (a : ℝ) / (r : ℝ)) : ℂ)) := by
        refine continuous_const.mul (cont_finset_sum _ fun a _ => ?_)
        have he : Continuous (fun x : ℝ => eC (-(ℓ : ℝ) * x)) := by
          unfold eC
          exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))
        exact he.mul (Complex.continuous_ofReal.comp ((continuous_zM d M).comp (continuous_id.sub continuous_const)))
      exact hcont.intervalIntegrable 0 1
    have hinner : ∀ r ∈ Finset.Icc 1 (Lnat * M),
        (∫ x in (0 : ℝ)..1, ((1 / (r : ℝ) : ℝ) : ℂ) *
            ∑ a ∈ Finset.range r, eC (-(ℓ : ℝ) * x) * (zM d M (x - (a : ℝ) / (r : ℝ)) : ℂ)) =
        (if (r : ℤ) ∣ ℓ then (1 : ℂ) else 0) * fourierCoeffOn zero_lt_one (fun t => (zM d M t : ℂ)) ℓ := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      rw [intervalIntegral.integral_const_mul, intervalInt_finset_sum]
      swap
      · intro a _
        have he : Continuous (fun x : ℝ => eC (-(ℓ : ℝ) * x)) := by
          unfold eC
          exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))
        exact (he.mul (Complex.continuous_ofReal.comp
          ((continuous_zM d M).comp (continuous_id.sub continuous_const)))).intervalIntegrable 0 1
      have hshift_a : ∀ a ∈ Finset.range r,
          (∫ x in (0 : ℝ)..1, eC (-(ℓ : ℝ) * x) * (zM d M (x - (a : ℝ) / (r : ℝ)) : ℂ)) =
          eC (-(ℓ : ℝ) * (a : ℝ) / (r : ℝ)) * fourierCoeffOn zero_lt_one (fun t => (zM d M t : ℂ)) ℓ := by
        intro a _
        rw [fourierCoeffOn_zero_one]
        have hcomp := intervalIntegral.integral_comp_sub_right
          (f := fun y : ℝ => eC (-(ℓ : ℝ) * (y + (a : ℝ) / (r : ℝ))) * (zM d M y : ℂ))
          (a := (0 : ℝ)) (b := (1 : ℝ)) ((a : ℝ) / (r : ℝ))
        have hrewrite : (∫ x in (0 : ℝ)..1, eC (-(ℓ : ℝ) * x) * (zM d M (x - (a : ℝ) / (r : ℝ)) : ℂ)) =
            ∫ y in (0 - (a : ℝ) / (r : ℝ))..(1 - (a : ℝ) / (r : ℝ)),
              eC (-(ℓ : ℝ) * (y + (a : ℝ) / (r : ℝ))) * (zM d M y : ℂ) := by
          rw [← hcomp]
          refine intervalIntegral.integral_congr fun x _ => by ring_nf
        rw [hrewrite]
        have hper : Function.Periodic (fun y : ℝ => eC (-(ℓ : ℝ) * (y + (a : ℝ) / (r : ℝ))) * (zM d M y : ℂ)) 1 := by
          intro y
          dsimp only
          rw [zM_periodic d M y]
          congr 1
          have harg : -(ℓ : ℝ) * (y + 1 + (a : ℝ) / (r : ℝ)) =
              -(ℓ : ℝ) * (y + (a : ℝ) / (r : ℝ)) + ((-ℓ : ℤ) : ℝ) := by push_cast; ring
          rw [harg, eC_add_int]
        have hper_eq := hper.intervalIntegral_add_eq (0 - (a : ℝ) / (r : ℝ)) 0
        have hbd1 : 0 - (a : ℝ) / (r : ℝ) + 1 = 1 - (a : ℝ) / (r : ℝ) := by ring
        rw [hbd1, zero_add] at hper_eq
        rw [hper_eq, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        rw [← mul_assoc, ← eC_add]; congr 2; ring
      rw [Finset.sum_congr rfl hshift_a, ← Finset.sum_mul, sum_range_eC_div_eq r hr1 ℓ]
      split_ifs
      · rw [← mul_assoc]; push_cast; field_simp [hrC]
      · simp
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Bound on ‖c_M(ℓ)‖ <= C0 * M^(-d + θ/2) for all ℓ
  have hcM_all : ∀ ℓ : ℤ,
      ‖fourierCoeffOn zero_lt_one (fun t => (zM d M t : ℂ)) ℓ‖ ≤
        C0 * (M : ℝ) ^ (-(d : ℝ) + θ / 2) := by
    intro ℓ
    have h1 := fourierCoeff_zM_bound_all d M (by omega) hM ℓ
    have hMd_ge2 : (2 : ℝ) ≤ (M : ℝ) ^ d := by
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      calc (2 : ℝ) ≤ (M : ℝ) := hM2
        _ = (M : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (M : ℝ) ^ d := pow_le_pow_right₀ hM1 (by omega)
    have hbase_ge1 : (1 : ℝ) ≤ 1 + (M : ℝ) ^ d / 2 := by linarith
    have hbase_le : 1 + (M : ℝ) ^ d / 2 ≤ (M : ℝ) ^ d := by linarith
    have hlog_le : Real.log (1 + (M : ℝ) ^ d / 2) ≤ (1 / (θ / (2 * (d : ℝ)))) * (M : ℝ) ^ (θ / 2) := by
      have hlog1 : Real.log (1 + (M : ℝ) ^ d / 2) ≤ Real.log ((M : ℝ) ^ d) :=
        Real.log_le_log (by linarith) hbase_le
      have hlog2 := log_le_rpow_const (δ := θ / (2 * (d : ℝ))) (by positivity) (by linarith : (1 : ℝ) ≤ (M : ℝ) ^ d)
      have hM_exp : ((M : ℝ) ^ d) ^ (θ / (2 * (d : ℝ))) = (M : ℝ) ^ (θ / 2) := by
        rw [← Real.rpow_natCast (M : ℝ) d, ← Real.rpow_mul hMpos.le]
        congr 1
        have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        field_simp [hdne]
      rw [hM_exp] at hlog2
      exact le_trans hlog1 hlog2
    have hMd_inv : (2 / (M : ℝ) ^ d) * (M : ℝ) ^ (θ / 2) = 2 * (M : ℝ) ^ (-(d : ℝ) + θ / 2) := by
      rw [Real.rpow_add hMpos, Real.rpow_neg hMpos.le, Real.rpow_natCast]
      ring
    calc ‖fourierCoeffOn zero_lt_one (fun t => (zM d M t : ℂ)) ℓ‖
        ≤ (2 / (M : ℝ) ^ d) * Real.log (1 + (M : ℝ) ^ d / 2) := h1
      _ ≤ (2 / (M : ℝ) ^ d) * ((1 / (θ / (2 * (d : ℝ)))) * (M : ℝ) ^ (θ / 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (1 / (θ / (2 * (d : ℝ)))) * ((2 / (M : ℝ) ^ d) * (M : ℝ) ^ (θ / 2)) := by ring
      _ = (2 * (1 / (θ / (2 * (d : ℝ))))) * (M : ℝ) ^ (-(d : ℝ) + θ / 2) := by rw [hMd_inv]; ring
      _ ≤ C0 * (M : ℝ) ^ (-(d : ℝ) + θ / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [C0]
            have hpos : (0 : ℝ) < 1 / (θ / (2 * (d : ℝ))) := by positivity
            have h2eq : 4 * (2 / (θ / (2 * (d : ℝ)))) = 8 * (1 / (θ / (2 * (d : ℝ)))) := by ring
            linarith
  constructor
  · -- ℓ = 0 case
    rw [hV_coeff 0, norm_mul, Complex.norm_natCast]
    have hcard_le : ((Finset.Icc 1 (Lnat * M)).filter (fun r : ℕ => (r : ℤ) ∣ 0)).card ≤ Lnat * M := by
      calc _ ≤ (Finset.Icc 1 (Lnat * M)).card := Finset.card_filter_le _ _
        _ = Lnat * M := by simp [Nat.card_Icc]
    have hcardR : (((Finset.Icc 1 (Lnat * M)).filter (fun r : ℕ => (r : ℤ) ∣ 0)).card : ℝ) ≤
        (Lnat : ℝ) * (M : ℝ) := by exact_mod_cast hcard_le
    have hM_mul : (M : ℝ) * (M : ℝ) ^ (-(d : ℝ) + θ / 2) ≤ (M : ℝ) ^ (1 - (d : ℝ) + θ) := by
      have heq : (M : ℝ) * (M : ℝ) ^ (-(d : ℝ) + θ / 2) = (M : ℝ) ^ (1 - (d : ℝ) + θ / 2) := by
        calc (M : ℝ) * (M : ℝ) ^ (-(d : ℝ) + θ / 2)
            = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(d : ℝ) + θ / 2) := by rw [Real.rpow_one]
          _ = (M : ℝ) ^ ((1 : ℝ) + (-(d : ℝ) + θ / 2)) := (Real.rpow_add hMpos _ _).symm
          _ = (M : ℝ) ^ (1 - (d : ℝ) + θ / 2) := by congr 1; ring
      exact le_trans heq.le (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith))
    have hC_le : C0 * (Lnat : ℝ) ≤ Ctot := le_max_left _ _
    calc (((Finset.Icc 1 (Lnat * M)).filter (fun r : ℕ => (r : ℤ) ∣ 0)).card : ℝ) *
          ‖fourierCoeffOn zero_lt_one (fun t => (zM d M t : ℂ)) 0‖
        ≤ ((Lnat : ℝ) * (M : ℝ)) * (C0 * (M : ℝ) ^ (-(d : ℝ) + θ / 2)) :=
            mul_le_mul hcardR (hcM_all 0) (norm_nonneg _) (by positivity)
      _ = (C0 * (Lnat : ℝ)) * ((M : ℝ) * (M : ℝ) ^ (-(d : ℝ) + θ / 2)) := by ring
      _ ≤ Ctot * (M : ℝ) ^ (1 - (d : ℝ) + θ) :=
            mul_le_mul hC_le hM_mul (by positivity) hCtot_pos.le
  · -- ℓ ≠ 0 case
    intro ℓ hℓ
    rw [hV_coeff ℓ, norm_mul, Complex.norm_natCast]
    by_cases hsmall : ℓ.natAbs ≤ M ^ (d + 2)
    · -- Divisor bound
      have hℓpos : 1 ≤ ℓ.natAbs := Int.natAbs_pos.mpr hℓ
      have hsub : (Finset.Icc 1 (Lnat * M)).filter (fun r : ℕ => (r : ℤ) ∣ ℓ) ⊆ Nat.divisors ℓ.natAbs := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr
        rw [Nat.mem_divisors]
        refine ⟨?_, by omega⟩
        exact Int.natCast_dvd.mp hr.2
      have hcard_le : (((Finset.Icc 1 (Lnat * M)).filter (fun r : ℕ => (r : ℤ) ∣ ℓ)).card : ℝ) ≤
          Kdiv * (M : ℝ) ^ (θ / 2) := by
        have h1 : (((Finset.Icc 1 (Lnat * M)).filter (fun r : ℕ => (r : ℤ) ∣ ℓ)).card : ℝ) ≤
            ((Nat.divisors ℓ.natAbs).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        have h2 := hDiv ℓ.natAbs hℓpos
        have h3 : (ℓ.natAbs : ℝ) ^ (θ / (2 * ((d : ℝ) + 2))) ≤ (M : ℝ) ^ (θ / 2) := by
          have hℓ_le : (ℓ.natAbs : ℝ) ≤ (M : ℝ) ^ (d + 2) := by exact_mod_cast hsmall
          calc (ℓ.natAbs : ℝ) ^ (θ / (2 * ((d : ℝ) + 2)))
              ≤ ((M : ℝ) ^ (d + 2)) ^ (θ / (2 * ((d : ℝ) + 2))) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hℓ_le hθ2.le
            _ = (M : ℝ) ^ (θ / 2) := by
                  rw [← Real.rpow_natCast (M : ℝ) (d + 2), ← Real.rpow_mul hMpos.le]
                  congr 1; push_cast
                  have hne : ((d : ℝ) + 2) ≠ 0 := by positivity
                  field_simp [hne]
        exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 hKdiv_pos.le))
      have hC_le : Kdiv * C0 ≤ Ctot := le_trans (le_max_left _ _) (le_max_right _ _)
      have hM_mul : (M : ℝ) ^ (θ / 2) * (M : ℝ) ^ (-(d : ℝ) + θ / 2) = (M : ℝ) ^ (-(d : ℝ) + θ) := by
        rw [← Real.rpow_add hMpos]; congr 1; ring
      calc _ ≤ (Kdiv * (M : ℝ) ^ (θ / 2)) * (C0 * (M : ℝ) ^ (-(d : ℝ) + θ / 2)) :=
            mul_le_mul hcard_le (hcM_all ℓ) (norm_nonneg _) (by positivity)
        _ = (Kdiv * C0) * ((M : ℝ) ^ (θ / 2) * (M : ℝ) ^ (-(d : ℝ) + θ / 2)) := by ring
        _ = (Kdiv * C0) * (M : ℝ) ^ (-(d : ℝ) + θ) := by rw [hM_mul]
        _ ≤ Ctot * (M : ℝ) ^ (-(d : ℝ) + θ) := mul_le_mul_of_nonneg_right hC_le (by positivity)
    · -- Large |ℓ| > M^(d+2): use 1x IBP bound 2 / |ℓ|
      have hcard_le : ((Finset.Icc 1 (Lnat * M)).filter (fun r : ℕ => (r : ℤ) ∣ ℓ)).card ≤ Lnat * M := by
        calc _ ≤ (Finset.Icc 1 (Lnat * M)).card := Finset.card_filter_le _ _
          _ = Lnat * M := by simp [Nat.card_Icc]
      have hcardR : (((Finset.Icc 1 (Lnat * M)).filter (fun r : ℕ => (r : ℤ) ∣ ℓ)).card : ℝ) ≤
          (Lnat : ℝ) * (M : ℝ) := by exact_mod_cast hcard_le
      have hℓ_gt : (M : ℝ) ^ (d + 2) ≤ |(ℓ : ℝ)| := by
        have hgt : M ^ (d + 2) ≤ ℓ.natAbs := le_of_not_ge hsmall
        have hcast : |(ℓ : ℝ)| = (ℓ.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [hcast]; exact_mod_cast hgt
      have hibp := fourierCoeff_zM_bound_nonzero d M hM hℓ
      have h2_le : 2 / |(ℓ : ℝ)| ≤ 2 / (M : ℝ) ^ (d + 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hℓ_gt
      have hM_mul : (M : ℝ) * (2 / (M : ℝ) ^ (d + 2)) ≤ 2 * (M : ℝ) ^ (-(d : ℝ) + θ) := by
        have hpow : (M : ℝ) ^ (d + 2) = (M : ℝ) * ((M : ℝ) * (M : ℝ) ^ d) := by
          rw [pow_succ, pow_succ]; ring
        have h1 : (M : ℝ) * (2 / (M : ℝ) ^ (d + 2)) = 2 / ((M : ℝ) * (M : ℝ) ^ d) := by
          rw [hpow]; field_simp [hMpos.ne', (show (M : ℝ) ^ d ≠ 0 by positivity)]
        have h2 : 2 / ((M : ℝ) * (M : ℝ) ^ d) ≤ 2 / (M : ℝ) ^ d := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact le_mul_of_one_le_left (by positivity) hM1
        have h3 : 2 / (M : ℝ) ^ d = 2 * (M : ℝ) ^ (-(d : ℝ)) := by
          rw [Real.rpow_neg hMpos.le, Real.rpow_natCast, div_eq_mul_inv]
        have h4 : (M : ℝ) ^ (-(d : ℝ)) ≤ (M : ℝ) ^ (-(d : ℝ) + θ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
        calc (M : ℝ) * (2 / (M : ℝ) ^ (d + 2)) ≤ 2 * (M : ℝ) ^ (-(d : ℝ)) := by linarith
          _ ≤ 2 * (M : ℝ) ^ (-(d : ℝ) + θ) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      have hC_le : 2 * (Lnat : ℝ) ≤ Ctot := le_trans (le_max_right _ _) (le_max_right _ _)
      calc _ ≤ ((Lnat : ℝ) * (M : ℝ)) * (2 / (M : ℝ) ^ (d + 2)) :=
            mul_le_mul hcardR (le_trans hibp h2_le) (norm_nonneg _) (by positivity)
        _ = (Lnat : ℝ) * ((M : ℝ) * (2 / (M : ℝ) ^ (d + 2))) := by ring
        _ ≤ (Lnat : ℝ) * (2 * (M : ℝ) ^ (-(d : ℝ) + θ)) := mul_le_mul_of_nonneg_left hM_mul (by positivity)
        _ = (2 * (Lnat : ℝ)) * (M : ℝ) ^ (-(d : ℝ) + θ) := by ring
        _ ≤ Ctot * (M : ℝ) ^ (-(d : ℝ) + θ) := mul_le_mul_of_nonneg_right hC_le (by positivity)

-- 1-periodic map from R onto (0, 1]
noncomputable def fract1 (t : ℝ) : ℝ :=
  if Int.fract t = 0 then 1 else Int.fract t

lemma fract1_periodic : Function.Periodic fract1 1 := by
  intro t
  unfold fract1
  rw [Int.fract_add_one]

lemma fract1_eq_on_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : fract1 t = t := by
  unfold fract1
  by_cases ht1 : t = 1
  · subst ht1; simp
  · have hlt : t < 1 := lt_of_le_of_ne ht.2 ht1
    have hf : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, hlt⟩
    rw [hf, if_neg ht.1.ne']

lemma measurable_fract_real : Measurable (Int.fract : ℝ → ℝ) := by
  have heq : (Int.fract : ℝ → ℝ) = fun x => x - ((Int.floor x : ℤ) : ℝ) := by
    ext x; rfl
  rw [heq]
  exact measurable_id.sub ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp Int.floor_mono.measurable)

lemma measurable_fract1 : Measurable fract1 := by
  unfold fract1
  exact Measurable.ite (measurableSet_eq_fun measurable_fract_real measurable_const) measurable_const measurable_fract_real

-- Double integral bound for majV on E x E via Fubini and L2 Parseval
open Classical in
set_option maxHeartbeats 800000 in
lemma double_integral_majV_bound (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ E : Set ℝ, MeasurableSet E →
      let μI := volume.restrict (Set.Ioc (0 : ℝ) 1)
      let chi : ℝ → ℝ := fun t => if fract1 t ∈ E ∩ Set.Ioc (0 : ℝ) 1 then 1 else 0
      ∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * majV P M (t - u) ≤
        C * ((M : ℝ) ^ (1 - (P.natDegree : ℝ) + θ) * (μI.real E) ^ 2 +
             (M : ℝ) ^ (-(P.natDegree : ℝ) + θ) * μI.real E) := by
  obtain ⟨CV, hCV_pos, hV_bd⟩ := fourierCoeff_majV_bounds P hP hθ
  refine ⟨CV, hCV_pos, fun M hM E hE => ?_⟩
  dsimp only
  set μI := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μI := by
    refine ⟨?_⟩
    simp [μI, Real.volume_Ioc]
  let E0 : Set ℝ := E ∩ Set.Ioc (0 : ℝ) 1
  have hE0 : MeasurableSet E0 := hE.inter measurableSet_Ioc
  let chi : ℝ → ℝ := fun t => if fract1 t ∈ E0 then 1 else 0
  have hchi_meas : Measurable chi :=
    Measurable.ite (measurable_fract1 hE0) measurable_const measurable_const
  have hchi_per : Function.Periodic chi 1 := fun t => by dsimp [chi]; rw [fract1_periodic]
  have hchi_01 : ∀ t, 0 ≤ chi t ∧ chi t ≤ 1 := fun t => by dsimp [chi]; split_ifs <;> norm_num
  have hchi_Ioc : ∀ t ∈ Set.Ioc (0 : ℝ) 1, chi t = (E.indicator (fun _ => (1 : ℝ)) t) := by
    intro t ht
    dsimp [chi, E0]
    rw [fract1_eq_on_Ioc ht, Set.indicator]
    by_cases htE : t ∈ E
    · simp [htE, ht]
    · simp [htE]
  -- Convolution g(x) = ∫ u in (0, 1], chi(u + x) * chi(u)
  let g : ℝ → ℝ := fun x => ∫ u in Set.Ioc (0 : ℝ) 1, chi (u + x) * chi u
  have hg_01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x
    have hint : Integrable (fun u => chi (u + x) * chi u) μI := by
      refine Integrable.of_bound
        ((hchi_meas.comp (measurable_id.add measurable_const)).mul hchi_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1)]
      exact mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
    constructor
    · exact integral_nonneg fun u => mul_nonneg (hchi_01 _).1 (hchi_01 _).1
    · calc ∫ u in Set.Ioc (0 : ℝ) 1, chi (u + x) * chi u
          ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) :=
              integral_mono hint (integrable_const 1) fun u => mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
        _ = 1 := by simp [Measure.real, Real.volume_Ioc]
  have hV_bd_sup : ∃ B : ℝ, ∀ t : ℝ, ‖majV P M t‖ ≤ B := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
    obtain ⟨t0, _, ht0⟩ := hcomp.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num))
      (continuous_majV P M).continuousOn
    refine ⟨majV P M t0, fun t => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (majV_nonneg P M t)]
    have hper_int : ∀ k : ℤ, majV P M (t + (k : ℝ)) = majV P M t := fun k => by
      simpa using (majV_periodic P M).int_mul k t
    have hfract_eq : majV P M t = majV P M (Int.fract t) := by
      have h1 : t = Int.fract t + (Int.floor t : ℝ) := by unfold Int.fract; ring
      conv_lhs => rw [h1]
      simpa using (majV_periodic P M).int_mul (Int.floor t) (Int.fract t)
    rw [hfract_eq]
    exact ht0 ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  obtain ⟨BV, hBV⟩ := hV_bd_sup
  -- Step 1: Rewrite double integral as ∫ x in 0..1, majV P M x * g x
  have hconv : (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * majV P M (t - u)) =
      ∫ x in (0 : ℝ)..1, majV P M x * g x := by
    have hint_prod1 : Integrable (fun z : ℝ × ℝ => chi z.1 * chi z.2 * majV P M (z.1 - z.2)) (μI.prod μI) := by
      have hmeas : Measurable (fun z : ℝ × ℝ => chi z.1 * chi z.2 * majV P M (z.1 - z.2)) :=
        ((hchi_meas.comp measurable_fst).mul (hchi_meas.comp measurable_snd)).mul
          ((continuous_majV P M).measurable.comp (measurable_fst.sub measurable_snd))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (max BV 0) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hchi_01 _).1, abs_of_nonneg (hchi_01 _).1]
      have h1 : chi z.1 * chi z.2 ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
      have h2 : |majV P M (z.1 - z.2)| ≤ max BV 0 := le_trans (by simpa [Real.norm_eq_abs] using hBV _) (le_max_left _ _)
      calc chi z.1 * chi z.2 * |majV P M (z.1 - z.2)|
          ≤ 1 * max BV 0 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = max BV 0 := one_mul _
    rw [integral_integral_swap hint_prod1]
    have hshift_u : ∀ u : ℝ,
        (∫ t in Set.Ioc (0 : ℝ) 1, chi t * chi u * majV P M (t - u)) =
        ∫ x in Set.Ioc (0 : ℝ) 1, chi (u + x) * chi u * majV P M x := by
      intro u
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hper : Function.Periodic (fun t : ℝ => chi t * chi u * majV P M (t - u)) 1 := by
        intro t
        dsimp only
        have hsub : t + 1 - u = (t - u) + 1 := by ring
        rw [hchi_per t, hsub, majV_periodic P M]
      have h1 := hper.intervalIntegral_add_eq 0 u
      rw [zero_add] at h1
      rw [h1]
      have hcomp := intervalIntegral.integral_comp_add_right
        (f := fun t : ℝ => chi t * chi u * majV P M (t - u)) (a := (0 : ℝ)) (b := (1 : ℝ)) u
      rw [zero_add, add_comm (1 : ℝ) u] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [add_comm x u, add_sub_cancel_left]
    simp_rw [hshift_u]
    have hint_prod2 : Integrable (fun z : ℝ × ℝ => chi (z.1 + z.2) * chi z.1 * majV P M z.2) (μI.prod μI) := by
      have hmeas : Measurable (fun z : ℝ × ℝ => chi (z.1 + z.2) * chi z.1 * majV P M z.2) :=
        ((hchi_meas.comp (measurable_fst.add measurable_snd)).mul (hchi_meas.comp measurable_fst)).mul
          ((continuous_majV P M).measurable.comp measurable_snd)
      refine Integrable.of_bound hmeas.aestronglyMeasurable (max BV 0) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hchi_01 _).1, abs_of_nonneg (hchi_01 _).1]
      have h1 : chi (z.1 + z.2) * chi z.1 ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
      have h2 : |majV P M z.2| ≤ max BV 0 := le_trans (by simpa [Real.norm_eq_abs] using hBV _) (le_max_left _ _)
      calc chi (z.1 + z.2) * chi z.1 * |majV P M z.2|
          ≤ 1 * max BV 0 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = max BV 0 := one_mul _
    rw [integral_integral_swap hint_prod2, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp [g]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  -- Step 2: Measurability and MemLp of majV, g, chi
  have hg_meas : Measurable g := by
    have hmeas : Measurable (fun z : ℝ × ℝ => chi (z.2 + z.1) * chi z.2) :=
      (hchi_meas.comp (measurable_snd.add measurable_fst)).mul (hchi_meas.comp measurable_snd)
    exact hmeas.stronglyMeasurable.integral_prod_right'.measurable
  have hV_lp : MemLp (fun x => (majV P M x : ℂ)) 2 μI := by
    refine MemLp.of_bound (Complex.continuous_ofReal.comp (continuous_majV P M)).aestronglyMeasurable
      (max BV 0) (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real]
    exact le_trans (hBV x) (le_max_left _ _)
  have hg_lp : MemLp (fun x => (g x : ℂ)) 2 μI := by
    refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hg_meas).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (hg_01 x).1]
    exact (hg_01 x).2
  have hchi_lp : MemLp (fun x => (chi x : ℂ)) 2 μI := by
    refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hchi_meas).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (hchi_01 x).1]
    exact (hchi_01 x).2
  -- Step 3: Compute fourierCoeffOn of g in terms of chi
  have hg_coeff : ∀ ℓ : ℤ,
      fourierCoeffOn zero_lt_one (fun x => (g x : ℂ)) ℓ =
        ((‖fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ‖ ^ 2 : ℝ) : ℂ) := by
    intro ℓ
    rw [fourierCoeffOn_zero_one, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hg_cast : ∀ x : ℝ, (g x : ℂ) = ∫ u in Set.Ioc (0 : ℝ) 1, (chi (u + x) : ℂ) * (chi u : ℂ) := by
      intro x
      dsimp [g]
      have hint_x : Integrable (fun u => chi (u + x) * chi u) μI := by
        refine Integrable.of_bound
          ((hchi_meas.comp (measurable_id.add measurable_const)).mul hchi_meas).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1)]
        exact mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
      have hc := (Complex.ofRealCLM.integral_comp_comm hint_x).symm
      simpa [Complex.ofRealCLM_apply] using hc
    have hrew1 : (∫ x in Set.Ioc (0 : ℝ) 1, eC (-(ℓ : ℝ) * x) * (g x : ℂ)) =
        ∫ x in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
          eC (-(ℓ : ℝ) * x) * ((chi (u + x) : ℂ) * (chi u : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hg_cast x, ← integral_const_mul]
    rw [hrew1]
    have hint_g : Integrable (fun z : ℝ × ℝ => eC (-(ℓ : ℝ) * z.1) * ((chi (z.2 + z.1) : ℂ) * (chi z.2 : ℂ)))
        (μI.prod μI) := by
      have he_meas : Measurable (fun z : ℝ × ℝ => eC (-(ℓ : ℝ) * z.1)) := by
        unfold eC
        exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_fst)))).measurable
      have hmeas : Measurable (fun z : ℝ × ℝ => eC (-(ℓ : ℝ) * z.1) * ((chi (z.2 + z.1) : ℂ) * (chi z.2 : ℂ))) :=
        he_meas.mul ((Complex.continuous_ofReal.measurable.comp (hchi_meas.comp (measurable_snd.add measurable_fst))).mul
          (Complex.continuous_ofReal.measurable.comp (hchi_meas.comp measurable_snd)))
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
      rw [norm_mul, norm_eC, one_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hchi_01 _).1, Real.norm_of_nonneg (hchi_01 _).1]
      exact mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
    rw [integral_integral_swap hint_g]
    have hinner_u : ∀ u : ℝ,
        (∫ x in Set.Ioc (0 : ℝ) 1, eC (-(ℓ : ℝ) * x) * ((chi (u + x) : ℂ) * (chi u : ℂ))) =
        (chi u : ℂ) * eC ((ℓ : ℝ) * u) * fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ := by
      intro u
      rw [fourierCoeffOn_zero_one, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hfactor : (∫ x in (0 : ℝ)..1, eC (-(ℓ : ℝ) * x) * ((chi (u + x) : ℂ) * (chi u : ℂ))) =
          (chi u : ℂ) * eC ((ℓ : ℝ) * u) *
            ∫ x in (0 : ℝ)..1, eC (-(ℓ : ℝ) * (x + u)) * (chi (x + u) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have heq : eC ((ℓ : ℝ) * u) * eC (-(ℓ : ℝ) * (x + u)) = eC (-(ℓ : ℝ) * x) := by
          rw [← eC_add]; congr 1; ring
        rw [add_comm x u]
        calc eC (-(ℓ : ℝ) * x) * ((chi (u + x) : ℂ) * (chi u : ℂ))
            = (chi u : ℂ) * ((eC ((ℓ : ℝ) * u) * eC (-(ℓ : ℝ) * (u + x))) * (chi (u + x) : ℂ)) := by
                rw [add_comm u x, heq]; ring
          _ = (chi u : ℂ) * eC ((ℓ : ℝ) * u) * (eC (-(ℓ : ℝ) * (u + x)) * (chi (u + x) : ℂ)) := by ring
      rw [hfactor]
      apply congrArg ((chi u : ℂ) * eC ((ℓ : ℝ) * u) * ·)
      have hcomp := intervalIntegral.integral_comp_add_right
        (f := fun t : ℝ => eC (-(ℓ : ℝ) * t) * (chi t : ℂ)) (a := (0 : ℝ)) (b := (1 : ℝ)) u
      rw [zero_add, add_comm (1 : ℝ) u] at hcomp
      rw [hcomp]
      have hper : Function.Periodic (fun t : ℝ => eC (-(ℓ : ℝ) * t) * (chi t : ℂ)) 1 := by
        intro t
        dsimp only
        rw [hchi_per t]
        congr 1
        have harg : -(ℓ : ℝ) * (t + 1) = -(ℓ : ℝ) * t + ((-ℓ : ℤ) : ℝ) := by push_cast; ring
        rw [harg, eC_add_int]
      have hper_eq := hper.intervalIntegral_add_eq u 0
      rw [zero_add] at hper_eq
      exact hper_eq
    simp_rw [hinner_u]
    rw [integral_mul_const]
    have hconj : (∫ u in Set.Ioc (0 : ℝ) 1, (chi u : ℂ) * eC ((ℓ : ℝ) * u)) =
        starRingEnd ℂ (fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ) := by
      rw [fourierCoeffOn_zero_one, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← eC_neg]
      have hneg : -(-(ℓ : ℝ) * u) = (ℓ : ℝ) * u := by ring
      rw [hneg, mul_comm]
    rw [hconj, Complex.conj_mul']
    norm_cast
  -- Step 4: Parseval + Fourier bounds on majV
  rw [hconv, parseval_real_inner_Ioc hV_lp hg_lp]
  have hsumm_chi := summable_sq_fourierCoeffOn_zero_one hchi_lp
  have hpars_chi := tsum_sq_fourierCoeffOn zero_lt_one hchi_lp
  simp only [sub_zero, inv_one, one_smul] at hpars_chi
  have hchi_int : (∫ t in (0 : ℝ)..1, ‖(chi t : ℂ)‖ ^ 2) = μI.real E := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : (∫ t in Set.Ioc (0 : ℝ) 1, ‖(chi t : ℂ)‖ ^ 2) =
        ∫ t in Set.Ioc (0 : ℝ) 1, E.indicator (fun _ => (1 : ℝ)) t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hchi_01 t).1, hchi_Ioc t ht]
      unfold Set.indicator; split_ifs <;> norm_num
    rw [h1, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  have hchi_c0 : ‖fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) 0‖ ^ 2 = (μI.real E) ^ 2 := by
    rw [fourierCoeffOn_zero_one, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : (∫ t in Set.Ioc (0 : ℝ) 1, eC (-(0 : ℤ) * t) * (chi t : ℂ)) =
        ((∫ t in Set.Ioc (0 : ℝ) 1, chi t : ℝ) : ℂ) := by
      have hsimp : (fun t : ℝ => eC (-((0 : ℤ) : ℝ) * t) * (chi t : ℂ)) = fun t => (chi t : ℂ) := by
        ext t; simp [eC]
      rw [hsimp]
      have hint_chi : Integrable chi μI :=
        Integrable.of_bound hchi_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hchi_01 t).1]; exact (hchi_01 t).2)
      have hc := (Complex.ofRealCLM.integral_comp_comm hint_chi)
      simpa [Complex.ofRealCLM_apply] using hc
    have h2 : (∫ t in Set.Ioc (0 : ℝ) 1, chi t) = μI.real E := by
      have hcongr : (∫ t in Set.Ioc (0 : ℝ) 1, chi t) = ∫ t in Set.Ioc (0 : ℝ) 1, E.indicator (fun _ => (1 : ℝ)) t :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht => hchi_Ioc t ht
      rw [hcongr, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    rw [h1, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨hV0, hVnz⟩ := hV_bd M hM
  let term : ℤ → ℝ := fun ℓ =>
    (fourierCoeffOn zero_lt_one (fun x => (majV P M x : ℂ)) ℓ *
      starRingEnd ℂ (fourierCoeffOn zero_lt_one (fun x => (g x : ℂ)) ℓ)).re
  let majT : ℤ → ℝ := fun ℓ =>
    (if ℓ = 0 then CV * (M : ℝ) ^ (1 - (P.natDegree : ℝ) + θ) * (μI.real E) ^ 2 else 0) +
    CV * (M : ℝ) ^ (-(P.natDegree : ℝ) + θ) * ‖fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ‖ ^ 2
  have hterm_le : ∀ ℓ : ℤ, term ℓ ≤ majT ℓ := by
    intro ℓ
    dsimp [term, majT]
    rw [hg_coeff ℓ, Complex.conj_ofReal]
    have hre : (fourierCoeffOn zero_lt_one (fun x => (majV P M x : ℂ)) ℓ *
        ((‖fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ‖ ^ 2 : ℝ) : ℂ)).re ≤
        ‖fourierCoeffOn zero_lt_one (fun x => (majV P M x : ℂ)) ℓ‖ *
          ‖fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ‖ ^ 2 := by
      calc _ ≤ ‖fourierCoeffOn zero_lt_one (fun x => (majV P M x : ℂ)) ℓ *
                ((‖fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ‖ ^ 2 : ℝ) : ℂ)‖ := Complex.re_le_norm _
        _ = ‖fourierCoeffOn zero_lt_one (fun x => (majV P M x : ℂ)) ℓ‖ *
              ‖fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ‖ ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      simp only [ite_true]
      rw [hchi_c0] at hre ⊢
      have h1 : ‖fourierCoeffOn zero_lt_one (fun x => (majV P M x : ℂ)) 0‖ * (μI.real E) ^ 2 ≤
          CV * (M : ℝ) ^ (1 - (P.natDegree : ℝ) + θ) * (μI.real E) ^ 2 :=
        mul_le_mul_of_nonneg_right hV0 (sq_nonneg _)
      have h2 : (0 : ℝ) ≤ CV * (M : ℝ) ^ (-(P.natDegree : ℝ) + θ) * (μI.real E) ^ 2 := by positivity
      linarith
    · simp only [hℓ0, ite_false, zero_add]
      exact le_trans hre (mul_le_mul_of_nonneg_right (hVnz ℓ hℓ0) (sq_nonneg _))
  have hsumm_term : Summable term := by
    have h1 := summable_sq_fourierCoeffOn_zero_one (hV_lp.add hg_lp)
    have h2 := summable_sq_fourierCoeffOn_zero_one (hV_lp.sub hg_lp)
    have hf_int : IntervalIntegrable (fun x => (majV P M x : ℂ)) volume 0 1 :=
      (Complex.continuous_ofReal.comp (continuous_majV P M)).intervalIntegrable 0 1
    have hg_int : IntervalIntegrable (fun x => (g x : ℂ)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact hg_lp.integrable one_le_two
    have h4 : Summable (fun ℓ : ℤ => (1 / 4 : ℝ) *
        (‖fourierCoeffOn zero_lt_one (fun x => (majV P M x : ℂ) + (g x : ℂ)) ℓ‖ ^ 2 -
         ‖fourierCoeffOn zero_lt_one (fun x => (majV P M x : ℂ) - (g x : ℂ)) ℓ‖ ^ 2)) :=
      (h1.sub h2).mul_left (1 / 4 : ℝ)
    refine h4.congr fun ℓ => ?_
    dsimp [term]
    rw [fourierCoeffOn_zero_one_add hf_int hg_int, fourierCoeffOn_zero_one_sub hf_int hg_int]
    set z := fourierCoeffOn zero_lt_one (fun x => (majV P M x : ℂ)) ℓ
    set w := fourierCoeffOn zero_lt_one (fun x => (g x : ℂ)) ℓ
    have hnormSq : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := fun u => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnormSq (z + w), hnormSq (z - w)]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsumm_maj1 : Summable (fun ℓ : ℤ =>
      if ℓ = 0 then CV * (M : ℝ) ^ (1 - (P.natDegree : ℝ) + θ) * (μI.real E) ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ => by simp at hℓ; simp [hℓ]
  have hsumm_maj2 : Summable (fun ℓ : ℤ =>
      CV * (M : ℝ) ^ (-(P.natDegree : ℝ) + θ) * ‖fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ‖ ^ 2) :=
    hsumm_chi.mul_left _
  have hsumm_maj : Summable majT := hsumm_maj1.add hsumm_maj2
  calc ∑' ℓ : ℤ, term ℓ
      ≤ ∑' ℓ : ℤ, majT ℓ := Summable.tsum_le_tsum hterm_le hsumm_term hsumm_maj
    _ = (∑' ℓ : ℤ, if ℓ = 0 then CV * (M : ℝ) ^ (1 - (P.natDegree : ℝ) + θ) * (μI.real E) ^ 2 else 0) +
        (∑' ℓ : ℤ, CV * (M : ℝ) ^ (-(P.natDegree : ℝ) + θ) *
          ‖fourierCoeffOn zero_lt_one (fun t => (chi t : ℂ)) ℓ‖ ^ 2) := hsumm_maj1.tsum_add hsumm_maj2
    _ = CV * (M : ℝ) ^ (1 - (P.natDegree : ℝ) + θ) * (μI.real E) ^ 2 +
        CV * (M : ℝ) ^ (-(P.natDegree : ℝ) + θ) * μI.real E := by
          rw [tsum_ite_eq, tsum_mul_left, hpars_chi, hchi_int]
    _ = CV * ((M : ℝ) ^ (1 - (P.natDegree : ℝ) + θ) * (μI.real E) ^ 2 +
              (M : ℝ) ^ (-(P.natDegree : ℝ) + θ) * μI.real E) := by ring

-- Measurability of B_set P M
lemma measurableSet_B_set (P : Polynomial ℤ) (M : ℕ) : MeasurableSet (B_set P M) := by
  have heq : B_set P M =
      ⋃ q ∈ Finset.Icc 1 M.sqrt, ⋃ a : ℤ,
        {t : ℝ | |(q : ℝ) * (P.leadingCoeff : ℝ) * t - (a : ℝ)| ≤ (M.sqrt : ℝ) / (M : ℝ) ^ P.natDegree} := by
    ext t
    simp only [B_set, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨q, hq1, hq2, a, ha⟩; exact ⟨q, ⟨hq1, hq2⟩, a, ha⟩
    · rintro ⟨q, ⟨hq1, hq2⟩, a, ha⟩; exact ⟨q, hq1, hq2, a, ha⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun q _ => MeasurableSet.iUnion fun a => ?_
  have hcont : Continuous (fun t : ℝ => |(q : ℝ) * (P.leadingCoeff : ℝ) * t - (a : ℝ)|) :=
    continuous_abs.comp ((continuous_const.mul continuous_id).sub continuous_const)
  exact (isClosed_le hcont continuous_const).measurableSet

-- Main degree 3 and 4 bound via TT*, Cauchy-Schwarz, Holder, smooth_kernel_bound, and double_integral_majV_bound
open Classical in
set_option maxHeartbeats 1200000 in
lemma weak_bound_d34 (P : Polynomial ℤ) (hd3 : 3 ≤ P.natDegree) (hd4 : P.natDegree ≤ 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ j : ℕ,
      ((2 : ℝ) ^ j) ^ 8 * (volume.restrict (Set.Ioc (0 : ℝ) 1)).real
          ({t : ℝ | (2 : ℝ) ^ j ≤ ‖K_sum P A t‖} ∩ B_set P M) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ (if P.natDegree = 3 then 5 else 4) := by
  set d := P.natDegree
  have hL0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero_of_deg_ge hd3
  have hLpos : 0 < P.leadingCoeff.natAbs := Int.natAbs_pos.mpr hL0
  let Lnat := P.leadingCoeff.natAbs
  let η : ℝ := ε / 40
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨CK, hCK_pos, hKern⟩ := smooth_kernel_bound P hd3 hd4 hη
  obtain ⟨CV, hCV_pos, hMaj⟩ := double_integral_majV_bound P hd3 hη
  let C1 : ℝ := CK * (Lnat : ℝ) ^ η
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  let C3 : ℝ := C1 ^ d * CV
  have hC3_pos : 0 < C3 := by dsimp [C3]; positivity
  let Ctot : ℝ := max 10 (20 * C3)
  have hCtot_pos : 0 < Ctot := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) (le_max_left _ _)
  refine ⟨Ctot, hCtot_pos, fun M hM A hA j => ?_⟩
  set μI := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μI := by
    refine ⟨?_⟩; simp [μI, Real.volume_Ioc]
  set lam : ℝ := (2 : ℝ) ^ j
  have hlam_pos : 0 < lam := by positivity
  set E : Set ℝ := {t : ℝ | lam ≤ ‖K_sum P A t‖} ∩ B_set P M
  set μE : ℝ := μI.real E
  have hμE_nn : 0 ≤ μE := ENNReal.toReal_nonneg
  by_cases hμE0 : μE = 0
  · rw [hμE0, mul_zero]; positivity
  have hμE_pos : 0 < μE := lt_of_le_of_ne hμE_nn (Ne.symm hμE0)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  -- Nonemptiness of E gives lam <= A.card
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : μE = 0 := by dsimp [μE]; rw [hemp, measureReal_empty]
    exact hμE0 this
  obtain ⟨t0, ht0_K, _⟩ := hE_ne
  have hlam_le_A : lam ≤ (A.card : ℝ) := le_trans ht0_K (norm_K_sum_le P A t0)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le hlam_pos hlam_le_A
  -- Measurability of E
  have hK_cont : Continuous (K_sum P A) := by
    unfold K_sum
    refine cont_finset_sum _ fun n _ => ?_
    unfold eC
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)))
  have hE_meas : MeasurableSet E :=
    (isClosed_le continuous_const hK_cont.norm).measurableSet.inter (measurableSet_B_set P M)
  -- Bound μE <= 10 * M / M^d
  have hμE_le_B : μE ≤ 10 * (M : ℝ) / (M : ℝ) ^ d := by
    have hsub : E ⊆ B_set P M := Set.inter_subset_right
    have hmono : μI.real E ≤ μI.real (B_set P M) := measureReal_mono hsub
    exact le_trans hmono (measure_B_set_le P hd3 M hM)
  -- Define phase-aligned test function ψ supported on E
  let ψ : ℝ → ℂ := fun t => if t ∈ E then K_sum P A t / ((‖K_sum P A t‖ : ℝ) : ℂ) else 0
  have hψ_meas : Measurable ψ :=
    Measurable.ite hE_meas (hK_cont.measurable.div (Complex.continuous_ofReal.measurable.comp hK_cont.norm.measurable))
      measurable_const
  let chi : ℝ → ℝ := fun t => if fract1 t ∈ E ∩ Set.Ioc (0 : ℝ) 1 then 1 else 0
  have hchi_meas : Measurable chi :=
    Measurable.ite (measurable_fract1 (hE_meas.inter measurableSet_Ioc)) measurable_const measurable_const
  have hchi_01 : ∀ t, 0 ≤ chi t ∧ chi t ≤ 1 := fun t => by dsimp [chi]; split_ifs <;> norm_num
  have hψ_norm_le : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖ψ t‖ ≤ chi t := by
    intro t ht
    dsimp [ψ, chi]
    rw [fract1_eq_on_Ioc ht]
    by_cases htE : t ∈ E
    · simp only [Set.mem_inter_iff, htE, ht, and_self, ite_true]
      have hKnz : ‖K_sum P A t‖ ≠ 0 := (lt_of_lt_of_le hlam_pos htE.1).ne'
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hKnz]
    · simp [htE]
  have hψ_norm_le1 : ∀ t : ℝ, ‖ψ t‖ ≤ 1 := by
    intro t
    dsimp [ψ]
    split_ifs with htE
    · have hKnz : ‖K_sum P A t‖ ≠ 0 := (lt_of_lt_of_le hlam_pos htE.1).ne'
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hKnz]
    · norm_num
  -- Step 1: Lower bound lam * μE <= ∑ n ∈ A, ‖∫ t in Ioc 0 1, conj(ψ t) * eC(P(n) * t)‖
  have hstep1 : lam * μE ≤
      ∑ n ∈ A, ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖ := by
    have hpw_E : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        E.indicator (fun _ => lam) t ≤ (starRingEnd ℂ (ψ t) * K_sum P A t).re := by
      intro t _
      dsimp [ψ, Set.indicator]
      split_ifs with htE
      · have hKnz : ‖K_sum P A t‖ ≠ 0 := (lt_of_lt_of_le hlam_pos htE.1).ne'
        have hmul : starRingEnd ℂ (K_sum P A t / ((‖K_sum P A t‖ : ℝ) : ℂ)) * K_sum P A t =
            ((‖K_sum P A t‖ : ℝ) : ℂ) := by
          rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
          have hC : ((‖K_sum P A t‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hKnz
          push_cast; field_simp [hC]
        rw [hmul, Complex.ofReal_re]
        exact htE.1
      · simp
    have hint_prod : Integrable (fun t => starRingEnd ℂ (ψ t) * K_sum P A t) μI := by
      have hmeas : Measurable (fun t => starRingEnd ℂ (ψ t) * K_sum P A t) :=
        (Complex.continuous_conj.measurable.comp hψ_meas).mul hK_cont.measurable
      refine Integrable.of_bound hmeas.aestronglyMeasurable (A.card : ℝ) (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_conj]
      calc ‖ψ t‖ * ‖K_sum P A t‖ ≤ 1 * (A.card : ℝ) := mul_le_mul (hψ_norm_le1 t) (norm_K_sum_le P A t) (norm_nonneg _) zero_le_one
        _ = (A.card : ℝ) := one_mul _
    have hlam_int : lam * μE = ∫ t in Set.Ioc (0 : ℝ) 1, E.indicator (fun _ => lam) t := by
      rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]
    have hre_int : (∫ t in Set.Ioc (0 : ℝ) 1, (starRingEnd ℂ (ψ t) * K_sum P A t).re) =
        (∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * K_sum P A t).re :=
      Complex.reCLM.integral_comp_comm hint_prod
    have hsum_int : (∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * K_sum P A t) =
        ∑ n ∈ A, ∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t) := by
      have heq : (fun t => starRingEnd ℂ (ψ t) * K_sum P A t) =
          fun t => ∑ n ∈ A, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t) := by
        ext t; unfold K_sum; rw [Finset.mul_sum]
      rw [heq]
      refine int_finset_sum A fun n _ => ?_
      have he_meas : Measurable (fun t : ℝ => eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)) := by
        unfold eC
        exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).measurable
      refine Integrable.of_bound ((Complex.continuous_conj.measurable.comp hψ_meas).mul he_meas).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_conj, norm_eC, mul_one]; exact hψ_norm_le1 t
    calc lam * μE
        = ∫ t in Set.Ioc (0 : ℝ) 1, E.indicator (fun _ => lam) t := hlam_int
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (starRingEnd ℂ (ψ t) * K_sum P A t).re := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc hpw_E
            · exact (integrable_const lam).indicator hE_meas
            · exact Complex.reCLM.integrable_comp hint_prod
      _ = (∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * K_sum P A t).re := hre_int
      _ ≤ ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * K_sum P A t‖ := Complex.re_le_norm _
      _ = ‖∑ n ∈ A, ∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖ := by
            rw [hsum_int]
      _ ≤ ∑ n ∈ A, ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖ :=
            norm_sum_le _ _
  -- Step 2: Cauchy-Schwarz + TT* expansion into smoothKernel
  have hstep2 : (lam * μE) ^ 2 ≤
      (A.card : ℝ) * ∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
        chi t * chi u * ‖smoothKernel P M (t - u)‖ := by
    have hcs1 : (lam * μE) ^ 2 ≤
        (A.card : ℝ) * ∑ n ∈ A,
          ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖ ^ 2 := by
      have hsq1 : (lam * μE) ^ 2 ≤
          (∑ n ∈ A, ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hstep1 2
      have hcs := sq_sum_le_card_mul_sum_sq' (s := A)
        (f := fun n => ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖)
      exact le_trans hsq1 hcs
    -- Insert smooth weight wBump(n / M) >= 1 on A ⊆ Icc 1 M and extend to Icc (-M) (2M)
    have hweight : (∑ n ∈ A,
          ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)),
          wBump ((n : ℝ) / (M : ℝ)) *
            ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval n : ℤ) : ℝ) * t)‖ ^ 2 := by
      have h1 : (∑ n ∈ A,
            ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖ ^ 2) ≤
          ∑ n ∈ A, wBump ((n : ℝ) / (M : ℝ)) *
            ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖ ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnM := Finset.mem_Icc.mp (hA hn)
        have h01 : (0 : ℝ) ≤ (n : ℝ) / (M : ℝ) ∧ (n : ℝ) / (M : ℝ) ≤ 1 := by
          constructor
          · positivity
          · rw [div_le_one hMpos]; exact_mod_cast hnM.2
        have hw1 := wBump_ge_one h01.1 h01.2
        exact le_mul_of_one_le_left (sq_nonneg _) hw1
      have himg : (∑ n ∈ A, wBump ((n : ℝ) / (M : ℝ)) *
            ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval (n : ℤ) : ℤ) : ℝ) * t)‖ ^ 2) =
          ∑ n ∈ A.image (fun m : ℕ => (m : ℤ)), wBump ((n : ℝ) / (M : ℝ)) *
            ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval n : ℤ) : ℝ) * t)‖ ^ 2 := by
        symm
        rw [Finset.sum_image (g := fun m : ℕ => (m : ℤ))
          (f := fun n : ℤ => wBump ((n : ℝ) / (M : ℝ)) *
            ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval n : ℤ) : ℝ) * t)‖ ^ 2)
          (fun a _ b _ h => Int.ofNat.inj h)]
        refine Finset.sum_congr rfl fun n _ => by simp
      have hsub : A.image (fun m : ℕ => (m : ℤ)) ⊆ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)) := by
        intro z hz
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
        have hnM := Finset.mem_Icc.mp (hA hn)
        rw [Finset.mem_Icc]; omega
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun n : ℤ => wBump ((n : ℝ) / (M : ℝ)) *
          ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval n : ℤ) : ℝ) * t)‖ ^ 2)
        hsub fun n _ _ => mul_nonneg (wBump_nonneg _) (sq_nonneg _)
      exact le_trans h1 (by rw [himg]; exact h2)
    -- Expand each ‖∫ ...‖^2 as a double integral and sum over n
    have hexpand : (∑ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)),
          wBump ((n : ℝ) / (M : ℝ)) *
            ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval n : ℤ) : ℝ) * t)‖ ^ 2) =
        (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
          starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)).re := by
      have hterm : ∀ n : ℤ,
          ((wBump ((n : ℝ) / (M : ℝ)) *
            ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval n : ℤ) : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
          ∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
            starRingEnd ℂ (ψ t) * ψ u *
              ((wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (((P.eval n : ℤ) : ℝ) * (t - u))) := by
        intro n
        set I : ℂ := ∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval n : ℤ) : ℝ) * t)
        have hIconj : starRingEnd ℂ I =
            ∫ u in Set.Ioc (0 : ℝ) 1, ψ u * eC (-(((P.eval n : ℤ) : ℝ) * u)) := by
          dsimp [I]
          rw [← integral_conj]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          rw [map_mul, Complex.conj_conj, ← eC_neg]
        have hmul : ((‖I‖ ^ 2 : ℝ) : ℂ) = I * starRingEnd ℂ I := by
          rw [Complex.mul_conj']; norm_cast
        rw [Complex.ofReal_mul, hmul]
        have hprod : I * starRingEnd ℂ I =
            ∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
              starRingEnd ℂ (ψ t) * ψ u * eC (((P.eval n : ℤ) : ℝ) * (t - u)) := by
          rw [hIconj]
          dsimp [I]
          rw [← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          have hec : eC (((P.eval n : ℤ) : ℝ) * t) * eC (-(((P.eval n : ℤ) : ℝ) * u)) =
              eC (((P.eval n : ℤ) : ℝ) * (t - u)) := by
            rw [← eC_add]; congr 1; ring
          calc (starRingEnd ℂ (ψ t) * eC (((P.eval n : ℤ) : ℝ) * t)) *
                (ψ u * eC (-(((P.eval n : ℤ) : ℝ) * u)))
              = starRingEnd ℂ (ψ t) * ψ u *
                  (eC (((P.eval n : ℤ) : ℝ) * t) * eC (-(((P.eval n : ℤ) : ℝ) * u))) := by ring
            _ = starRingEnd ℂ (ψ t) * ψ u * eC (((P.eval n : ℤ) : ℝ) * (t - u)) := by rw [hec]
        rw [hprod, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; ring)
      have hC_eq : ((∑ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)),
            wBump ((n : ℝ) / (M : ℝ)) *
              ‖∫ t in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * eC (((P.eval n : ℤ) : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
          ∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
            starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u) := by
        rw [Complex.ofReal_sum]
        simp_rw [hterm]
        have hint_n : ∀ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)),
            Integrable (fun t : ℝ => ∫ u in Set.Ioc (0 : ℝ) 1,
              starRingEnd ℂ (ψ t) * ψ u *
                ((wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (((P.eval n : ℤ) : ℝ) * (t - u)))) μI := by
          intro n _
          have hmeas_2 : Measurable (fun z : ℝ × ℝ =>
              starRingEnd ℂ (ψ z.1) * ψ z.2 *
                ((wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (((P.eval n : ℤ) : ℝ) * (z.1 - z.2)))) := by
            have he : Measurable (fun z : ℝ × ℝ => eC (((P.eval n : ℤ) : ℝ) * (z.1 - z.2))) := by
              unfold eC
              exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.mul (continuous_fst.sub continuous_snd))))).measurable
            exact ((Complex.continuous_conj.measurable.comp (hψ_meas.comp measurable_fst)).mul
              (hψ_meas.comp measurable_snd)).mul (measurable_const.mul he)
          refine Integrable.of_bound hmeas_2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
            3 (Filter.Eventually.of_forall fun t => ?_)
          have h1 : ‖∫ u in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * ψ u *
              ((wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (((P.eval n : ℤ) : ℝ) * (t - u)))‖ ≤
              ∫ u in Set.Ioc (0 : ℝ) 1, ‖starRingEnd ℂ (ψ t) * ψ u *
              ((wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (((P.eval n : ℤ) : ℝ) * (t - u)))‖ :=
            norm_integral_le_integral_norm _
          have h2 : ∫ u in Set.Ioc (0 : ℝ) 1, ‖starRingEnd ℂ (ψ t) * ψ u *
              ((wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (((P.eval n : ℤ) : ℝ) * (t - u)))‖ ≤
              ∫ _ in Set.Ioc (0 : ℝ) 1, (3 : ℝ) := by
            refine integral_mono ?_ (integrable_const 3) fun u => ?_
            · exact Integrable.of_bound
                (hmeas_2.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
                3 (Filter.Eventually.of_forall fun u => by
                  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_mul,
                      Complex.norm_conj, norm_eC, mul_one, Complex.norm_real,
                      Real.norm_of_nonneg (wBump_nonneg _)]
                  have h1' : ‖ψ t‖ * ‖ψ u‖ ≤ 1 := mul_le_one₀ (hψ_norm_le1 t) (norm_nonneg _) (hψ_norm_le1 u)
                  have h2' := wBump_le_three ((n : ℝ) / (M : ℝ))
                  calc ‖ψ t‖ * ‖ψ u‖ * wBump ((n : ℝ) / (M : ℝ)) ≤ 1 * 3 := mul_le_mul h1' h2' (wBump_nonneg _) zero_le_one
                    _ = 3 := one_mul 3)
            · rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_eC, mul_one,
                  Complex.norm_real, Real.norm_of_nonneg (wBump_nonneg _)]
              have h1' : ‖ψ t‖ * ‖ψ u‖ ≤ 1 := mul_le_one₀ (hψ_norm_le1 t) (norm_nonneg _) (hψ_norm_le1 u)
              have h2' := wBump_le_three ((n : ℝ) / (M : ℝ))
              calc ‖ψ t‖ * ‖ψ u‖ * wBump ((n : ℝ) / (M : ℝ)) ≤ 1 * 3 := mul_le_mul h1' h2' (wBump_nonneg _) zero_le_one
                _ = 3 := one_mul 3
          have h3 : (∫ _ in Set.Ioc (0 : ℝ) 1, (3 : ℝ)) = 3 := by simp [Measure.real, Real.volume_Ioc]
          exact le_trans h1 (le_trans h2 h3.le)
        rw [← int_finset_sum _ hint_n]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        have hint_u : ∀ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)),
            Integrable (fun u : ℝ => starRingEnd ℂ (ψ t) * ψ u *
              ((wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (((P.eval n : ℤ) : ℝ) * (t - u)))) μI := by
          intro n _
          have he : Measurable (fun u : ℝ => eC (((P.eval n : ℤ) : ℝ) * (t - u))) := by
            unfold eC
            exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_const.sub continuous_id))))).measurable
          refine Integrable.of_bound
            ((measurable_const.mul hψ_meas).mul (measurable_const.mul he)).aestronglyMeasurable
            3 (Filter.Eventually.of_forall fun u => ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_eC, mul_one,
              Complex.norm_real, Real.norm_of_nonneg (wBump_nonneg _)]
          have h1' : ‖ψ t‖ * ‖ψ u‖ ≤ 1 := mul_le_one₀ (hψ_norm_le1 t) (norm_nonneg _) (hψ_norm_le1 u)
          calc ‖ψ t‖ * ‖ψ u‖ * wBump ((n : ℝ) / (M : ℝ)) ≤ 1 * 3 := mul_le_mul h1' (wBump_le_three _) (wBump_nonneg _) zero_le_one
            _ = 3 := one_mul 3
        dsimp only
        rw [← int_finset_sum _ hint_u]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        unfold smoothKernel
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by congr 2; ring
      have hre := congrArg Complex.re hC_eq
      rw [Complex.ofReal_re] at hre
      exact hre
    have hker_cont : Continuous (smoothKernel P M) := by
      unfold smoothKernel
      refine cont_finset_sum _ fun n _ => continuous_const.mul ?_
      unfold eC
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))
    have hker_bd : ∀ x : ℝ, ‖smoothKernel P M x‖ ≤ 3 * ((Finset.Icc (-(M : ℤ)) (2 * (M : ℤ))).card : ℝ) := by
      intro x
      unfold smoothKernel
      calc ‖∑ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)), _‖
          ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)), ‖(wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC (x * ((P.eval n : ℤ) : ℝ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)), (3 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_of_nonneg (wBump_nonneg _)]
              exact wBump_le_three _
        _ = 3 * ((Finset.Icc (-(M : ℤ)) (2 * (M : ℤ))).card : ℝ) := by simp [mul_comm]
    set BK := 3 * ((Finset.Icc (-(M : ℤ)) (2 * (M : ℤ))).card : ℝ)
    have hre_le_int : (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
          starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)).re ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
          chi t * chi u * ‖smoothKernel P M (t - u)‖ := by
      have h1 : (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
            starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)).re ≤
          ‖∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
            starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)‖ := Complex.re_le_norm _
      have h2 : ‖∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
            starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)‖ ≤
          ∫ t in Set.Ioc (0 : ℝ) 1, ‖∫ u in Set.Ioc (0 : ℝ) 1,
            starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)‖ :=
        norm_integral_le_integral_norm _
      have h3 : ∫ t in Set.Ioc (0 : ℝ) 1, ‖∫ u in Set.Ioc (0 : ℝ) 1,
            starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)‖ ≤
          ∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
            chi t * chi u * ‖smoothKernel P M (t - u)‖ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht => ?_
        · have hmeas_2 : Measurable (fun z : ℝ × ℝ => starRingEnd ℂ (ψ z.1) * ψ z.2 * smoothKernel P M (z.1 - z.2)) :=
            ((Complex.continuous_conj.measurable.comp (hψ_meas.comp measurable_fst)).mul
              (hψ_meas.comp measurable_snd)).mul (hker_cont.measurable.comp (measurable_fst.sub measurable_snd))
          refine Integrable.of_bound hmeas_2.stronglyMeasurable.integral_prod_right'.norm.aestronglyMeasurable
            BK (Filter.Eventually.of_forall fun t => ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖∫ u in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)‖
              ≤ ∫ u in Set.Ioc (0 : ℝ) 1, ‖starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)‖ :=
                  norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, BK := by
                  refine integral_mono ?_ (integrable_const BK) fun u => ?_
                  · exact Integrable.of_bound
                      (hmeas_2.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
                      BK (Filter.Eventually.of_forall fun u => by
                        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_conj]
                        have h1' : ‖ψ t‖ * ‖ψ u‖ ≤ 1 := mul_le_one₀ (hψ_norm_le1 t) (norm_nonneg _) (hψ_norm_le1 u)
                        exact le_trans (mul_le_mul h1' (hker_bd _) (norm_nonneg _) zero_le_one) (one_mul _).le)
                  · rw [norm_mul, norm_mul, Complex.norm_conj]
                    have h1' : ‖ψ t‖ * ‖ψ u‖ ≤ 1 := mul_le_one₀ (hψ_norm_le1 t) (norm_nonneg _) (hψ_norm_le1 u)
                    exact le_trans (mul_le_mul h1' (hker_bd _) (norm_nonneg _) zero_le_one) (one_mul _).le
            _ = BK := by simp [Measure.real, Real.volume_Ioc]
        · have hmeas_r : Measurable (fun z : ℝ × ℝ => chi z.1 * chi z.2 * ‖smoothKernel P M (z.1 - z.2)‖) :=
            ((hchi_meas.comp measurable_fst).mul (hchi_meas.comp measurable_snd)).mul
              (hker_cont.norm.measurable.comp (measurable_fst.sub measurable_snd))
          refine Integrable.of_bound hmeas_r.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
            BK (Filter.Eventually.of_forall fun t => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun u => mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (norm_nonneg _))]
          calc ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * ‖smoothKernel P M (t - u)‖
              ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, BK := by
                  refine integral_mono ?_ (integrable_const BK) fun u => ?_
                  · exact Integrable.of_bound
                      (hmeas_r.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                      BK (Filter.Eventually.of_forall fun u => by
                        show ‖chi t * chi u * ‖smoothKernel P M (t - u)‖‖ ≤ BK
                        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (norm_nonneg _))]
                        have h1' : chi t * chi u ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
                        exact le_trans (mul_le_mul h1' (hker_bd _) (norm_nonneg _) zero_le_one) (one_mul _).le)
                  · have h1' : chi t * chi u ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
                    exact le_trans (mul_le_mul h1' (hker_bd _) (norm_nonneg _) zero_le_one) (one_mul _).le
            _ = BK := by simp [Measure.real, Real.volume_Ioc]
        · calc ‖∫ u in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)‖
              ≤ ∫ u in Set.Ioc (0 : ℝ) 1, ‖starRingEnd ℂ (ψ t) * ψ u * smoothKernel P M (t - u)‖ :=
                  norm_integral_le_integral_norm _
            _ ≤ ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * ‖smoothKernel P M (t - u)‖ := by
                  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun u hu => ?_
                  · exact Integrable.of_bound
                      ((measurable_const.mul hψ_meas).mul (hker_cont.measurable.comp (measurable_const.sub measurable_id))).norm.aestronglyMeasurable
                      BK (Filter.Eventually.of_forall fun u => by
                        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_conj]
                        have h1' : ‖ψ t‖ * ‖ψ u‖ ≤ 1 := mul_le_one₀ (hψ_norm_le1 t) (norm_nonneg _) (hψ_norm_le1 u)
                        exact le_trans (mul_le_mul h1' (hker_bd _) (norm_nonneg _) zero_le_one) (one_mul _).le)
                  · exact Integrable.of_bound
                      ((measurable_const.mul hchi_meas).mul (hker_cont.norm.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
                      BK (Filter.Eventually.of_forall fun u => by
                        show ‖chi t * chi u * ‖smoothKernel P M (t - u)‖‖ ≤ BK
                        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (norm_nonneg _))]
                        have h1' : chi t * chi u ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
                        exact le_trans (mul_le_mul h1' (hker_bd _) (norm_nonneg _) zero_le_one) (one_mul _).le)
                  · rw [norm_mul, norm_mul, Complex.norm_conj]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul (hψ_norm_le t ht) (hψ_norm_le u hu) (norm_nonneg _) (hchi_01 t).1) (norm_nonneg _)
      exact le_trans h1 (le_trans h2 h3)
    exact le_trans hcs1 (mul_le_mul_of_nonneg_left (le_trans hweight (by rw [hexpand]; exact hre_le_int)) (Nat.cast_nonneg _))
  -- Step 3: Pointwise majorant on E x E via diff_set_approx + smooth_kernel_bound
  have hpw_maj : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      chi t * chi u * ‖smoothKernel P M (t - u)‖ ≤
        C1 * (M : ℝ) ^ (1 + η) * (chi t * chi u * majV P M (t - u)) ^ (1 / (d : ℝ)) *
          (chi t * chi u) ^ (1 - 1 / (d : ℝ)) := by
    intro t ht u hu
    by_cases htu : t ∈ E ∧ u ∈ E
    · have hct : chi t = 1 := by dsimp [chi]; rw [fract1_eq_on_Ioc ht]; simp [htu.1, ht]
      have hcu : chi u = 1 := by dsimp [chi]; rw [fract1_eq_on_Ioc hu]; simp [htu.2, hu]
      simp only [hct, hcu, one_mul, Real.one_rpow, mul_one]
      obtain ⟨r, hr1, hrL, a, hcop, happrox⟩ := diff_set_approx P hd3 M hM htu.1.2 htu.2.2
      set β : ℝ := t - u - (a : ℝ) / (r : ℝ)
      have htu_eq : t - u = (a : ℝ) / (r : ℝ) + β := by dsimp [β]; ring
      rw [htu_eq]
      have hk := hKern M hM r hr1 hrL a hcop β happrox
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      -- Show majV P M (a/r + β) >= 1 / (r * (1 + M^d |β|))
      have hV_ge : 1 / ((r : ℝ) * (1 + (M : ℝ) ^ d * |β|)) ≤ majV P M ((a : ℝ) / (r : ℝ) + β) := by
        unfold majV
        have hr_mem : r ∈ Finset.Icc 1 (Lnat * M) := Finset.mem_Icc.mpr ⟨hr1, hrL⟩
        have h1 : (1 / (r : ℝ)) * ∑ a0 ∈ Finset.range r, zM d M (((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r : ℝ)) ≤
            ∑ r' ∈ Finset.Icc 1 (Lnat * M), (1 / (r' : ℝ)) *
              ∑ a0 ∈ Finset.range r', zM d M (((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r' : ℝ)) :=
          Finset.single_le_sum
            (f := fun r' : ℕ => (1 / (r' : ℝ)) * ∑ a0 ∈ Finset.range r', zM d M (((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r' : ℝ)))
            (fun r' _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (zM_pos d M _).le)) hr_mem
        let aZ : ℤ := Int.emod a (r : ℤ)
        have hrZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast (show 0 < r by omega)
        have haZ0 : 0 ≤ aZ := Int.emod_nonneg a hrZ.ne'
        have haZlt : aZ < (r : ℤ) := Int.emod_lt_of_pos a hrZ
        let a0 : ℕ := aZ.toNat
        have ha0_cast : (a0 : ℤ) = aZ := Int.toNat_of_nonneg haZ0
        have ha0_mem : a0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have h2 : zM d M (((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r : ℝ)) ≤
            ∑ a0' ∈ Finset.range r, zM d M (((a : ℝ) / (r : ℝ) + β) - (a0' : ℝ) / (r : ℝ)) :=
          Finset.single_le_sum
            (f := fun a0' : ℕ => zM d M (((a : ℝ) / (r : ℝ) + β) - (a0' : ℝ) / (r : ℝ)))
            (fun _ _ => (zM_pos d M _).le) ha0_mem
        let k : ℤ := Int.ediv a (r : ℤ)
        have hdiv : (r : ℤ) * k + (a0 : ℤ) = a := by rw [ha0_cast]; exact Int.mul_ediv_add_emod a (r : ℤ)
        have hdiff_eq : ((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r : ℝ) - (k : ℝ) = β := by
          have hdivR : (r : ℝ) * (k : ℝ) + (a0 : ℝ) = (a : ℝ) := by exact_mod_cast hdiv
          field_simp [hrpos.ne']; linarith
        have hdist : distInt (((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r : ℝ)) ≤ |β| := by
          have := distInt_le_abs_sub (((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r : ℝ)) k
          rwa [hdiff_eq] at this
        have hz_ge : 1 / (1 + (M : ℝ) ^ d * |β|) ≤ zM d M (((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r : ℝ)) := by
          unfold zM
          apply div_le_div_of_nonneg_left zero_le_one
          · have : 0 ≤ (M : ℝ) ^ d * distInt (((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r : ℝ)) :=
              mul_nonneg (by positivity) (distInt_nonneg _)
            linarith
          · have := mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ d)
            linarith
        calc 1 / ((r : ℝ) * (1 + (M : ℝ) ^ d * |β|))
            = (1 / (r : ℝ)) * (1 / (1 + (M : ℝ) ^ d * |β|)) := (one_div_mul_one_div _ _).symm
          _ ≤ (1 / (r : ℝ)) * zM d M (((a : ℝ) / (r : ℝ) + β) - (a0 : ℝ) / (r : ℝ)) :=
                mul_le_mul_of_nonneg_left hz_ge (by positivity)
          _ ≤ (1 / (r : ℝ)) * ∑ a0' ∈ Finset.range r, zM d M (((a : ℝ) / (r : ℝ) + β) - (a0' : ℝ) / (r : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ _ := h1
      have hrpow_V : (r : ℝ) ^ (-(1 / (d : ℝ))) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) ≤
          (majV P M ((a : ℝ) / (r : ℝ) + β)) ^ (1 / (d : ℝ)) := by
        have h1 : (r : ℝ) ^ (-(1 / (d : ℝ))) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) =
            (1 / ((r : ℝ) * (1 + (M : ℝ) ^ d * |β|))) ^ (1 / (d : ℝ)) := by
          rw [one_div ((r : ℝ) * (1 + (M : ℝ) ^ d * |β|)), Real.inv_rpow (by positivity),
              Real.mul_rpow hrpos.le (by positivity), mul_inv,
              ← Real.rpow_neg hrpos.le, ← Real.rpow_neg (by positivity)]
        rw [h1]
        exact Real.rpow_le_rpow (by positivity) hV_ge (by positivity)
      have hr_eta : (r : ℝ) ^ η ≤ (Lnat : ℝ) ^ η * (M : ℝ) ^ η := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow hrpos.le (by exact_mod_cast hrL) hη.le
      have hM_eta : (M : ℝ) * (M : ℝ) ^ η = (M : ℝ) ^ (1 + η) := by
        rw [Real.rpow_add hMpos, Real.rpow_one]
      have hr_split : (r : ℝ) ^ (-(1 / (d : ℝ)) + η) = (r : ℝ) ^ η * (r : ℝ) ^ (-(1 / (d : ℝ))) := by
        rw [Real.rpow_add hrpos, mul_comm]
      calc ‖smoothKernel P M ((a : ℝ) / (r : ℝ) + β)‖
          ≤ CK * (M : ℝ) * (r : ℝ) ^ (-(1 / (d : ℝ)) + η) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ))) := hk
        _ = CK * (M : ℝ) * (r : ℝ) ^ η *
              ((r : ℝ) ^ (-(1 / (d : ℝ))) * (1 + (M : ℝ) ^ d * |β|) ^ (-(1 / (d : ℝ)))) := by rw [hr_split]; ring
        _ ≤ CK * (M : ℝ) * ((Lnat : ℝ) ^ η * (M : ℝ) ^ η) *
              (majV P M ((a : ℝ) / (r : ℝ) + β)) ^ (1 / (d : ℝ)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hr_eta (by positivity)) hrpow_V (by positivity) (by positivity)
        _ = C1 * (M : ℝ) ^ (1 + η) * (majV P M ((a : ℝ) / (r : ℝ) + β)) ^ (1 / (d : ℝ)) := by
              dsimp [C1]; rw [← hM_eta]; ring
    · have hzero : chi t * chi u = 0 := by
        by_cases htE : t ∈ E
        · have huE : u ∉ E := fun h => htu ⟨htE, h⟩
          have hcu : chi u = 0 := by dsimp [chi]; rw [fract1_eq_on_Ioc hu]; simp [huE]
          rw [hcu, mul_zero]
        · have hct : chi t = 0 := by dsimp [chi]; rw [fract1_eq_on_Ioc ht]; simp [htE]
          rw [hct, zero_mul]
      rw [hzero, zero_mul, zero_mul]
      have h1 : (0 : ℝ) ^ (1 / (d : ℝ)) = 0 := Real.zero_rpow (by positivity)
      rw [h1, mul_zero, zero_mul]
  -- Step 4: Apply Holder on μI.prod μI with p = d, q = d / (d - 1)
  have hholder : (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1,
        chi t * chi u * ‖smoothKernel P M (t - u)‖) ≤
      C1 * (M : ℝ) ^ (1 + η) *
        (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * majV P M (t - u)) ^ (1 / (d : ℝ)) *
        (μE * μE) ^ (1 - 1 / (d : ℝ)) := by
    let p : ℝ := (d : ℝ)
    let q : ℝ := (d : ℝ) / ((d : ℝ) - 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
      have hdne : (d : ℝ) ≠ 0 := by positivity
      have hd1ne : (d : ℝ) - 1 ≠ 0 := by linarith
      refine ⟨hd1, ?_⟩
      dsimp [p, q]
      field_simp [hdne, hd1ne]; ring
    have hq_inv : 1 / q = 1 - 1 / (d : ℝ) := by
      dsimp [q]
      have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have hd1ne : (d : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
        linarith
      field_simp [hdne, hd1ne]
    let fH : ℝ × ℝ → ℝ := fun z => (chi z.1 * chi z.2 * majV P M (z.1 - z.2)) ^ (1 / (d : ℝ))
    let gH : ℝ × ℝ → ℝ := fun z => (chi z.1 * chi z.2) ^ (1 - 1 / (d : ℝ))
    have hfH_nn : 0 ≤ᵐ[μI.prod μI] fH := Filter.Eventually.of_forall fun z =>
      Real.rpow_nonneg (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (majV_nonneg _ _ _)) _
    have hgH_nn : 0 ≤ᵐ[μI.prod μI] gH := Filter.Eventually.of_forall fun z =>
      Real.rpow_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) _
    -- Boundedness of majV for MemLp
    obtain ⟨BV, hBV⟩ : ∃ B : ℝ, ∀ t : ℝ, 0 ≤ majV P M t ∧ majV P M t ≤ B := by
      obtain ⟨t0, _, ht0⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
        (continuous_majV P M).continuousOn
      refine ⟨majV P M t0, fun t => ⟨majV_nonneg P M t, ?_⟩⟩
      have h1 : majV P M t = majV P M (Int.fract t) := by
        have ht : t = Int.fract t + (Int.floor t : ℝ) := by unfold Int.fract; ring
        conv_lhs => rw [ht]
        simpa using (majV_periodic P M).int_mul (Int.floor t) (Int.fract t)
      rw [h1]
      exact ht0 ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hfH_meas : Measurable fH :=
      (((hchi_meas.comp measurable_fst).mul (hchi_meas.comp measurable_snd)).mul
        ((continuous_majV P M).measurable.comp (measurable_fst.sub measurable_snd))).pow_const _
    have hgH_meas : Measurable gH :=
      ((hchi_meas.comp measurable_fst).mul (hchi_meas.comp measurable_snd)).pow_const _
    have hfH_lp : MemLp fH (ENNReal.ofReal p) (μI.prod μI) := by
      refine MemLp.of_bound hfH_meas.aestronglyMeasurable ((max BV 1) ^ (1 / (d : ℝ)))
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (majV_nonneg _ _ _)) _)]
      apply Real.rpow_le_rpow (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (majV_nonneg _ _ _)) _ (by positivity)
      have h1 : chi z.1 * chi z.2 ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
      have h2 : majV P M (z.1 - z.2) ≤ max BV 1 := le_trans (hBV _).2 (le_max_left _ _)
      calc chi z.1 * chi z.2 * majV P M (z.1 - z.2) ≤ 1 * max BV 1 := mul_le_mul h1 h2 (majV_nonneg _ _ _) zero_le_one
        _ = max BV 1 := one_mul _
    have hgH_lp : MemLp gH (ENNReal.ofReal q) (μI.prod μI) := by
      refine MemLp.of_bound hgH_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) _)]
      have h1 : chi z.1 * chi z.2 ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
      have hexp : 0 ≤ 1 - 1 / (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have : 1 / (d : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr this
        linarith
      exact Real.rpow_le_one (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) h1 hexp
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hfH_nn hgH_nn hfH_lp hgH_lp
    have hf_pow : ∀ z : ℝ × ℝ, fH z ^ p = chi z.1 * chi z.2 * majV P M (z.1 - z.2) := by
      intro z
      dsimp [fH, p]
      rw [← Real.rpow_mul (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (majV_nonneg _ _ _))]
      have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      rw [one_div_mul_cancel hdne, Real.rpow_one]
    have hg_pow : ∀ z : ℝ × ℝ, gH z ^ q = chi z.1 * chi z.2 := by
      intro z
      dsimp [gH]
      rw [← Real.rpow_mul (mul_nonneg (hchi_01 _).1 (hchi_01 _).1)]
      have hqpos : 0 < q := hpq.symm.pos
      have h1 : (1 - 1 / (d : ℝ)) * q = 1 := by
        rw [← hq_inv, one_div_mul_cancel hqpos.ne']
      rw [h1, Real.rpow_one]
    have hint_f : Integrable (fun z : ℝ × ℝ => chi z.1 * chi z.2 * majV P M (z.1 - z.2)) (μI.prod μI) := by
      have hmeas : Measurable (fun z : ℝ × ℝ => chi z.1 * chi z.2 * majV P M (z.1 - z.2)) :=
        ((hchi_meas.comp measurable_fst).mul (hchi_meas.comp measurable_snd)).mul
          ((continuous_majV P M).measurable.comp (measurable_fst.sub measurable_snd))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (max BV 1) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (majV_nonneg _ _ _))]
      have h1 : chi z.1 * chi z.2 ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
      exact le_trans (mul_le_mul h1 (le_trans (hBV _).2 (le_max_left _ _)) (majV_nonneg _ _ _) zero_le_one) (one_mul _).le
    have hint_g : Integrable (fun z : ℝ × ℝ => chi z.1 * chi z.2) (μI.prod μI) :=
      Integrable.of_bound ((hchi_meas.comp measurable_fst).mul (hchi_meas.comp measurable_snd)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1)]
          exact mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2)
    have hg_val : (∫ z : ℝ × ℝ, chi z.1 * chi z.2 ∂μI.prod μI) = μE * μE := by
      rw [integral_prod _ hint_g]
      have hchi_int_val : (∫ x in Set.Ioc (0 : ℝ) 1, chi x) = μE := by
        have h1 : (∫ x in Set.Ioc (0 : ℝ) 1, chi x) = ∫ x in Set.Ioc (0 : ℝ) 1, E.indicator (fun _ => (1 : ℝ)) x := by
          refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
          dsimp [chi, Set.indicator]; rw [fract1_eq_on_Ioc hx]
          by_cases hxE : x ∈ E
          · simp [hxE, hx]
          · simp [hxE]
        rw [h1, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hinner : ∀ t : ℝ, (∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u) = chi t * μE := fun t => by
        rw [integral_const_mul, hchi_int_val]
      have hrew : (∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1, chi (x, y).1 * chi (x, y).2) =
          ∫ x in Set.Ioc (0 : ℝ) 1, chi x * μE :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => hinner x)
      rw [hrew, integral_mul_const, hchi_int_val]
    have hker_cont : Continuous (smoothKernel P M) := by
      unfold smoothKernel
      refine cont_finset_sum _ fun n _ => continuous_const.mul ?_
      unfold eC
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))
    have hker_int : Integrable (fun z : ℝ × ℝ => chi z.1 * chi z.2 * ‖smoothKernel P M (z.1 - z.2)‖) (μI.prod μI) := by
      have hmeas : Measurable (fun z : ℝ × ℝ => chi z.1 * chi z.2 * ‖smoothKernel P M (z.1 - z.2)‖) :=
        ((hchi_meas.comp measurable_fst).mul (hchi_meas.comp measurable_snd)).mul
          (hker_cont.norm.measurable.comp (measurable_fst.sub measurable_snd))
      set BK := 3 * ((Finset.Icc (-(M : ℤ)) (2 * (M : ℤ))).card : ℝ)
      refine Integrable.of_bound hmeas.aestronglyMeasurable BK (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (norm_nonneg _))]
      have h1 : chi z.1 * chi z.2 ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
      have h2 : ‖smoothKernel P M (z.1 - z.2)‖ ≤ BK := by
        unfold smoothKernel
        calc ‖∑ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)), _‖
            ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)), ‖(wBump ((n : ℝ) / (M : ℝ)) : ℂ) * eC _‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.Icc (-(M : ℤ)) (2 * (M : ℤ)), (3 : ℝ) := by
                refine Finset.sum_le_sum fun n _ => ?_
                rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_of_nonneg (wBump_nonneg _)]
                exact wBump_le_three _
          _ = BK := by simp only [Finset.sum_const, nsmul_eq_mul, BK]; ring
      exact le_trans (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) (one_mul _).le
    have hfg_int : Integrable (fun z : ℝ × ℝ => C1 * (M : ℝ) ^ (1 + η) * (fH z * gH z)) (μI.prod μI) := by
      refine Integrable.of_bound
        (measurable_const.mul (hfH_meas.mul hgH_meas)).aestronglyMeasurable
        (C1 * (M : ℝ) ^ (1 + η) * (max BV 1) ^ (1 / (d : ℝ)))
        (Filter.Eventually.of_forall fun z => ?_)
      have hf_nn : 0 ≤ fH z := Real.rpow_nonneg (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (majV_nonneg _ _ _)) _
      have hg_nn : 0 ≤ gH z := Real.rpow_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) _
      have hf_le : fH z ≤ (max BV 1) ^ (1 / (d : ℝ)) := by
        dsimp [fH]
        apply Real.rpow_le_rpow (mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (majV_nonneg _ _ _)) _ (by positivity)
        have h1 : chi z.1 * chi z.2 ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
        have h2 : majV P M (z.1 - z.2) ≤ max BV 1 := le_trans (hBV _).2 (le_max_left _ _)
        exact le_trans (mul_le_mul h1 h2 (majV_nonneg _ _ _) zero_le_one) (one_mul _).le
      have hg_le : gH z ≤ 1 := by
        dsimp [gH]
        have h1 : chi z.1 * chi z.2 ≤ 1 := mul_le_one₀ (hchi_01 _).2 (hchi_01 _).1 (hchi_01 _).2
        have hexp : 0 ≤ 1 - 1 / (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
          have : 1 / (d : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr this
          linarith
        exact Real.rpow_le_one (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) h1 hexp
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hf_nn hg_nn))]
      have hfg_le : fH z * gH z ≤ (max BV 1) ^ (1 / (d : ℝ)) :=
        le_trans (mul_le_mul hf_le hg_le hg_nn (by positivity)) (mul_one _).le
      exact mul_le_mul_of_nonneg_left hfg_le (by positivity)
    have hae_le : (fun z : ℝ × ℝ => chi z.1 * chi z.2 * ‖smoothKernel P M (z.1 - z.2)‖) ≤ᵐ[μI.prod μI]
        fun z : ℝ × ℝ => C1 * (M : ℝ) ^ (1 + η) * (fH z * gH z) := by
      have hprod_res : μI.prod μI = (volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) :=
        Measure.prod_restrict _ _
      show ∀ᵐ z ∂μI.prod μI, chi z.1 * chi z.2 * ‖smoothKernel P M (z.1 - z.2)‖ ≤
        C1 * (M : ℝ) ^ (1 + η) * (fH z * gH z)
      rw [hprod_res, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      refine Filter.Eventually.of_forall fun z hz => ?_
      have h := hpw_maj z.1 hz.1 z.2 hz.2
      dsimp [fH, gH]; linarith
    calc (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * ‖smoothKernel P M (t - u)‖)
        = ∫ z : ℝ × ℝ, chi z.1 * chi z.2 * ‖smoothKernel P M (z.1 - z.2)‖ ∂μI.prod μI :=
            (integral_prod _ hker_int).symm
      _ ≤ ∫ z : ℝ × ℝ, C1 * (M : ℝ) ^ (1 + η) * (fH z * gH z) ∂μI.prod μI :=
            integral_mono_ae hker_int hfg_int hae_le
      _ = C1 * (M : ℝ) ^ (1 + η) * ∫ z : ℝ × ℝ, fH z * gH z ∂μI.prod μI := integral_const_mul _ _
      _ ≤ C1 * (M : ℝ) ^ (1 + η) *
            ((∫ z : ℝ × ℝ, fH z ^ p ∂μI.prod μI) ^ (1 / p) * (∫ z : ℝ × ℝ, gH z ^ q ∂μI.prod μI) ^ (1 / q)) :=
            mul_le_mul_of_nonneg_left hH (by positivity)
      _ = C1 * (M : ℝ) ^ (1 + η) *
            (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * majV P M (t - u)) ^ (1 / (d : ℝ)) *
            (μE * μE) ^ (1 - 1 / (d : ℝ)) := by
            simp_rw [hf_pow, hg_pow]
            rw [integral_prod _ hint_f, hg_val, hq_inv]
            dsimp only [p]
            ring
  -- Step 5: Combine hstep2, hholder, and hMaj, then raise to the d-th power and split cases
  have hmaj_bound :
      (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * majV P M (t - u)) ≤
        CV * ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE) := by
    convert hMaj M hM E hE_meas using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t =>
      integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
    dsimp only [chi]
    split_ifs <;> rfl
  have hcomb : (lam * μE) ^ 2 ≤
      (A.card : ℝ) * (C1 * (M : ℝ) ^ (1 + η)) *
        (CV * ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE)) ^ (1 / (d : ℝ)) *
        (μE * μE) ^ (1 - 1 / (d : ℝ)) := by
    have hV_int_nn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * majV P M (t - u) :=
      integral_nonneg fun t => integral_nonneg fun u => mul_nonneg (mul_nonneg (hchi_01 _).1 (hchi_01 _).1) (majV_nonneg _ _ _)
    have hrpow_le := Real.rpow_le_rpow hV_int_nn hmaj_bound (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    have h1 := le_trans hstep2 (mul_le_mul_of_nonneg_left hholder (Nat.cast_nonneg _))
    have h2 : (A.card : ℝ) * (C1 * (M : ℝ) ^ (1 + η) *
        (∫ t in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, chi t * chi u * majV P M (t - u)) ^ (1 / (d : ℝ)) *
        (μE * μE) ^ (1 - 1 / (d : ℝ))) ≤
        (A.card : ℝ) * (C1 * (M : ℝ) ^ (1 + η)) *
          (CV * ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE)) ^ (1 / (d : ℝ)) *
          (μE * μE) ^ (1 - 1 / (d : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hrpow_le (by positivity : (0 : ℝ) ≤ (A.card : ℝ) * (C1 * (M : ℝ) ^ (1 + η)))
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (mul_nonneg hμE_nn hμE_nn) (1 - 1 / (d : ℝ)))
      linarith
    exact le_trans h1 h2
  -- Raise hcomb to d-th power
  have hpow_d : lam ^ (2 * d) * μE ^ (2 * d) ≤
      (A.card : ℝ) ^ d * C3 * (M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) *
        ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE) * μE ^ (2 * d - 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hcomb d
    have hlhs : ((lam * μE) ^ 2) ^ d = lam ^ (2 * d) * μE ^ (2 * d) := by
      rw [← pow_mul, mul_pow]
    have hM_pow : ((M : ℝ) ^ (1 + η)) ^ d = (M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) := by
      rw [← Real.rpow_natCast ((M : ℝ) ^ (1 + η)) d, ← Real.rpow_mul hMpos.le]
      congr 1; ring
    have hV_pow : ((CV * ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE)) ^ (1 / (d : ℝ))) ^ d =
        CV * ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity)]
      have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      rw [one_div_mul_cancel hdne, Real.rpow_one]
    have hμ_pow : ((μE * μE) ^ (1 - 1 / (d : ℝ))) ^ d = μE ^ (2 * d - 2) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (mul_nonneg hμE_nn hμE_nn)]
      have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have hexp : (1 - 1 / (d : ℝ)) * (d : ℝ) = ((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        field_simp [hdne]
      rw [hexp, Real.rpow_natCast, ← sq, ← pow_mul]
      congr 1; omega
    have hrhs : ((A.card : ℝ) * (C1 * (M : ℝ) ^ (1 + η)) *
          (CV * ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE)) ^ (1 / (d : ℝ)) *
          (μE * μE) ^ (1 - 1 / (d : ℝ))) ^ d =
        (A.card : ℝ) ^ d * C3 * (M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) *
          ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE) * μE ^ (2 * d - 2) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hM_pow, hV_pow, hμ_pow]
      dsimp [C3]; ring
    rw [hlhs, hrhs] at h1
    exact h1
  -- Cancel μE ^ (2d - 2) > 0
  have hcancel : lam ^ (2 * d) * μE ^ 2 ≤
      (A.card : ℝ) ^ d * C3 * (M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) *
        ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE) := by
    have hsplit_μ : μE ^ (2 * d) = μE ^ 2 * μE ^ (2 * d - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit_μ, ← mul_assoc] at hpow_d
    exact le_of_mul_le_mul_right hpow_d (pow_pos hμE_pos _)
  -- Final case split: first term vs second term dominates, then d = 3 vs d = 4
  have hexp_A : (A.card : ℝ) ^ d * (A.card : ℝ) ^ (8 - 2 * d) =
      (A.card : ℝ) ^ (if d = 3 then 5 else 4) := by
    rw [← pow_add]
    congr 1
    have : d = 3 ∨ d = 4 := by omega
    rcases this with h3 | h4
    · simp [h3]
    · simp [h4]
  have hlam_8 : lam ^ 8 = lam ^ (2 * d) * lam ^ (8 - 2 * d) := by
    rw [← pow_add]; congr 1; omega
  have hlam_rem : lam ^ (8 - 2 * d) ≤ (A.card : ℝ) ^ (8 - 2 * d) :=
    pow_le_pow_left₀ hlam_pos.le hlam_le_A _
  have hM_exp_ok : (d : ℝ) * η + η ≤ ε := by
    dsimp [η]
    have hd4R : (d : ℝ) ≤ 4 := by exact_mod_cast hd4
    nlinarith
  by_cases hdom : (M : ℝ) ^ (-(d : ℝ) + η) * μE ≤ (M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2
  · -- Case 1: first term dominates
    have h1 : lam ^ (2 * d) * μE ^ 2 ≤
        2 * C3 * (A.card : ℝ) ^ d * (M : ℝ) ^ (1 + (d : ℝ) * η + η) * μE ^ 2 := by
      have hsum : (M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE ≤
          2 * ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2) := by linarith
      have hM_add : (M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) * (M : ℝ) ^ (1 - (d : ℝ) + η) =
          (M : ℝ) ^ (1 + (d : ℝ) * η + η) := by
        rw [← Real.rpow_add hMpos]; congr 1; ring
      calc lam ^ (2 * d) * μE ^ 2
          ≤ (A.card : ℝ) ^ d * C3 * (M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) *
              (2 * ((M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2)) :=
            le_trans hcancel (mul_le_mul_of_nonneg_left hsum (by positivity))
        _ = 2 * C3 * (A.card : ℝ) ^ d *
              ((M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) * (M : ℝ) ^ (1 - (d : ℝ) + η)) * μE ^ 2 := by ring
        _ = 2 * C3 * (A.card : ℝ) ^ d * (M : ℝ) ^ (1 + (d : ℝ) * η + η) * μE ^ 2 := by rw [hM_add]
    have h2 : lam ^ (2 * d) ≤ 2 * C3 * (A.card : ℝ) ^ d * (M : ℝ) ^ (1 + (d : ℝ) * η + η) :=
      le_of_mul_le_mul_right h1 (sq_pos_of_pos hμE_pos)
    have hM_fin : (M : ℝ) ^ (1 + (d : ℝ) * η + η) * ((M : ℝ) / (M : ℝ) ^ d) ≤ (M : ℝ) ^ ε := by
      have hrew : (M : ℝ) ^ (1 + (d : ℝ) * η + η) * ((M : ℝ) / (M : ℝ) ^ d) =
          (M : ℝ) ^ (2 - (d : ℝ) + (d : ℝ) * η + η) := by
        calc (M : ℝ) ^ (1 + (d : ℝ) * η + η) * ((M : ℝ) / (M : ℝ) ^ d)
            = (M : ℝ) ^ (1 + (d : ℝ) * η + η) * ((M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(d : ℝ))) := by
                rw [Real.rpow_one, Real.rpow_neg hMpos.le, Real.rpow_natCast, div_eq_mul_inv]
          _ = (M : ℝ) ^ ((1 + (d : ℝ) * η + η) + ((1 : ℝ) + -(d : ℝ))) := by
                rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos]
          _ = (M : ℝ) ^ (2 - (d : ℝ) + (d : ℝ) * η + η) := by congr 1; ring
      rw [hrew]
      have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have hC_le : 20 * C3 ≤ Ctot := le_max_right _ _
    calc lam ^ 8 * μE
        = lam ^ (2 * d) * lam ^ (8 - 2 * d) * μE := by rw [hlam_8]
      _ ≤ (2 * C3 * (A.card : ℝ) ^ d * (M : ℝ) ^ (1 + (d : ℝ) * η + η)) *
            (A.card : ℝ) ^ (8 - 2 * d) * (10 * (M : ℝ) / (M : ℝ) ^ d) := by
            refine mul_le_mul (mul_le_mul h2 hlam_rem (by positivity) (by positivity)) hμE_le_B hμE_nn (by positivity)
      _ = (20 * C3) * ((M : ℝ) ^ (1 + (d : ℝ) * η + η) * ((M : ℝ) / (M : ℝ) ^ d)) *
            ((A.card : ℝ) ^ d * (A.card : ℝ) ^ (8 - 2 * d)) := by ring
      _ ≤ Ctot * (M : ℝ) ^ ε * (A.card : ℝ) ^ (if d = 3 then 5 else 4) := by
            rw [hexp_A]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hC_le hM_fin (by positivity) hCtot_pos.le) (by positivity)
  · -- Case 2: second term dominates
    have hdom' : (M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 ≤ (M : ℝ) ^ (-(d : ℝ) + η) * μE := le_of_not_ge hdom
    have h1 : lam ^ (2 * d) * μE * μE ≤
        2 * C3 * (A.card : ℝ) ^ d * (M : ℝ) ^ ((d : ℝ) * η + η) * μE := by
      have hsum : (M : ℝ) ^ (1 - (d : ℝ) + η) * μE ^ 2 + (M : ℝ) ^ (-(d : ℝ) + η) * μE ≤
          2 * ((M : ℝ) ^ (-(d : ℝ) + η) * μE) := by linarith
      have hM_add : (M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) * (M : ℝ) ^ (-(d : ℝ) + η) =
          (M : ℝ) ^ ((d : ℝ) * η + η) := by
        rw [← Real.rpow_add hMpos]; congr 1; ring
      calc lam ^ (2 * d) * μE * μE
          = lam ^ (2 * d) * μE ^ 2 := by ring
        _ ≤ (A.card : ℝ) ^ d * C3 * (M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) *
              (2 * ((M : ℝ) ^ (-(d : ℝ) + η) * μE)) :=
            le_trans hcancel (mul_le_mul_of_nonneg_left hsum (by positivity))
        _ = 2 * C3 * (A.card : ℝ) ^ d *
              ((M : ℝ) ^ ((d : ℝ) + (d : ℝ) * η) * (M : ℝ) ^ (-(d : ℝ) + η)) * μE := by ring
        _ = 2 * C3 * (A.card : ℝ) ^ d * (M : ℝ) ^ ((d : ℝ) * η + η) * μE := by rw [hM_add]
    have h2 : lam ^ (2 * d) * μE ≤ 2 * C3 * (A.card : ℝ) ^ d * (M : ℝ) ^ ((d : ℝ) * η + η) :=
      le_of_mul_le_mul_right h1 hμE_pos
    have hM_fin : (M : ℝ) ^ ((d : ℝ) * η + η) ≤ (M : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hM1 hM_exp_ok
    have hC_le : 2 * C3 ≤ Ctot := by
      have : 2 * C3 ≤ 20 * C3 := by linarith
      exact le_trans this (le_max_right _ _)
    calc lam ^ 8 * μE
        = (lam ^ (2 * d) * μE) * lam ^ (8 - 2 * d) := by rw [hlam_8]; ring
      _ ≤ (2 * C3 * (A.card : ℝ) ^ d * (M : ℝ) ^ ((d : ℝ) * η + η)) * (A.card : ℝ) ^ (8 - 2 * d) :=
            mul_le_mul h2 hlam_rem (by positivity) (by positivity)
      _ = (2 * C3) * (M : ℝ) ^ ((d : ℝ) * η + η) * ((A.card : ℝ) ^ d * (A.card : ℝ) ^ (8 - 2 * d)) := by ring
      _ ≤ Ctot * (M : ℝ) ^ ε * (A.card : ℝ) ^ (if d = 3 then 5 else 4) := by
            rw [hexp_A]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hC_le hM_fin (by positivity) hCtot_pos.le) (by positivity)

theorem main :
    ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree →
      ∀ (x3 : ℝ), (0 : ℝ) < x3 →
        ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧
          ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 →
            ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,
              have x10 : ℝ → ℂ := fun (x10 : ℝ) =>
                ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);
              have x11 : Set ℝ :=
                {x11 : ℝ | ∃ (x12 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x6.sqrt ∧
                  ∃ (x13 : ℤ), |↑x12 * ↑x1.leadingCoeff * x11 - ↑x13| ≤ ↑x6.sqrt / ↑x6 ^ x1.natDegree};
              ∀ (x12 : ℕ),
                ((2 : ℝ) ^ x12) ^ (8 : ℕ) *
                  (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))).real
                    ({x13 : ℝ | (2 : ℝ) ^ x12 ≤ ‖x10 x13‖} ∩ x11) ≤
                  x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  intro P hP ε hε
  by_cases hd5 : 5 ≤ P.natDegree
  · refine ⟨10, by norm_num, fun M hM A hA j => ?_⟩
    have hK : ∀ t : ℝ, ∑ n ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑n) P) * ↑t) =
        K_sum P A t := fun t => (K_sum_eq P A t).symm
    dsimp only
    simp_rw [hK]
    exact high_deg_or_sparse_bound P hP ε hε M hM A hA j hd5
  · have hd4 : P.natDegree ≤ 4 := by omega
    obtain ⟨C, hCpos, hbound⟩ := weak_bound_d34 P hP hd4 ε hε
    refine ⟨C, hCpos, fun M hM A hA j => ?_⟩
    have hK : ∀ t : ℝ, ∑ n ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑n) P) * ↑t) =
        K_sum P A t := fun t => (K_sum_eq P A t).symm
    dsimp only
    simp_rw [hK]
    exact hbound M hM A hA j

end Task778e9724Aux

theorem Conjectures.Cuts.Task778e97240332484148026cd9 :
    (∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10); have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x6.sqrt ∧ ∃ (x13 : ℤ), |↑x12 * ↑x1.leadingCoeff * x11 - ↑x13| ≤ ↑x6.sqrt / ↑x6 ^ x1.natDegree}; ∀ (x12 : ℕ), ((2 : ℝ) ^ x12) ^ (8 : ℕ) * (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))).real ({x13 : ℝ | (2 : ℝ) ^ x12 ≤ ‖x10 x13‖} ∩ x11) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) :=
  Task778e9724Aux.main
