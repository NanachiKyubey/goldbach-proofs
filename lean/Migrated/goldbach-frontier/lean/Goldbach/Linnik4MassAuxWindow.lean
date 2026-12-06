import Goldbach.Linnik4MassAuxShell
import Goldbach.LinnikMassAuxFejer
import Goldbach.LinnikMassAuxVariance

/-!
# 4D: the dyadic window estimate on a measurable set

Port of `LinnikMassAuxWindow`. The original bounds `∫_shell |F|² |dirBlock|` through the step
variance on the shell. Only the measurability of the set and the pointwise comparison
`|F| ≤ 2 |stepError|` on it are used, so the set is arbitrary here.
-/

namespace Goldbach.Linnik4Mass

open Finset Linnik Filter MeasureTheory PowerSavingRankRange LinnikMass
open scoped Classical

noncomputable section

private lemma measurable_torusDist : Measurable torusDist := by
  have hr : Measurable (round : ℝ → ℤ) := by
    rw [show (round : ℝ → ℤ) = fun y => (⌊2*y⌋ + 1)/2 from funext round_eq_div]
    exact (measurable_of_countable (fun n : ℤ => (n+1)/2)).comp
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  exact (measurable_id.sub ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hr)).abs

private def width (k : ℕ) : ℝ := 1 / (2 : ℝ)^k

private def stepSet (d : ℕ) (t : ℝ) : Set ℝ :=
  {α | torusDist ((d : ℝ)*α) ≤ t}

private lemma measurableSet_stepSet (d : ℕ) (t : ℝ) : MeasurableSet (stepSet d t) :=
  measurableSet_le (measurable_torusDist.comp (measurable_const.mul measurable_id)) measurable_const

private lemma dirBlock_dyadic_bound (Z : ℕ) (y : ℝ) :
    ‖dirBlock Z y‖ ≤ ∑ k ∈ range (Nat.log 2 Z + 1),
      if torusDist y ≤ width k then 2 * (2 : ℝ)^k else 0 := by
  let K := Nat.log 2 Z
  let S := (range (K+1)).filter fun k => torusDist y ≤ width k
  have hS : S.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (by omega), (abs_sub_round y).trans (by norm_num [width])⟩⟩
  let k := S.max' hS
  have hk : k ∈ S := max'_mem _ _
  obtain ⟨hkR, hkw⟩ := mem_filter.mp hk
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hkR)
  have hbound := ps_interval_geom_of (Z : ℤ) Z y
  rw [← dirBlock_eq_intervalGeom] at hbound
  have hd : ‖dirBlock Z y‖ ≤ 2 * (2 : ℝ)^k := by
    by_cases h : k = K
    · have hZpow : Z < 2 ^ (K+1) := Nat.lt_pow_succ_log_self (by decide) Z
      have hZpow' : (Z : ℝ) < (2 : ℝ)^(K+1) := by exact_mod_cast hZpow
      rw [pow_succ, mul_comm] at hZpow'
      exact hbound.1.trans (h ▸ hZpow'.le)
    · have hnot : k+1 ∉ S := fun hmem => by
        have := le_max' S (k+1) hmem
        change k+1 ≤ k at this
        omega
      have hw : width (k+1) < torusDist y := lt_of_not_ge fun hle =>
        hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), hle⟩)
      have hw₀ : 0 < width (k+1) := by unfold width; positivity
      have hy := hw₀.trans hw
      have he : 1 / (2 * width (k+1)) = (2 : ℝ)^k := by
        unfold width
        rw [pow_succ]
        field_simp
      exact (hbound.2 hy).trans ((one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hw.le (by norm_num))).trans (by
          rw [he]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)))
  refine hd.trans ?_
  refine (show 2 * (2 : ℝ)^k = (if torusDist y ≤ width k then 2 * (2 : ℝ)^k else 0)
    from (if_pos hkw).symm).le.trans ?_
  exact single_le_sum (f := fun l => if torusDist y ≤ width l then 2 * (2 : ℝ)^l else 0)
    (fun l _ => by split_ifs <;> positivity) hkR

private lemma cutoff_mass_bound {X d : ℕ} {C t : ℝ} {S : Set ℝ} (hSm : MeasurableSet S)
    (hX : 3 ≤ X) (hd : 1 ≤ d)
    (hdX : d ≤ X) (hdt : (d : ℝ) / x X ≤ t) (hC : 0 < C)
    (hstep : ∀ H : ℕ, 1 ≤ H → d*H ≤ X →
      (∫ α, ‖stepError X d α * negativeBlock H ((d : ℝ)*α)‖ ^ 2 ∂haar) ≤ C*x X*H*L X^4)
    (hshell : ∀ α ∈ S, ‖F X α‖ ≤ 2 * ‖stepError X d α‖) :
    mass (S ∩ stepSet d t) (F X) ≤ 256*C*x X*L X^4*t := by
  let H := rankWindowLength X d t
  let E := S ∩ stepSet d t
  obtain ⟨hH, hprod, hrecip, hwidth⟩ := rankWindowLength_bounds (by omega : 0 < X) hd hdX t
  have hH₀ : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hx := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hE : MeasurableSet E := hSm.inter (measurableSet_stepSet _ _)
  have hcoef : 1 / (H : ℝ) ≤ 16*t := by
    apply (div_le_iff₀ hH₀).2
    simpa [max_eq_left hdt] using hrecip
  let v (α : ℝ) := stepError X d α * negativeBlock H ((d : ℝ)*α)
  have hv : Continuous v := by unfold v; fun_prop
  have hpoint (α : ℝ) (hα : α ∈ E) : ‖F X α‖ ^ 2 ≤ (16 / (H : ℝ)^2) * ‖v α‖ ^ 2 := by
    have hnear : torusDist ((d : ℝ)*α) ≤ t := hα.2
    have hneg : (H : ℝ)/2 ≤ ‖negativeBlock H ((d : ℝ)*α)‖ := by
      apply negativeBlock_norm_lower
      by_cases h : H = 1
      · exact Or.inl h
      · exact Or.inr ((mul_le_mul_of_nonneg_left hnear hH₀.le).trans (hwidth (by omega)))
    have hm : ‖F X α‖ * (H : ℝ) ≤ 4 * ‖v α‖ := by
      dsimp only [v]
      rw [norm_mul]
      nlinarith only [mul_le_mul_of_nonneg_right (hshell α hα.1) hH₀.le,
        mul_le_mul_of_nonneg_left hneg (norm_nonneg (stepError X d α))]
    have hm' := (le_div_iff₀ hH₀).2 hm
    calc
      _ ≤ (4 * ‖v α‖ / (H : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm' 2
      _ = _ := by ring
  calc
    mass E (F X) ≤ ∫ α in E, (16 / (H : ℝ)^2) * ‖v α‖ ^ 2 ∂haar :=
      integral_mono_ae (integrable_haar_restrict ((continuous_F X).norm.pow 2) E)
        (integrable_haar_restrict (continuous_const.mul (hv.norm.pow 2)) E)
        ((ae_restrict_mem hE).mono hpoint)
    _ ≤ ∫ α, (16 / (H : ℝ)^2) * ‖v α‖ ^ 2 ∂haar :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ => by positivity)
        (integrable_haar (continuous_const.mul (hv.norm.pow 2)))
    _ ≤ (16 / (H : ℝ)^2) * (C*x X*H*L X^4) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hstep H hH hprod) (by positivity)
    _ = (16*C*x X*L X^4) * (1 / (H : ℝ)) := by field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ 16*C*x X*L X^4 by positivity)
      nlinarith only [h]

private lemma log_levels_le {X Z : ℕ} (hX : 3 ≤ X) (hZ : 1 ≤ Z) (hZX : Z ≤ X) :
    ((Nat.log 2 Z + 1 : ℕ) : ℝ) ≤ 2 * L X := by
  have hr : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ
  have hx := one_le_x_of_three hX
  have hZX' : (Z : ℝ) ≤ x X := Nat.cast_le.mpr hZX
  have hlog := Real.log_le_log hr (show (Z : ℝ) ≤ 2*x X by linarith)
  have htwo : (1 : ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnat := Real.natLog_le_logb Z 2
  rw [Real.logb] at hnat
  norm_num only [Nat.cast_ofNat] at hnat
  have hle : Real.log (2*x X) / Real.log 2 ≤ 2 * Real.log (2*x X) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
    nlinarith only [htwo, mul_nonneg (Real.log_nonneg (show 1 ≤ 2*x X by linarith))
      (show 0 ≤ Real.log 2 - 1/2 by linarith)]
  have h := (hnat.trans (div_le_div_of_nonneg_right hlog (by linarith))).trans hle
  push_cast
  unfold L
  linarith only [h]

/-- The weighted integral of `|dirBlock|` over a measurable set on which `|F| ≤ 2 |stepError|`. -/
lemma set_dirBlock_bound {X Z d : ℕ} {C : ℝ} {S : Set ℝ} (hSm : MeasurableSet S)
    (hX : 3 ≤ X) (hZ : 1 ≤ Z) (hZX : Z ≤ X)
    (hd : 1 ≤ d) (hdprod : Z*d ≤ X) (hC : 0 < C)
    (hstep : ∀ H : ℕ, 1 ≤ H → d*H ≤ X →
      (∫ α, ‖stepError X d α * negativeBlock H ((d : ℝ)*α)‖ ^ 2 ∂haar) ≤ C*x X*H*L X^4)
    (hshell : ∀ α ∈ S, ‖F X α‖ ≤ 2 * ‖stepError X d α‖) :
    (∫ α in S, ‖F X α‖ ^ 2 * ‖dirBlock Z ((d : ℝ)*α)‖ ∂haar) ≤ 1024*C*x X*L X^5 := by
  let K := Nat.log 2 Z
  let T (k : ℕ) := stepSet d (width k)
  let v (α : ℝ) := ‖F X α‖ ^ 2
  let G (k : ℕ) := (T k).indicator (fun α => 2 * (2 : ℝ)^k * v α)
  have hv : Continuous v := (continuous_F X).norm.pow 2
  have hint (k : ℕ) : Integrable (G k) (haar.restrict S) :=
    (integrable_haar_restrict (continuous_const.mul hv) _).indicator (measurableSet_stepSet _ _)
  have hdX : d ≤ X := (Nat.le_mul_of_pos_left _ hZ).trans hdprod
  have hx := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hdt (k : ℕ) (hk : k ∈ range (K+1)) : (d : ℝ) / x X ≤ width k := by
    have hk' : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk').trans
      (Nat.pow_log_le_self 2 (by omega : Z ≠ 0))
    have hpow' : (2 : ℝ)^k ≤ (Z : ℝ) := by exact_mod_cast hpow
    have hmul : (Z : ℝ) * d ≤ x X := by unfold x; exact_mod_cast hdprod
    have hZr : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
    calc
      _ ≤ 1 / (Z : ℝ) := by
        apply (div_le_div_iff₀ hx hZr).2
        linarith only [hmul]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) hpow'
  calc
    _ ≤ ∫ α in S, ∑ k ∈ range (K+1), G k α ∂haar := by
      refine integral_mono (integrable_haar_restrict (by fun_prop) _)
        (integrable_finsetSum _ (fun k _ => hint k)) fun α => ?_
      have hy := mul_le_mul_of_nonneg_left (dirBlock_dyadic_bound Z ((d : ℝ)*α)) (sq_nonneg ‖F X α‖)
      refine hy.trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : α ∈ T k
      · have ht : torusDist ((d : ℝ)*α) ≤ width k := h
        dsimp only [G, v]
        rw [if_pos ht, Set.indicator_of_mem h, mul_comm]
      · have ht : ¬ torusDist ((d : ℝ)*α) ≤ width k := h
        dsimp only [G]
        rw [if_neg ht, Set.indicator_of_notMem h, mul_zero]
    _ = ∑ k ∈ range (K+1), 2 * (2 : ℝ)^k * mass (S ∩ T k) (F X) := by
      rw [integral_finsetSum _ (fun k _ => hint k)]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [G]
      rw [integral_indicator (measurableSet_stepSet _ _), Measure.restrict_restrict
        (measurableSet_stepSet _ _), Set.inter_comm, integral_const_mul]
      rfl
    _ ≤ ∑ _k ∈ range (K+1), 512*C*x X*L X^4 := by
      refine sum_le_sum fun k hk => ?_
      calc
        _ ≤ 2*(2 : ℝ)^k * (256*C*x X*L X^4*width k) :=
          mul_le_mul_of_nonneg_left
            (cutoff_mass_bound hSm hX hd hdX (hdt k hk) hC hstep hshell) (by positivity)
        _ = _ := by unfold width; field_simp; ring
    _ = ((K+1 : ℕ) : ℝ) * (512*C*x X*L X^4) := by rw [sum_const, nsmul_eq_mul, card_range]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (log_levels_le hX hZ hZX)
        (show 0 ≤ 512*C*x X*L X^4 by positivity)
      nlinarith only [h]

end
end Goldbach.Linnik4Mass
