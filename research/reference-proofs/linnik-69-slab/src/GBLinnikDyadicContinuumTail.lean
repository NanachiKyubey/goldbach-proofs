import GBLinnikMajorAnalyticCompactTransfer
import GBLinnikMajorAnalyticCompactUniform

open Real Complex MeasureTheory Set
noncomputable section
namespace GBLinnikDyadicContinuumTail
open GBLinnikMajorAnalyticLaplace (step numerator sine_expansion exp_add_step exp_sub_step)
open GBLinnikMajorAnalyticCompactTransfer (main)
open GBLinnikMajorAnalyticFourierTransfer (osc)
local notation "E" => Complex.exp

private theorem compact_laplace_nonzero (z : ℂ) (h0 : z≠0)
    (hp : z+step≠0) (hm : z-step≠0) :
    (∫ x in (0:ℝ)..1, E (z*(x:ℂ))*((Real.sin (Real.pi*x)^2:ℝ):ℂ)) =
      (2*(Real.pi:ℂ)^2*numerator z)/(z*((z+step)*(z-step))) := by
  have he (x : ℝ) : E (z*(x:ℂ))*((Real.sin (Real.pi*x)^2:ℝ):ℂ) =
      E (z*(x:ℂ))/2 - E ((z+step)*(x:ℂ))/4 - E ((z-step)*(x:ℂ))/4 := by
    rw [sine_expansion]
    have ha : (z+step)*(x:ℂ) = z*(x:ℂ)+step*(x:ℂ) := by ring
    have hb : (z-step)*(x:ℂ) = z*(x:ℂ)+ -(step*(x:ℂ)) := by ring
    rw [ha,hb,Complex.exp_add,Complex.exp_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub]
  simp only [intervalIntegral.integral_div]
  rw [integral_exp_mul_complex h0,integral_exp_mul_complex hp,integral_exp_mul_complex hm]
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,
    exp_add_step,exp_sub_step,numerator]
  field_simp
  unfold step
  linear_combination -16*(Real.pi:ℂ)^2*(E z-1)*Complex.I_sq
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem main_eq_kernel {t : ℝ} (ht : 16 ≤ |t|) :
    main t = GBLinnikLaplaceTail.kernel 0 (-t) := by
  let z : ℂ := step * (t:ℂ)
  have hz : GBLinnikLaplaceTail.u 0 (-t) = z := by
    unfold GBLinnikLaplaceTail.u z step
    push_cast
    ring
  have hc : GBLinnikLaplaceTail.c = step := by unfold GBLinnikLaplaceTail.c step; push_cast; rfl
  have h := GBLinnikLaplaceTail.denom 0 (-t) (by simpa using ht)
  rw [hz,hc,abs_neg] at h
  have hpos : 0<(2*Real.pi)^3 * |t| *(|t|^2-1) := by
    have h₀ : 0 < |t| := by linarith
    have h₁ : 0 < |t|^2-1 := by nlinarith [mul_le_mul ht ht (by norm_num : (0:ℝ)≤16) h₀.le]
    positivity
  have hn : z*(z+step)*(z-step)≠0 := norm_pos_iff.mp (hpos.trans_le h)
  have hp := mul_ne_zero_iff.mp hn
  have hl := mul_ne_zero_iff.mp hp.1
  unfold main
  have he (x : ℝ) : ((Real.sin (Real.pi*x)^2:ℝ):ℂ)*osc (t*x) =
      E (z*(x:ℂ))*((Real.sin (Real.pi*x)^2:ℝ):ℂ) := by
    unfold osc z
    push_cast
    rw [mul_assoc,mul_comm]
  simp_rw [he]
  rw [compact_laplace_nonzero z hl.1 hl.2 hp.2]
  unfold GBLinnikLaplaceTail.kernel numerator
  rw [hz,hc]
  push_cast
  rw [mul_assoc z (z+step) (z-step)]

theorem main_decay {t : ℝ} (ht : 16 ≤ |t|) :
    ‖main t‖≤GBLinnikLaplaceTail.coeff 0/ |t|^3 := by
  rw [main_eq_kernel ht]
  simpa only [abs_neg] using GBLinnikLaplaceTail.kernel_le 0 (-t) (by simpa using ht)

theorem kernel_tail_signed (R e : ℝ) (hR : 16≤R) (he : |e|=1) :
    IntegrableOn (fun x => ‖main (e*x)‖^2) (Ioi R) ∧
    (∫ x in Ioi R, ‖main (e*x)‖^2) ≤ (GBLinnikLaplaceTail.coeff 0)^2/(5*R^5) := by
  have hR0 : 0<R := by linarith
  let c := GBLinnikLaplaceTail.coeff 0
  have hM : Continuous (fun x : ℝ => ‖main (e*x)‖^2) := (GBLinnikMajorAnalyticCompactUniform.main_continuous.comp (continuous_const.mul continuous_id)).norm.pow 2
  have hI : IntegrableOn (fun x : ℝ => c^2*x^(-6:ℝ)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-6:ℝ)< -1) hR0).const_mul _
  have hi (x : ℝ) (hx : x∈Ioi R) : ‖main (e*x)‖^2≤c^2*x^(-6:ℝ) := by
    have hx₀ : 0<x := hR0.trans hx
    have ht : 16 ≤ |e*x| := by rw [abs_mul,he,one_mul,abs_of_pos hx₀]; exact hR.trans hx.le
    have hh := pow_le_pow_left₀ (norm_nonneg _) (main_decay ht) 2
    rw [abs_mul,he,one_mul,abs_of_pos hx₀,div_pow,← pow_mul] at hh
    rw [Real.rpow_neg hx₀.le]
    norm_num [div_eq_mul_inv] at hh ⊢
    exact hh
  have hS : IntegrableOn (fun x => ‖main (e*x)‖^2) (Ioi R) := by
    apply hI.mono' hM.aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall (fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hi x hx)
  refine ⟨hS,?_⟩
  apply (setIntegral_mono_on hS hI measurableSet_Ioi hi).trans_eq
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-6:ℝ)< -1) hR0]
  norm_num [show (-6:ℝ)+1 = -(5:ℝ) by norm_num,Real.rpow_neg hR0.le]
  field_simp
  rfl

theorem kernel_tail_positive (R : ℝ) (hR : 16≤R) :
    IntegrableOn (fun x => ‖main x‖^2) (Ioi R) ∧
    (∫ x in Ioi R, ‖main x‖^2) ≤ (GBLinnikLaplaceTail.coeff 0)^2/(5*R^5) := by
  simpa only [one_mul] using kernel_tail_signed R 1 hR (by norm_num)

theorem kernel_tail_negative (R : ℝ) (hR : 16≤R) :
    IntegrableOn (fun x => ‖main x‖^2) (Iio (-R)) ∧
    (∫ x in Iio (-R), ‖main x‖^2) ≤ (GBLinnikLaplaceTail.coeff 0)^2/(5*R^5) := by
  obtain ⟨hi,h⟩ := kernel_tail_signed R (-1) hR (by norm_num)
  simp only [neg_one_mul] at hi h
  constructor
  · rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    have hmap : (fun x : ℝ => -x) ⁻¹' Iio (-R) = Ioi R := by ext x; change -x < -R ↔ R < x; exact neg_lt_neg_iff
    rwa [hmap]
  · rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    exact h

theorem physical_kernel_tail (R N e : ℝ) (hR : 16≤R) (hN : 0<N) (he : |e|=1) :
    (∫ β in Ioi (R/N), ‖(N:ℂ)*main (e*(N*β))‖^2) ≤
      N*(GBLinnikLaplaceTail.coeff 0)^2/(5*R^5) := by
  simp_rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hN.le,mul_pow]
  rw [integral_const_mul,integral_comp_mul_left_Ioi (fun t : ℝ => ‖main (e*t)‖^2) (R/N) hN,
    show N*(R/N)=R by field_simp,smul_eq_mul]
  have h := (kernel_tail_signed R e hR he).2
  have hb := mul_le_mul_of_nonneg_left h hN.le
  convert hb using 1
  · field_simp
  · ring

theorem physical_kernel_tail_integrable (R N e : ℝ) (hR : 16≤R) (hN : 0<N) (he : |e|=1) :
    IntegrableOn (fun β => ‖(N:ℂ)*main (e*(N*β))‖^2) (Ioi (R/N)) := by
  have h := (kernel_tail_signed R e hR he).1
  have hInv : N*(R/N)=R := by field_simp
  have h' := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => ‖main (e*t)‖^2) (R/N) hN).mpr
    (by rwa [hInv])
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hN.le,mul_pow]
  exact h'.const_mul _

theorem physical_two_sided (R N : ℝ) (hR : 16≤R) (hN : 0<N) :
    IntegrableOn (fun β => ‖(N:ℂ)*main (N*β)‖^2) {β | R/N < |β|} ∧
    (∫ β in {β | R/N < |β|}, ‖(N:ℂ)*main (N*β)‖^2) ≤
      2*N*(GBLinnikLaplaceTail.coeff 0)^2/(5*R^5) := by
  let f (β : ℝ) := ‖(N:ℂ)*main (N*β)‖^2
  let r := R/N
  have hr : 0≤r := by unfold r; positivity
  have hset : {β : ℝ | R/N < |β|} = Iio (-r) ∪ Ioi r := by
    ext x
    change r < |x| ↔ x < -r ∨ r < x
    rw [lt_abs]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  have hi := physical_kernel_tail_integrable R N 1 hR hN (by norm_num)
  have hi' := physical_kernel_tail_integrable R N (-1) hR hN (by norm_num)
  have hiP : IntegrableOn f (Ioi r) := by simpa only [one_mul] using hi
  have hiM : IntegrableOn f (Iio (-r)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    have hmap : (fun x : ℝ => -x) ⁻¹' Iio (-r) = Ioi r := by
      ext x; change -x < -r ↔ r < x; exact neg_lt_neg_iff
    rw [hmap]
    simpa only [Function.comp_def,f,mul_neg,neg_one_mul] using hi'
  rw [hset]
  refine ⟨hiM.union hiP,?_⟩
  have hdis : Disjoint (Iio (-r)) (Ioi r) := Set.disjoint_left.mpr (by
    intro x hx hy
    exact (not_lt_of_ge (show -r≤r by linarith)) (hy.trans hx))
  change (∫ β in Iio (-r) ∪ Ioi r, f β)≤_
  rw [setIntegral_union hdis measurableSet_Ioi hiM hiP]
  have hM := physical_kernel_tail R N (-1) hR hN (by norm_num)
  have hP := physical_kernel_tail R N 1 hR hN (by norm_num)
  have hh : (∫ β in Iio (-r), f β) = ∫ β in Ioi r, ‖(N:ℂ)*main ((-1:ℝ)*(N*β))‖^2 := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp only [f,mul_neg,neg_one_mul]
  rw [hh]
  have hP' : (∫ β in Ioi r, f β)≤N*(GBLinnikLaplaceTail.coeff 0)^2/(5*R^5) := by simpa only [one_mul] using hP
  exact (add_le_add hM hP').trans_eq (by ring)

#print axioms main_eq_kernel
#print axioms main_decay
#print axioms kernel_tail_negative
#print axioms physical_kernel_tail
#print axioms physical_two_sided
end GBLinnikDyadicContinuumTail
