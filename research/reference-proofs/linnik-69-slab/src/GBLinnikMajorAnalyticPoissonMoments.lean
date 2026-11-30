import GBLinnikMajorAnalyticActualWindow
import GBLinnikMajorAnalyticWindowMoment
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticPoissonMoments
noncomputable section
set_option maxHeartbeats 800000

def K (x : ℝ) : ℝ := 4/(4+x^2)
def mass (T : ℝ) : ℝ := (∫ r : ℝ, K r * Real.exp (-2*|r|/T))/(2*Real.pi)
def f (n : ℕ) (x : ℝ) : ℝ := |x|^n * Real.exp (-2*|x|)

lemma K_nonneg (x : ℝ) : 0 ≤ K x := by unfold K; positivity
lemma K_le_one (x : ℝ) : K x ≤ 1 := by
  unfold K
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg x]
lemma K_cont : Continuous K := by
  unfold K
  exact (continuous_const : Continuous (fun _ : ℝ => (4:ℝ))).div
    (by fun_prop : Continuous (fun x : ℝ => 4+x^2)) (fun x => by positivity)

lemma pair_power {n : ℕ} (hn : n=0 ∨ n=2 ∨ n=4) (x y : ℝ) :
    2*|x|^n ≤ |x+y|^n+|x-y|^n := by
  rcases hn with rfl | rfl | rfl
  · norm_num
  · simp only [sq_abs]; nlinarith [sq_nonneg y]
  · simp only [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]
    nlinarith only [sq_nonneg (x*y),sq_nonneg (y^2)]

lemma symmetrize {n : ℕ} (hn : n=0 ∨ n=2 ∨ n=4) (x y : ℝ) :
    2 * Real.exp (-2*|y|) * f n x ≤ f n (x+y)+f n (x-y) := by
  have h₁ : Real.exp (-2*|x|) * Real.exp (-2*|y|) ≤ Real.exp (-2*|x+y|) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [abs_add_le x y]
  have h₂ : Real.exp (-2*|x|) * Real.exp (-2*|y|) ≤ Real.exp (-2*|x-y|) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [abs_sub x y]
  have h₃ := mul_le_mul_of_nonneg_right (pair_power hn x y)
    (show 0 ≤ Real.exp (-2*|x|) * Real.exp (-2*|y|) by positivity)
  have h₄ := add_le_add (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (abs_nonneg (x+y)) n))
    (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (abs_nonneg (x-y)) n))
  unfold f
  convert h₃.trans (by simpa only [add_mul] using h₄) using 1 <;> ring

lemma f_cont (n : ℕ) : Continuous (f n) := by unfold f; fun_prop
lemma f_nonneg (n : ℕ) (x : ℝ) : 0 ≤ f n x := by unfold f; positivity

lemma f_integrable (n : ℕ) : Integrable (f n) := by
  have hpos : IntegrableOn (f n) (Ioi 0) := by
    have hp : IntegrableOn (fun t : ℝ => t^n * Real.exp (-2*t)) (Ioi 0) := by
      simpa only [Real.rpow_natCast,Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(n:ℝ)) (p:=1)
          (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num) (by norm_num : (0:ℝ)<2))
    refine hp.congr (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro t ht
    simp [f,abs_of_pos (show 0<t from ht)]
  have hneg : IntegrableOn (f n) (Iic 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    have heq : f n ∘ (Neg.neg : ℝ → ℝ) = f n := by
      funext x; simp [Function.comp_def,f,abs_neg]
    rw [heq]
    simpa [integrableOn_Ici_iff_integrableOn_Ioi] using hpos
  have h := hneg.union hpos
  rwa [Iic_union_Ioi,integrableOn_univ] at h

lemma f_integral (n : ℕ) : (∫ x, f n x) = (n.factorial:ℝ)/2^n := by
  have hp := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(n:ℝ)+1)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num : (0:ℝ)<2)
  rw [add_sub_cancel_right] at hp
  simp only [Real.rpow_natCast, ← Nat.cast_succ] at hp
  rw [Nat.cast_succ,Real.Gamma_nat_eq_factorial] at hp
  have hpos : (∫ t in Ioi (0:ℝ), f n t) =
      (1/2:ℝ)^(n+1)*(n.factorial:ℝ) := by
    rw [← hp]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp [f,abs_of_pos (show 0<t from ht),neg_mul]
  have hneg : (∫ t in Iic (0:ℝ), f n t) = ∫ t in Ioi (0:ℝ), f n t := by
    have h := integral_comp_neg_Iic 0 (f n)
    simpa [f,integral_Ici_eq_integral_Ioi] using h
  have hi := f_integrable n
  rw [← integral_add_compl measurableSet_Iic hi, compl_Iic,hneg,hpos,pow_succ,one_div,inv_pow]
  ring

lemma scale_integrable (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t => f n (t/T)) := by
  simpa only [div_eq_mul_inv] using
    (integrable_comp_mul_right_iff (f n) (inv_ne_zero hT.ne')).mpr (f_integrable n)

lemma scale_integral (n : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ t, f n (t/T)) = T * ((n.factorial:ℝ)/2^n) := by
  simp_rw [div_eq_mul_inv]
  rw [Measure.integral_comp_mul_right,inv_inv,abs_of_pos hT,smul_eq_mul,f_integral,div_eq_mul_inv]

lemma mul_K_integrable {F : ℝ → ℝ} (hF : Integrable F) (γ : ℝ) :
    Integrable (fun t => K (t-γ)*F t) := by
  refine hF.norm.mono' ((K_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
    hF.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  change ‖K (t-γ)*F t‖ ≤ ‖F t‖
  rw [norm_mul,Real.norm_of_nonneg (K_nonneg (t-γ))]
  exact mul_le_of_le_one_left (norm_nonneg _) (K_le_one _)

lemma shifted_moment {n : ℕ} (hn : n=0 ∨ n=2 ∨ n=4) {T : ℝ} (hT : 0<T) (γ : ℝ) :
    (2*Real.pi*mass T) * f n (γ/T) ≤ ∫ t, K (t-γ)*f n (t/T) := by
  let F (t : ℝ) := K (t-γ)*f n (t/T)
  let A (r : ℝ) := K r*f n ((γ+r)/T)
  let B (r : ℝ) := K r*f n ((γ-r)/T)
  have hF : Integrable F := mul_K_integrable (scale_integrable _ hT) _
  have hAeq : A = fun r => F (r+γ) := by
    funext r
    simp [A,F,add_comm γ r]
  have hBeq : B = fun r => A (-r) := by
    funext r
    simp [A,B,K,sub_eq_add_neg]
  have hA : Integrable A := by
    rw [hAeq]
    exact hF.comp_add_right γ
  have hB : Integrable B := by
    rw [hBeq]
    change Integrable (A ∘ (Neg.neg : ℝ → ℝ))
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hA
  have hAint : (∫ r, A r) = ∫ t, F t := by
    rw [hAeq,integral_add_right_eq_self]
  have hBint : (∫ r, B r) = ∫ t, A t := by
    rw [hBeq,integral_neg_eq_self A volume]
  let P (r : ℝ) := K r * Real.exp (-2*|r|/T)
  have hP : Integrable P := by
    have h := mul_K_integrable (scale_integrable 0 hT) 0
    convert h using 1
    funext r
    simp only [P,f,abs_div,abs_of_pos hT,sub_zero,pow_zero,one_mul]
    congr 2
    ring
  have hle : (∫ r, (2*f n (γ/T))*P r) ≤ ∫ r, A r + B r := by
    apply integral_mono (hP.const_mul _) (hA.add hB)
    intro r
    have hr := symmetrize hn (γ/T) (r/T)
    rw [← add_div,← sub_div,abs_div,abs_of_pos hT,← mul_div_assoc] at hr
    have hh := mul_le_mul_of_nonneg_left hr (K_nonneg r)
    dsimp [A,B,P]
    convert hh using 1 <;> ring
  rw [integral_const_mul,integral_add hA hB,hAint,hBint,hAint] at hle
  unfold mass
  change (2*Real.pi*((∫ r, P r)/(2*Real.pi)))*f n (γ/T) ≤ ∫ t, F t
  field_simp [Real.pi_ne_zero]
  linarith only [hle]

lemma row_raw_moment {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    {n : ℕ} (hn : n=0 ∨ n=2 ∨ n=4) {T : ℝ} (hT : 0 < T) (L d : ℝ)
    (hrow : ∀ t : ℝ, ∑ i ∈ S, K (t-γ i) ≤ L+d*(t/T)^2) :
    (2*Real.pi*mass T)*(∑ i ∈ S, f n (γ i/T)) ≤
      T*(L*((n.factorial:ℝ)/2^n) + d*(((n+2).factorial:ℝ)/2^(n+2))) := by
  have hI (i : ι) : Integrable (fun t => K (t-γ i)*f n (t/T)) :=
    mul_K_integrable (scale_integrable n hT) _
  have hP (t : ℝ) : (L+d*(t/T)^2)*f n (t/T) =
      L*f n (t/T) + d*f (n+2) (t/T) := by
    unfold f
    rw [pow_add,sq_abs]
    ring
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ S, ∫ t, K (t-γ i)*f n (t/T) :=
      Finset.sum_le_sum fun i _ => shifted_moment hn hT _
    _ = ∫ t, ∑ i ∈ S, K (t-γ i)*f n (t/T) := by
      rw [integral_finsetSum _ (fun i _ => hI i)]
    _ ≤ ∫ t, L*f n (t/T)+d*f (n+2) (t/T) := by
      apply integral_mono (integrable_finsetSum S (fun i _ => hI i))
        (((scale_integrable n hT).const_mul _).add ((scale_integrable (n+2) hT).const_mul _))
      intro t
      simp only [Pi.add_apply]
      rw [← hP,← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow t) (f_nonneg _ _)
    _ = _ := by
      rw [integral_add ((scale_integrable n hT).const_mul _) ((scale_integrable (n+2) hT).const_mul _)]
      simp only [integral_const_mul,scale_integral _ hT]
      ring

end
end GBLinnikMajorAnalyticPoissonMoments
#print axioms GBLinnikMajorAnalyticPoissonMoments.row_raw_moment
