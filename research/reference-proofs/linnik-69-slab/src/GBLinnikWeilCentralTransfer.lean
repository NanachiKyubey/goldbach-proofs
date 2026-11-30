import GBLinnikWeilIntegralGrid
import GBLinnikWeilCentralGrid
import GBLinnikWeilSmallRowSum

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace GBLinnikWeilCentralTransfer
open GBLinnikWeilCentralGrid GBLinnikMinorWeilCos GBLinnikWeilTailMassNumerical

theorem conv_swap {U : ℝ} (t : ℝ) :
    conv U t = (∫ x, G U x * W (t-x))/(2*Real.pi) := by
  unfold conv
  congr 1
  have h := integral_sub_left_eq_self (fun x : ℝ => W x * G U (t-x)) volume t
  exact h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [sub_sub_cancel,mul_comm])))

theorem transfer {ι : Type*} {U c α L : ℝ}
    (hU : 0≤U) (hc : 0≤c) (hα : 0≤α) (_hL : 0≤L)
    (γ m : ι → ℝ) (hm : ∀ i, 0≤m i) (R : ℝ → ℝ)
    (hiR : Integrable (fun x => G U x * R x))
    (hmajor : ∀ t, G U t ≤ c*W t+α*conv U t)
    (hrow : ∀ (Z : Finset ι) t, (∑ i ∈ Z, m i * W (γ i-t)) ≤ L*R t) :
    Summable (fun i => m i*G U (γ i)) ∧
    (∑' i, m i*G U (γ i)) ≤ L*(c*R 0 + α*(∫ x, G U x*R x)/(2*Real.pi)) := by
  have hfinite (Z : Finset ι) :
      (∑ i ∈ Z, m i * G U (γ i)) ≤ L*(c*R 0 + α*(∫ x, G U x*R x)/(2*Real.pi)) := by
    have hW : (∑ i ∈ Z, m i * W (γ i)) ≤ L*R 0 := by simpa using hrow Z 0
    have hi (i : ι) : Integrable (fun x => m i*(G U x*W (γ i-x))) := by
      have h := integ_product hU (f := fun x => γ i-x) (measurable_const.sub measurable_id)
      have hh := h.comp_sub_left (γ i)
      apply Integrable.const_mul _ _
      convert hh using 1
      funext x
      rw [sub_sub_cancel,mul_comm]
    have hC : (∑ i ∈ Z, m i * conv U (γ i)) ≤ L*(∫ x, G U x*R x)/(2*Real.pi) := by
      simp_rw [conv_swap, ← mul_div_assoc, ← MeasureTheory.integral_const_mul, ← sum_div,
        ← integral_finsetSum Z (fun i _ => hi i)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply integral_mono (integrable_finsetSum Z (fun i _ => hi i)) (hiR.const_mul L)
      intro x
      calc
        _ = G U x * (∑ i ∈ Z, m i * W (γ i-x)) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
        _ ≤ G U x*(L*R x) := mul_le_mul_of_nonneg_left (hrow Z x) (G_nonneg hU x)
        _ = _ := by ring
    calc
      _ ≤ ∑ i ∈ Z, m i*(c*W (γ i)+α*conv U (γ i)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmajor (γ i)) (hm i)
      _ = c*(∑ i ∈ Z, m i*W (γ i)) + α*(∑ i ∈ Z, m i*conv U (γ i)) := by
        rw [mul_sum,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ c*(L*R 0) + α*(L*(∫ x, G U x*R x)/(2*Real.pi)) :=
        add_le_add (mul_le_mul_of_nonneg_left hW hc) (mul_le_mul_of_nonneg_left hC hα)
      _ = _ := by ring
  have hs := summable_of_sum_le (f := fun i => m i*G U (γ i))
    (fun i => mul_nonneg (hm i) (G_nonneg hU _)) hfinite
  exact ⟨hs,hs.tsum_le_of_sum_le hfinite⟩

open GBLinnikWeilActualArchimedean (scriptRhs)
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs

theorem script_integrable {U : ℝ} (hU : 0 < U) (u d Y₀ : ℝ) (hY₀ : 0<Y₀) :
    Integrable (fun x => G U x * scriptRhs u d (9/2) 5.69300021 Y₀ x) := by
  let T := max 2 (max (16*U) (1/Real.arctan U))
  have hA : 0 < Real.arctan U := Real.arctan_pos.mpr hU
  have hT : 2≤T := le_max_left ..
  have hTU : 16*U≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hTa : 1≤T*Real.arctan U := (div_le_iff₀ hA).1
    ((le_max_right _ _).trans (le_max_right _ _))
  let f (x : ℝ) := G U x * scriptRhs u d (9/2) 5.69300021 Y₀ x
  have hfpos : IntegrableOn f (Ioi 0) := by
    simpa only [f,scriptRhs,GBLinnikWeilLogWeight.weight,add_assoc] using
      (GBLinnikWeilIntegralGrid.half_integrable
        (b := Real.log (u*d)+5.69300021-Real.log (2*Real.pi))
        (c := (Real.pi/(9/2))^2 + 9/4) hU.le (by positivity) hY₀ hT hTU hTa)
  have hfe (x : ℝ) : f (-x) = f x := by
    simp only [f,G_even,scriptRhs,neg_sq]
  have hfneg : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,hfe,neg_preimage,neg_Iic,neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hfpos
  have hh := hfneg.union hfpos
  rwa [Iic_union_Ioi, integrableOn_univ] at hh

theorem actual_nonprincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (u d Y Y₀ U c α : ℝ) (hu : 0<u) (hd : 0<d)
    (hY : 1<Y) (hY₀ : 0<Y₀) (hYY : Y₀≤Real.log Y) (hQY : (q:ℝ)≤u*d*√Y)
    (hU : 0≤U) (hc : 0≤c) (hα : 0≤α)
    (hiR : Integrable (fun x => G U x * scriptRhs u d (9/2) 5.69300021 Y₀ x))
    (hmajor : ∀ t, G U t ≤ c*W t+α*conv U t) :
    Summable (fun z : zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im) ∧
    (∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im)
    ≤ Real.log Y*(c*scriptRhs u d (9/2) 5.69300021 Y₀ 0 +
      α*(∫ x in Set.Ioi (0:ℝ), G U x*scriptRhs u d (9/2) 5.69300021 Y₀ x)/Real.pi) := by
  have hrow (Z : Finset (zeros χ)) (t : ℝ) :
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z.val : ℝ)*W (z.val.im-t)) ≤
        Real.log Y*scriptRhs u d (9/2) 5.69300021 Y₀ t := by
    have h := GBLinnikWeilSmallShift.nonprincipal_ps_row χ hχ hp hGRH
      u d Y Y₀ t hu hd hY hY₀ hYY hQY Z
    have hπ : 0<(2*Real.pi:ℝ) := by positivity
    simp only [GBLinnikWeilActualArchimedean.η, sub_zero, W, V] at h ⊢
    push_cast at *
    simp_rw [← mul_div_assoc, ← sum_div] at h
    have hh := (div_le_iff₀ hπ).1 h
    convert hh using 1
    field_simp
  have h := transfer hU hc hα (hY₀.le.trans hYY) (fun z : zeros χ => z.val.im)
    (fun z => analyticOrderNatAt χ.LFunction z.val) (fun _ => by positivity)
    (scriptRhs u d (9/2) 5.69300021 Y₀) hiR hmajor hrow
  have hhalf :
      (∫ x, G U x * scriptRhs u d (9/2) 5.69300021 Y₀ x) =
      2*(∫ x in Set.Ioi (0:ℝ), G U x * scriptRhs u d (9/2) 5.69300021 Y₀ x) := by
    have hh (x : ℝ) : G U |x| * scriptRhs u d (9/2) 5.69300021 Y₀ |x| =
        G U x * scriptRhs u d (9/2) 5.69300021 Y₀ x := by
      simp only [scriptRhs,G,abs_abs,sq_abs]
    simpa only [hh] using (integral_comp_abs (f := fun x => G U x *
      scriptRhs u d (9/2) 5.69300021 Y₀ x))
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [hhalf]
  ring

#print axioms transfer
#print axioms actual_nonprincipal
#print axioms script_integrable
end GBLinnikWeilCentralTransfer
