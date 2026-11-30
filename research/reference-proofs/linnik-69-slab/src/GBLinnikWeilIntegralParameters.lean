import GBLinnikWeilIntegralGrid

open MeasureTheory Set
namespace GBLinnikWeilIntegralParameters
open GBLinnikWeilEndpoint GBLinnikWeilJointShape GBLinnikWeilLogWeight GBLinnikWeilCentralGrid

theorem joint_mono_U {U U' : ℝ} (hU : 0 ≤ U) (hle : U ≤ U') (s : ℝ) :
    maxJoint U s ≤ maxJoint U' s := by
  apply csSup_le
  · exact ⟨joint s 0, ⟨0, ⟨le_rfl,hU⟩,rfl⟩⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact joint_le_maxJoint hu.1 (hu.2.trans hle)

theorem weight_mono_params {b b' c c' L L' : ℝ}
    (hb : b ≤ b') (hc : 0 < c) (hcc : c ≤ c') (hL : 0 < L') (hLL : L' ≤ L)
    (s : ℝ) : weight b c L s ≤ weight b' c' L' s := by
  have hh : b + Real.log (s^2+c)/2 ≤ b' + Real.log (s^2+c')/2 := by
    gcongr
  have hm := max_le_max (le_refl (0:ℝ)) hh
  unfold weight
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right hm (hL.trans_le hLL).le).trans
    (div_le_div_of_nonneg_left (le_max_left _ _) hL hLL))

theorem cutoff_conditions (U : ℝ) (hU : 1 ≤ U) :
    2 ≤ max 40 (16*U) ∧ 16*U ≤ max 40 (16*U) ∧
      1 ≤ max 40 (16*U)*Real.arctan U := by
  have h40 : 40 ≤ max 40 (16*U) := le_max_left _ _
  have ha : Real.pi/4 ≤ Real.arctan U := by
    simpa only [Real.arctan_one] using Real.arctan_mono hU
  refine ⟨by linarith,le_max_right _ _,?_⟩
  have h := mul_le_mul h40 ha (by positivity : 0 ≤ Real.pi/4) (by linarith)
  nlinarith [Real.pi_gt_three]

theorem half_integral_mono_params {U U' b b' c c' L L' : ℝ}
    (hU : 1 ≤ U) (hUU : U ≤ U') (hb : b ≤ b') (hc : 0 < c) (hcc : c ≤ c')
    (hL : 0 < L') (hLL : L' ≤ L) :
    (∫ s in Ioi (0:ℝ), G U s * weight b c L s) / Real.pi ≤
    (∫ s in Ioi (0:ℝ), G U' s * weight b' c' L' s) / Real.pi := by
  have p := cutoff_conditions U hU
  have q := cutoff_conditions U' (hU.trans hUU)
  have hU₀ : 0 ≤ U := by linarith
  have hU'₀ := hU₀.trans hUU
  have i := GBLinnikWeilIntegralGrid.half_integrable (b:=b) hU₀ hc (hL.trans_le hLL) p.1 p.2.1 p.2.2
  have j := GBLinnikWeilIntegralGrid.half_integrable (b:=b') hU'₀ (hc.trans_le hcc) hL q.1 q.2.1 q.2.2
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply integral_mono i j
  intro s
  exact mul_le_mul (joint_mono_U hU₀ hUU _) (weight_mono_params hb hc hcc hL hLL _)
    (weight_nonneg _ _ _ (hL.trans_le hLL)) (G_nonneg hU'₀ _)

#print axioms half_integral_mono_params
end GBLinnikWeilIntegralParameters
