import GBLinnikWeilGrid
import GBLinnikWeilOrdinate
import GBLinnikWeilTailMassNumerical
open Set Finset MeasureTheory intervalIntegral
namespace GBLinnikWeilCentralGrid
open GBLinnikWeilGrid GBLinnikWeilEndpoint GBLinnikWeilJointShape GBLinnikWeilOrdinate
open GBLinnikMinorWeilCos GBLinnikWeilTailMassNumerical

noncomputable def G (U x : ℝ) := maxJoint U |x|
noncomputable def W (x : ℝ) := weilHatWidth (V:ℝ) x
noncomputable def conv (U t : ℝ) := (∫ x, W x * G U (t-x))/(2*Real.pi)

theorem G_nonneg {U : ℝ} (hU : 0 ≤ U) (x : ℝ) : 0 ≤ G U x := by
  have hz := joint_le_maxJoint (U:=U) (u:=0) (T:=|x|) le_rfl hU
  unfold G
  exact (show 0 ≤ joint |x| 0 by unfold joint; positivity).trans hz

theorem G_bound {U : ℝ} (hU : 0 ≤ U) (x : ℝ) : G U x ≤ maxJoint U 0 :=
  maxJoint_antitone hU (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)

theorem G_measurable {U : ℝ} (hU : 0 ≤ U) : Measurable (G U) := by
  have h : Antitone (fun t : ℝ => maxJoint U (max 0 t)) := by
    intro a b hab
    exact maxJoint_antitone hU (mem_Ici.mpr (le_max_left ..)) (mem_Ici.mpr (le_max_left ..))
      (max_le_max le_rfl hab)
  convert h.measurable.comp continuous_abs.measurable using 1
  funext t
  change maxJoint U |t| = maxJoint U (max 0 |t|)
  rw [max_eq_right (abs_nonneg _)]

theorem W_even (x : ℝ) : W (-x) = W x := by
  unfold W weilHatWidth weilHat
  rw [mul_neg]
  have h (r : ℝ) : pulseHat (-r) = pulseHat r := by
    unfold pulseHat
    simp_rw [neg_mul,Real.cos_neg]
  rw [h]

theorem integ_product {U : ℝ} (hU : 0 ≤ U) {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun x => W x * G U (f x)) := by
  apply Integrable.mono' (integ_hat.mul_const (maxJoint U 0))
  · exact integ_hat.aestronglyMeasurable.mul (((G_measurable hU).comp hf).aestronglyMeasurable)
  · filter_upwards with x
    change ‖W x * G U (f x)‖ ≤ weilHatWidth (V:ℝ) x * maxJoint U 0
    have hW : 0 ≤ W x := nonneg_hat x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hW (G_nonneg hU (f x)))]
    exact mul_le_mul_of_nonneg_left (G_bound hU (f x)) (nonneg_hat x)

theorem paired_prefix_le {U S : ℝ} (hU : 0 ≤ U) (hS : 0 ≤ S) (t : ℝ) :
    (∫ x in (0:ℝ)..S, W x*(G U (t-x)+G U (t+x))) ≤
      ∫ x, W x * G U (t-x) := by
  let f (x : ℝ) := W x * G U (t-x)
  have hI := integ_product hU (f:=fun x => t-x) (measurable_const.sub measurable_id)
  have hP := integ_product hU (f:=fun x => t+x) (measurable_const.add measurable_id)
  have hsplit :
      (∫ x in (0:ℝ)..S, W x*(G U (t-x)+G U (t+x))) =
        ∫ x in -S..S, f x := by
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add hI.intervalIntegrable hP.intervalIntegrable]
    have hneg : (∫ x in (0:ℝ)..S, W x * G U (t+x)) = (∫ x in -S..0, f x) := by
      have h := intervalIntegral.integral_comp_neg f (a:=0) (b:=S)
      simpa [f,W_even,sub_neg_eq_add] using h
    rw [hneg,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hI.intervalIntegrable hI.intervalIntegrable
  rw [hsplit, intervalIntegral.integral_of_le (by linarith : -S ≤ S)]
  apply setIntegral_le_integral hI
  filter_upwards with x
  exact mul_nonneg (nonneg_hat x) (G_nonneg hU (t-x))

/-- Actual interval comparison for one bounded-height ordinate cell. -/
theorem iv_data_cell {U a b t : ℝ} (hU : 0 ≤ U) (ha : 0 ≤ a)
    (ht : t ∈ Icc a b) {x : ℕ → ℝ} {n : ℕ} (hx : Monotone x) (hx₀ : x 0 = 0)
    (L P N D : ℕ → ℝ)
    (hl : ∀ i < n, 0 ≤ L i) (hp : ∀ i < n, 0 ≤ P i) (hn : ∀ i < n, 0 ≤ N i)
    (hW : ∀ i < n, ∀ s ∈ Icc (x i) (x (i+1)), L i ≤ W s)
    (hP : ∀ i < n, P i ≤ maxJoint U (max (x (i+1)-a) (b-x i)))
    (hN : ∀ i < n, N i ≤ maxJoint U (b+x (i+1)))
    (hD : ∀ i < n, D i ≤ x (i+1) - x i) :
    (∑ i ∈ range n, D i*(L i*(P i+N i)))/(2*Real.pi) ≤ conv U t := by
  have hI := integ_product hU (f:=fun x => t-x) (measurable_const.sub measurable_id)
  have hI' := integ_product hU (f:=fun x => t+x) (measurable_const.add measurable_id)
  have hz (i : ℕ) : 0 ≤ x i := by rw [← hx₀]; exact hx (Nat.zero_le _)
  have hh := lower_convolution_grid (g:=maxJoint U) (w:=W) ha ht hx
    (by rw [hx₀]) (maxJoint_antitone hU) L P N D hl hp hn hW hP hN hD
    (fun i _ => by
      have hh := hI.intervalIntegrable (a:=x i) (b:=x (i+1))
      have hJ := hI'.intervalIntegrable (a:=x i) (b:=x (i+1))
      apply (hh.add hJ).congr
      intro y hy
      rw [uIoc_of_le (hx (Nat.le_succ i))] at hy
      have hy' : 0 ≤ y := (hz i).trans hy.1.le
      simp [G, abs_of_nonneg (add_nonneg (ha.trans ht.1) hy'), mul_add])
  rw [hx₀] at hh
  unfold conv
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply hh.trans
  refine le_trans ?_ (paired_prefix_le hU (hz n) t)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (hz n)] at hy
  have hy' : 0 ≤ y := hy.1
  simp [G, abs_of_nonneg (add_nonneg (ha.trans ht.1) hy')]

/-- Interval reconciliation: the three stored bounds imply the majorant
pointwise in a grid cell, with no assumptions about zero ordinates. -/
theorem cell_majorant {U a b t ghi wlo clo c α : ℝ}
    (hU : 0 ≤ U) (ha : 0 ≤ a) (ht : t ∈ Icc a b)
    (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hg : maxJoint U a ≤ ghi) (hconv : clo ≤ conv U t)
    (hw : wlo ≤ W t) (hcheck : ghi-c*wlo ≤ α*clo) :
    G U t ≤ c*W t + α*conv U t := by
  have ht₀ := ha.trans ht.1
  have hG := maxJoint_antitone hU (mem_Ici.mpr ha) (mem_Ici.mpr ht₀) ht.1
  apply majorant_from_cell_data (g:=G U) (w:=W) (conv:=conv U) hc hα _ hw hconv hcheck
  simpa only [G,abs_of_nonneg ht₀] using hG.trans hg

theorem lower_w_at_right_endpoint {a b t ell : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a b)
    (hb : b ≤ 3*Real.pi/(V:ℝ)) (hW : ell ≤ W b) : ell ≤ W t :=
  hW.trans (weilHatWidth_first_lobe _ (by norm_num [V])
    ⟨ha.trans ht.1,ht.2.trans hb⟩ ⟨ha.trans (ht.1.trans ht.2),hb⟩ ht.2)

theorem tail_conv_mass {U T : ℝ} (hU : 0 ≤ U) (hT : 4 ≤ T) (hTU : U/2+2 ≤ T) :
    (978/1000:ℝ)*G U T ≤ conv U T := by
  let S := 3*Real.pi/(V:ℝ)
  let δ := Real.pi/2-Real.arctan U
  let B := maxJoint U T
  have hT₀ : 0 ≤ T := by linarith
  have hS : 0 ≤ S := by dsimp [S]; exact div_nonneg (by positivity) (by norm_num [V])
  have hS₃ : S ≤ 3 := by
    dsimp [S,V]
    norm_num
    have h := piH
    norm_num [GBLinnikWeilAtanCertificate.piHi] at h
    linarith
  have hB : 0 ≤ B := by
    simpa only [B,G,abs_of_nonneg hT₀] using G_nonneg hU T
  have hI := integ_product hU (f:=fun x => T-x) (measurable_const.sub measurable_id)
  have hI' := integ_product hU (f:=fun x => T+x) (measurable_const.add measurable_id)
  have hCos : IntervalIntegrable (fun x => W x*Real.cosh (δ*x)) volume 0 S :=
    integ_hat.intervalIntegrable.mul_continuousOn
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn
  have hPair : IntervalIntegrable (fun x => W x*(G U (T-x)+G U (T+x))) volume 0 S := by
    simpa only [mul_add] using (hI.intervalIntegrable.add hI'.intervalIntegrable
      : IntervalIntegrable _ volume 0 S)
  have hLower := intervalIntegral.integral_mono_on hS
    (hCos.const_mul (2*B/1.001)) hPair (fun x hx => by
      have hsep : 1 ≤ T-x := by linarith only [hx.2,hS₃,hT]
      have hp := verifier_max_joint_lower_tail hU hx.1 hT hTU hsep
      have hh := mul_le_mul_of_nonneg_left hp (nonneg_hat x)
      change W x * _ ≤ W x * _ at hh
      have hxA : 0 ≤ T-x := by linarith
      have hxB : 0 ≤ T+x := add_nonneg hT₀ hx.1
      simp only [G,abs_of_nonneg hxA,abs_of_nonneg hxB]
      dsimp [B,δ]
      linarith only [show (2*maxJoint U T/1.001) * (W x * Real.cosh ((Real.pi/2-Real.arctan U)*x)) ≤
            W x * (maxJoint U (T+x)+maxJoint U (T-x)) by
        convert hh using 1; ring])
  rw [intervalIntegral.integral_const_mul] at hLower
  have hh := cosh_tail_mass δ
  have hm := (le_div_iff₀ (by positivity : 0 < Real.pi*(1001/1000))).1 hh
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*B/1.001 by positivity)
  have h := hm'.trans (hLower.trans (paired_prefix_le hU hS T))
  unfold G conv
  rw [abs_of_nonneg hT₀]
  apply (le_div_iff₀ (by positivity)).2
  dsimp [B] at h
  convert h using 1; ring

theorem G_even (U t : ℝ) : G U (-t) = G U t := by simp [G]

theorem conv_even (U t : ℝ) : conv U (-t) = conv U t := by
  unfold conv
  apply congrArg (fun v : ℝ => v/(2*Real.pi))
  have hh := integral_neg_eq_self (f:=fun x : ℝ => W x * G U (t-x)) volume
  refine (?_ : (∫ x : ℝ, W x*G U (-t-x)) = ∫ x : ℝ, W (-x)*G U (t-(-x))).trans hh
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [W_even,show -t-x = -(t-(-x)) by ring,G_even]

/-- A bounded grid is now the only convolution-majorant hypothesis: the proven
uniform tail and evenness take care of the two remaining unbounded ranges. -/
theorem global_majorant_from_bounded {U c α : ℝ} (hU : 0 ≤ U) (hc : 0 ≤ c)
    (hα : 1 ≤ α*(978/1000))
    (hbounded : ∀ t ∈ Icc (0:ℝ) (max 4 (U/2+2)), G U t ≤ c*W t + α*conv U t) :
    ∀ t, G U t ≤ c*W t + α*conv U t := by
  have hα₀ : 0 ≤ α := by
    by_contra! h
    have h' := mul_neg_of_neg_of_pos h (show 0<(978/1000:ℝ) by norm_num)
    linarith
  have hpos (t : ℝ) (ht₀ : 0 ≤ t) : G U t ≤ c*W t+α*conv U t := by
    by_cases ht : t ≤ max 4 (U/2+2)
    · exact hbounded t ⟨ht₀,ht⟩
    have ht' := lt_of_not_ge ht
    have h := tail_conv_mass hU ((le_max_left _ _).trans ht'.le) ((le_max_right _ _).trans ht'.le)
    have h1 := mul_le_mul_of_nonneg_left h hα₀
    have h2 := mul_le_mul_of_nonneg_right hα (G_nonneg hU t)
    have h3 : 0 ≤ c*W t := mul_nonneg hc (nonneg_hat t)
    nlinarith only [h1,h2,h3]
  intro t
  by_cases ht : 0 ≤ t
  · exact hpos t ht
  · simpa only [G_even,W_even,conv_even] using hpos (-t) (neg_nonneg.mpr (le_of_not_ge ht))

#print axioms global_majorant_from_bounded
#print axioms cell_majorant
#print axioms lower_w_at_right_endpoint
#print axioms tail_conv_mass
#print axioms paired_prefix_le
#print axioms iv_data_cell
end GBLinnikWeilCentralGrid
