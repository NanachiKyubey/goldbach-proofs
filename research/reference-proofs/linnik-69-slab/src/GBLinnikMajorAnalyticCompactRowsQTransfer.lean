import GBLinnikMajorAnalyticCompactRowsQ
import GBLinnikMajorAnalyticCompactGeometryRows

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactGeneralCharge GBLinnikMajorAnalyticCompactAggregate
open GBLinnikMajorAnalyticCompactWeightedTail (betaUnit)
open GBLinnikMajorAnalyticCompletedZeros
noncomputable section

lemma modelCap_nonneg {q : ℕ} (hq : 0<q) : 0≤modelCap q := by
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have h := Real.log_nonneg hq'
  unfold modelCap
  positivity

lemma modelCap_mono {q Q : ℕ} (hq : 0<q) (hle : q≤Q) : modelCap q≤modelCap Q := by
  have hl := Real.log_le_log (show 0<(q:ℝ) by exact_mod_cast hq) (show (q:ℝ)≤Q by exact_mod_cast hle)
  unfold modelCap
  linarith

lemma major_cost_mono {N q Q : ℕ} [NeZero q] [NeZero Q]
    {L U Y δ : ℝ} (hL : 0≤L) (hU : 60≤U) (hY : (Q:ℝ)*U≤Y)
    (hle : q≤Q) (hδ : 0≤δ) :
    cost (modelCap q) (jGlobal N q L U Y) δ ≤ cost (modelCap Q) (jGlobal N Q L U Y) δ := by
  have h1 : (q:ℝ)≤Q := by exact_mod_cast hle
  have hU' : (0:ℝ)≤U := by linarith
  have hA := (mul_le_mul_of_nonneg_right h1 hU').trans hY
  have h0 := localBound_nonneg (N:=N) hL hU hA
  have hLQ := localBound_mono (N:=N) (L:=L) (Y:=Y) (show 0<U by linarith) hle
  have hm := modelCap_mono (NeZero.pos q) hle
  have hm0 := modelCap_nonneg (NeZero.pos Q)
  have hs := Real.sqrt_le_sqrt hm
  have hJ0 : 0≤jGlobal N q L U Y := by unfold jGlobal amplitude; positivity
  have hJ : jGlobal N q L U Y≤jGlobal N Q L U Y := by
    have hE : (((q+1)/2:ℕ):ℝ)≤(((Q+1)/2:ℕ):ℝ) := by exact_mod_cast (show (q+1)/2≤(Q+1)/2 by omega)
    unfold jGlobal amplitude
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply add_le_add_left
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)) hLQ h0 (by positivity)
  have hb : 0≤betaUnit δ := by unfold betaUnit; positivity
  unfold cost
  exact add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hJ hJ0 (by positivity))
    (pow_le_pow_left₀ hJ0 hJ 2))
    (mul_le_mul_of_nonneg_right hm hb)

theorem actual_major_cutoff (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    {q : ℕ} (hq : 0<q) (hqCap : q ≤ i.2.1.Q) (w : ℝ→ℂ) (hw : ∀ x, ‖w x‖≤1) :
    let L := exactDelta i N/(N:ℝ)
    let B := major q L
    let M := model N q L
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N)
      + modelCap q*betaUnit (exactDelta i N) ≤ (i.2.2.2.1:ℝ) := by
  intro L B M
  obtain ⟨hL,hLu,hL10,hS⟩ := exact_radius_scales i hi hN hHi
  obtain ⟨hD1,hD,_⟩ := exact_delta_bounds i hi hN hHi
  have hδ : 0≤exactDelta i N := by linarith only [hD,hD1]
  have h2 : 2*L≤1 := by linarith
  have hqc : (q:ℝ) ≤ i.2.1.Q := by exact_mod_cast hqCap
  have hS' : 8*L*(q:ℝ)^2<1 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqc 2) (by positivity : 0≤8*L)).trans_lt hS
  obtain ⟨hn,hQ,hq2,hu,hqu,hy,hu2,hsft⟩ := usable_scales hi hN hLu
  letI : NeZero q := ⟨hq.ne'⟩
  letI : NeZero i.2.1.Q := ⟨hQ.ne'⟩
  have hQu : (q:ℝ)*(i.2.1.capU:ℝ) ≤ i.2.1.Y :=
    (mul_le_mul_of_nonneg_right hqc (by linarith)).trans hqu
  have hc : ∀ (j : Fin ((q+1)/2)) a, a∈reduced (2*j.val+1) → a.val.Coprime (2*j.val+1) := by
    intro j a ha
    letI : NeZero (2*j.val+1) := ⟨by omega⟩
    exact mem_reduced.mp ha
  have he1 := major_integrable (N:=N) hL hS' _ (oddLambda_continuous N)
  have he2 := major_memLp (N:=N) hL hS' _ (prime_continuous N)
  have he3 : MemLp (fun β => ‖M β‖) 2 (volume.restrict B) := by
    simpa only [Pi.zero_apply,zero_sub,norm_neg] using
      major_memLp (N:=N) hL hS' (0:ℝ→ℂ) continuous_zero
  have ht := general_major_charge (δ:=exactDelta i N) hn (hqCap.trans hq2) hGRH hL h2 hu hQu hu2 hsft B (measurable_major _ _)
    (fun j => reduced (2*j.val+1)) hc M w (model_measurable _ _ _)
    (ae_of_all _ hw) he1 he2 he3
    (by simpa only [sub_eq_add_neg,add_comm] using major_containment hL hS')
    (major_error_pull hL hS') (major_model_pull hL hS')
  obtain ⟨hCap,hA,_⟩ := numeric_caps i hi
  exact ht.trans ((major_cost_mono hL hu hqu hqCap hδ).trans
    ((endpoint_all_cost (item_good i hi) hCap hN hHi hL hLu le_rfl hy hD).trans (by exact_mod_cast hA)))

theorem actual_major_exact (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    (w : ℝ→ℂ) (hw : ∀ x, ‖w x‖≤1) :
    let L := exactDelta i N/(N:ℝ)
    let q := exactQ i N
    let B := major q L
    let M := model N q L
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N)
      + modelCap q*betaUnit (exactDelta i N) ≤ (i.2.2.2.1:ℝ) := by
  obtain ⟨h0,h1,h2⟩ := exactQ_bounds i hi hN hHi
  exact actual_major_cutoff i hi hN hHi hGRH (h0.trans_le h1) h2 w hw

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.actual_major_exact
