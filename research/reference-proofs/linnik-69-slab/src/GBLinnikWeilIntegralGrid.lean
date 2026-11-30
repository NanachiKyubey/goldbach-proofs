import GBLinnikWeilCentralGrid

open MeasureTheory Set
open scoped BigOperators
namespace GBLinnikWeilIntegralGrid
open GBLinnikWeilJointShape GBLinnikWeilLogWeight
open GBLinnikWeilCentralGrid (G G_nonneg G_bound G_measurable)

theorem weight_mono {b c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    MonotoneOn (weight b c L) (Ici 0) := by
  intro x hx y _hy hxy
  unfold weight
  gcongr

theorem compact_integrable {U b c L a z : ℝ} (hU : 0 ≤ U) (hc : 0 < c)
    (hab : a ≤ z) : IntervalIntegrable (fun s => G U s * weight b c L s) volume a z := by
  have hw : Continuous (weight b c L) := by
    unfold weight
    fun_prop (disch := intro s; positivity)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply Integrable.mono' ((hw.abs.intervalIntegrable _ _).1.const_mul (maxJoint U 0))
  · exact ((G_measurable hU).mul hw.measurable).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    apply Filter.Eventually.of_forall
    intro s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G_nonneg hU _)]
    exact mul_le_mul_of_nonneg_right (G_bound hU _) (abs_nonneg _)

theorem grid_bound {U b c L : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (hL : 0 < L)
    {n : ℕ} (t gh rh : ℕ → ℝ) (hz : t 0 = 0) (ht : Monotone t)
    (hg : ∀ j < n, maxJoint U (t j) ≤ gh j)
    (hr : ∀ j < n, weight b c L (t (j+1)) ≤ rh j) :
    (∫ s in (0:ℝ)..t n, G U s * weight b c L s) ≤
       ∑ j ∈ Finset.range n, gh j * rh j * (t (j+1) - t j) := by
  let f : ℝ → ℝ := fun s => G U s * weight b c L s
  have h0 (j : ℕ) : 0 ≤ t j := by
    rw [← hz]
    exact ht (Nat.zero_le _)
  have ha (j : ℕ) : t j ≤ t (j+1) := ht (Nat.le_succ _)
  have hI (j : ℕ) : IntervalIntegrable f volume (t j) (t (j+1)) :=
    compact_integrable hU hc (ha j)
  change (∫ s in (0:ℝ)..t n, f s) ≤ _
  rw [← hz, ← intervalIntegral.sum_integral_adjacent_intervals (a:=t) (fun j _ => hI j)]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j < n := Finset.mem_range.mp hj
  have hconst : IntervalIntegrable (fun _ : ℝ => gh j * rh j) volume (t j) (t (j+1)) :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on (ha j) (hI j) hconst (fun s hs => by
    have hs0 : 0 ≤ s := (h0 j).trans hs.1
    have hl : G U s ≤ gh j := by
      rw [G,abs_of_nonneg hs0]
      exact (GBLinnikWeilOrdinate.maxJoint_antitone hU (h0 j) hs0 hs.1).trans (hg j hj')
    have hh := (weight_mono (b:=b) hc hL hs0 (h0 (j+1)) hs.2).trans (hr j hj')
    exact mul_le_mul hl hh (weight_nonneg _ _ _ hL) ((G_nonneg hU _).trans hl))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t (j+1) - t j)] using h

theorem half_integrable {U b c L T : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (hL : 0 < L)
    (hT : 2 ≤ T) (hTU : 16*U ≤ T) (hTa : 1 ≤ T * Real.arctan U) :
    IntegrableOn (fun s => G U s * weight b c L s) (Ioi 0) := by
  let f : ℝ → ℝ := fun s => G U s * weight b c L s
  let δ := Real.pi/2 - Real.arctan U
  have hd : 0 < δ := sub_pos.mpr (Real.arctan_lt_pi_div_two U)
  have hT₀ : 0 < T := by linarith
  have hw : Continuous (weight b c L) := by
    unfold weight
    fun_prop (disch := intro s; positivity)
  have hf : Measurable f := (G_measurable hU).mul hw.measurable
  have h0 : IntegrableOn (fun s : ℝ => Real.exp (-δ*s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) _
  have h1 := GBLinnikWeilUpperTail.linear_exp_integrable hd
  have hA : IntegrableOn (fun s : ℝ => (G U T * weight b c L T) * Real.exp (-δ*s) +
       (G U T / (T*L)) * (s*Real.exp (-δ*s))) (Ioi 0) :=
    (h0.const_mul _).add (h1.const_mul _)
  have hS : IntegrableOn (fun s : ℝ => f (s+T)) (Ioi 0) := by
    apply hA.mono' ((hf.comp (measurable_id.add measurable_const)).aestronglyMeasurable)
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply Filter.Eventually.of_forall
    intro s hs
    have hs' : 0 < s := hs
    change |G U (s+T) * weight b c L (s+T)| ≤ _
    rw [abs_of_nonneg (mul_nonneg (G_nonneg hU _) (weight_nonneg _ _ _ hL))]
    have hR := weight_step (b:=b) hL hT₀ hs'.le hc.le
    have hG : G U (s+T) ≤ G U T*Real.exp (-δ*s) := by
      rw [G, G, abs_of_pos hT₀, abs_of_nonneg (show 0 ≤ s+T by linarith), add_comm s T,
        tail_maxJoint_eq hU (by linarith) (by linarith), tail_maxJoint_eq hU hT hTU,
        joint_eq_shape_envelope, joint_eq_shape_envelope]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (GBLinnikWeilDecay.endpoint_exp_decay (Real.arctan_nonneg.mpr hU)
          (by linarith [Real.arctan_lt_pi_div_two U, Real.pi_pos]) hT₀.le hTa hs'.le)
        (Real.exp_nonneg _)
    calc
      _ ≤ (G U T*Real.exp (-δ*s)) * (weight b c L T+s/(T*L)) := by
        rw [add_comm s T]
        rw [add_comm s T] at hG
        exact mul_le_mul hG hR (weight_nonneg _ _ _ hL) (by
          exact mul_nonneg (G_nonneg hU _) (Real.exp_nonneg _))
      _ = _ := by ring
  have hp := measurePreserving_add_right (volume : Measure ℝ) T
  have he : MeasurableEmbedding (fun s : ℝ => s+T) :=
    (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding
  have hm : (fun s : ℝ => s+T) ⁻¹' Ioi T = Ioi 0 := by
    ext s
    simp
  have hB := hp.integrableOn_comp_preimage (f:=f) (s:=Ioi T) he
  rw [hm] at hB
  have hfT := hB.mp hS
  have hfC : IntegrableOn f (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀.le).mp (compact_integrable hU hc hT₀.le)
  rw [← Ioc_union_Ioi_eq_Ioi hT₀.le, integrableOn_union]
  exact ⟨hfC,hfT⟩

theorem integral_bound {U b c L : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (hL : 0 < L)
    {n : ℕ} (t gh rh : ℕ → ℝ) (hz : t 0 = 0) (ht : Monotone t)
    (hg : ∀ j < n, maxJoint U (t j) ≤ gh j)
    (hr : ∀ j < n, weight b c L (t (j+1)) ≤ rh j)
    (hT : 2 ≤ t n) (hTU : 16*U ≤ t n)
    (hTa : 1 ≤ t n * Real.arctan U) :
    let δ := Real.pi/2 - Real.arctan U
    (∫ s in Ioi (0:ℝ), G U s * weight b c L s) / Real.pi ≤
      ((∑ j ∈ Finset.range n, gh j * rh j * (t (j+1) - t j)) +
      maxJoint U (t n) *
      (weight b c L (t n)/δ + 1/(t n * L * δ^2))) / Real.pi := by
  dsimp only
  let f : ℝ → ℝ := fun s => G U s * weight b c L s
  have ht₀ : 0 ≤ t n := by linarith
  have hi : IntegrableOn f (Ioi 0) := half_integrable hU hc hL hT hTU hTa
  have hI : IntegrableOn f (Ioi (t n)) := hi.mono_set (Ioi_subset_Ioi ht₀)
  have hp := measurePreserving_add_right (volume : Measure ℝ) (t n)
  have he : MeasurableEmbedding (fun s : ℝ => s+t n) :=
    (Homeomorph.addRight (t n)).isClosedEmbedding.measurableEmbedding
  have hm : (fun s : ℝ => s+t n) ⁻¹' Ioi (t n) = Ioi 0 := by
    ext s
    simp
  have heq := hp.setIntegral_preimage_emb he f (Ioi (t n))
  rw [hm] at heq
  have hTail : (∫ s in Ioi (t n), f s) ≤ _ := calc
    _ = ∫ s in Ioi (0:ℝ), maxJoint U (t n+s) * weight b c L (t n+s) := by
      rw [← heq]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hs' : 0 < s := hs
      simp only [f, G, abs_of_nonneg (show 0 ≤ s+t n by linarith)]
      rw [add_comm s (t n)]
    _ ≤ _ := max_joint_upper_tail hU hT hTU hTa hc.le hL
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [← intervalIntegral.integral_interval_add_Ioi hi hI]
  exact add_le_add (grid_bound hU hc hL t gh rh hz ht hg hr) hTail

#print axioms grid_bound
#print axioms integral_bound
end GBLinnikWeilIntegralGrid
