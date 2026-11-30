import Conjectures.Goldbach.B13BilateralVaughanReduction

/- Uses the wide-arc and Fourier framework in the published B13 bilateral
Vaughan reduction, goldbach-proofs PRs #2468 and #5001 (Apache-2.0). -/

open Finset MeasureTheory Filter Asymptotics Topology ArithmeticFunction
open B13BilateralVaughanReductionProof
open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale DyadicMixedB4Fourier
open DyadicMixedB4GcdHarmonic DyadicMixedB4PairIntegral DyadicMixedB4LowBand
open DyadicMixedB4MoebiusGauss DyadicMixedB4TailScale DyadicMixedB4EnergyTail
open DyadicMixedB4FinalGrowth
open scoped Classical ArithmeticFunction.Moebius

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem Conjectures.Cuts.Taske5498fb76d7a4e3cfb06adc4 :
(have x1 : Type := (_ : ℕ) × ℕ; have x2 : ℝ → ℂ := fun (x2 : ℝ) => ↑(Real.fourierChar x2); have x3 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x3 x4 x5 : ℕ) (x6 : ℝ) => ∑ x7 ∈ Finset.Ioc x4 x5, x2 (↑(x3 * x7) * x6); ∀ (x4 : Finset x1) (x5 x6 x7 : x1 → ℕ) (x8 : x1 → ℂ) (x9 x10 x11 x12 : ℕ) (x13 : ℝ) (x14 : ℝ → ℂ), (0 : ℕ) < x9 → (0 : ℕ) < x10 → (0 : ℝ) ≤ x13 → (2 : ℕ) * x11 * x10 < x9 → (2 : ℕ) * x11 * x12 ≤ x9 → (∀ x20 ∈ x4, (0 : ℕ) < x5 x20 ∧ x5 x20 ≤ x12) → (∀ x21 ∈ Finset.Icc (1 : ℕ) x12, ∑ x23 ∈ x4 with x5 x23 = x21, ‖x8 x23‖ ≤ x13) → Continuous x14 → ‖∫ (x23 : ℝ) in (0 : ℝ)..(1 : ℝ), x14 x23 * ∑ x24 ∈ Finset.Icc (1 : ℕ) x10, ∑ x25 ∈ Finset.Icc (0 : ℕ) x24 with x25.Coprime x24, {x26 : ℝ | |x26 - ↑x25 / ↑x24| ≤ ↑x11 / (↑x24 * ↑x9)}.indicator (fun (x26 : ℝ) => ∑ x27 ∈ x4 with ¬x24 ∣ x5 x27, x8 x27 * x3 (x5 x27) (x6 x27) (x7 x27) x26) x23‖ ≤ (2 : ℝ) * x13 * (↑x12 + ↑x10) * ((1 : ℝ) + Real.log ↑x10) * √((4 : ℝ) * ↑x11 * ↑x10 / ↑x9) * √(∫ (x23 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x14 x23‖ ^ (2 : ℕ))) := by
  let longNonresonantTerm : Prop :=
    let I := Σ _ : ℕ, ℕ
      let p := fun (x : ℝ) => (Real.fourierChar x : ℂ)
      let wave := fun (v l r : ℕ) (t : ℝ) => ∑ j ∈ Ioc l r, p ((↑(v*j) : ℝ)*t)
      ∀ (S : Finset I) (v l r : I → ℕ) (w : I → ℂ) (n B H V : ℕ) (W : ℝ) (f : ℝ → ℂ),
        0 < n → 0 < B → 0 ≤ W → 2*H*B < n → 2*H*V ≤ n →
        (∀ i ∈ S, 0 < v i ∧ v i ≤ V) →
        (∀ k ∈ Icc 1 V, ∑ i ∈ S with v i = k, ‖w i‖ ≤ W) → Continuous f →
        ‖∫ t : ℝ in 0..1, f t * ∑ q ∈ Icc 1 B, ∑ a ∈ Icc 0 q with a.Coprime q,
          ({x : ℝ | |x-(a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)} : Set ℝ).indicator
            (fun x => ∑ i ∈ S with ¬q ∣ v i, w i*wave (v i) (l i) (r i) x) t‖ ≤
          2*W*((V : ℝ)+B)*(1+Real.log B)*Real.sqrt (4*(H : ℝ)*B/n)*
            Real.sqrt (∫ t : ℝ in 0..1, ‖f t‖^2)

  let cutCenters (B : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 B).sigma numSet

  let arc (n H : ℕ) (i : Σ _ : ℕ, ℕ) : Set ℝ :=
    {t | |t - (i.2 : ℝ)/i.1| ≤ (H : ℝ)/((i.1 : ℝ)*n)}

  have arc_measurable (n H : ℕ) (i : Σ _ : ℕ, ℕ) : MeasurableSet (arc n H i) := by
    exact measurableSet_le (by fun_prop) measurable_const

  have wide_eq_arcs (n B H : ℕ) : wide n B H = ⋃ i ∈ cutCenters B, arc n H i := by
    ext t
    simp only [wide, Set.mem_ofPred_eq, Set.mem_iUnion, arc, cutCenters, mem_sigma, mem_Icc,
      numSet, mem_filter, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨q,a,hq,hB,ha,hcp,ht⟩
      exact ⟨⟨q,a⟩,⟨⟨hq,hB⟩,ha,hcp⟩,ht⟩
    · rintro ⟨⟨q,a⟩,⟨⟨hq,hB⟩,ha,hcp⟩,ht⟩
      exact ⟨q,a,hq,hB,ha,hcp,ht⟩

  /- The estimates below specialize the rational-center spacing argument in the
  published B13 arc geometry, goldbach-proofs PR #2468 (Apache-2.0). -/

  have arcs_disjoint {n B H : ℕ} (hn : 0 < n) (hwidth : 2*H*B < n) :
      (cutCenters B : Set (Σ _ : ℕ, ℕ)).Pairwise (fun i j => Disjoint (arc n H i) (arc n H j)) := by
    rintro ⟨q,a⟩ hi ⟨r,b⟩ hj hne
    change (⟨q,a⟩ : Σ _ : ℕ, ℕ) ∈ cutCenters B at hi
    change (⟨r,b⟩ : Σ _ : ℕ, ℕ) ∈ cutCenters B at hj
    obtain ⟨⟨hq0,hqB⟩,ha,hac⟩ := by simpa only [cutCenters, mem_sigma, mem_Icc, numSet, mem_filter] using hi
    obtain ⟨⟨hr0,hrB⟩,hb,hbc⟩ := by simpa only [cutCenters, mem_sigma, mem_Icc, numSet, mem_filter] using hj
    have hq : 0 < q := hq0
    have hr : 0 < r := hr0
    have hcross : a*r ≠ b*q := by
      intro h
      have ha' : q ∣ a*r := h ▸ Nat.dvd_mul_left q b
      have hb' : r ∣ b*q := h.symm ▸ Nat.dvd_mul_left r a
      have he := Nat.dvd_antisymm (hac.symm.dvd_of_dvd_mul_left ha') (hbc.symm.dvd_of_dvd_mul_left hb')
      subst r
      have hab := Nat.eq_of_mul_eq_mul_right hq h
      subst b
      exact hne rfl
    rw [Set.disjoint_left]
    intro t hti htj
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiff : 1 ≤ |(a : ℝ)*r-b*q| := by
      rcases lt_or_gt_of_ne hcross with h|h
      · have hh : (a : ℝ)*r+1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt h
        linarith only [hh, neg_le_abs ((a : ℝ)*r-b*q)]
      · have hh : (b : ℝ)*q+1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt h
        linarith only [hh, le_abs_self ((a : ℝ)*r-b*q)]
    have hsep : 1/((q : ℝ)*r) ≤ |(a : ℝ)/q-b/r| := by
      rw [show (a : ℝ)/q-b/r = (a*r-b*q)/(q*r) by field_simp,
        abs_div, abs_of_pos (mul_pos hqR hrR)]
      exact div_le_div_of_nonneg_right hdiff (by positivity)
    have hti' : |t-(a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n) := hti
    have htj' : |t-(b : ℝ)/r| ≤ (H : ℝ)/((r : ℝ)*n) := htj
    have htri := abs_sub_le ((a : ℝ)/q) t (b/r)
    rw [abs_sub_comm ((a : ℝ)/q) t] at htri
    have ht := htri.trans (add_le_add hti' htj')
    have hsum : (H : ℝ)/((q : ℝ)*n)+(H : ℝ)/((r : ℝ)*n) < 1/((q : ℝ)*r) := by
      have hqr : q+r ≤ 2*B := by omega
      have hn' : H*(q+r) < n := by
        calc
          _ ≤ H*(2*B) := Nat.mul_le_mul_left H hqr
          _ = 2*H*B := by ac_rfl
          _ < n := hwidth
      have hn'' : (H : ℝ)*(q+r) < n := by exact_mod_cast hn'
      have heq : (H : ℝ)/((q : ℝ)*n)+(H : ℝ)/((r : ℝ)*n) =
          (H*(q+r))/n * (1/((q : ℝ)*r)) := by field_simp; ring
      rw [heq]
      exact (mul_lt_mul_of_pos_right ((div_lt_one hnR).mpr hn'') (by positivity)).trans_eq (one_mul _)
    exact (not_lt_of_ge hsep) (ht.trans_lt hsum)

  let arcWidth (n H q : ℕ) : ℝ := (H : ℝ)/((q : ℝ)*n)

  have volume_arc (n H q a : ℕ) :
      volume (arc n H ⟨q,a⟩) = ENNReal.ofReal (2*arcWidth n H q) := by
    let c := (a : ℝ)/q
    let w := arcWidth n H q
    have hset : arc n H ⟨q,a⟩ = Set.Icc (c-w) (c+w) := by
      ext t
      change |t-c| ≤ w ↔ c-w ≤ t ∧ t ≤ c+w
      rw [abs_le]
      constructor <;> intro ht <;> constructor <;> linarith [ht.1,ht.2]
    rw [hset,Real.volume_Icc]
    congr 1
    ring

  have volume_wide_le (n B H : ℕ) (hn : 0 < n) :
      volume (wide n B H) ≤ ENNReal.ofReal (4*(H : ℝ)*B/n) := by
    rw [wide_eq_arcs]
    refine (measure_biUnion_finset_le _ _).trans ?_
    unfold cutCenters
    rw [sum_sigma]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hrow (q : ℕ) (hq : q ∈ Icc 1 B) :
        (∑ a ∈ numSet q, volume (arc n H ⟨q,a⟩)) ≤ ENNReal.ofReal (4*(H : ℝ)/n) := by
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
      have hc : (numSet q).card ≤ q+1 := (card_filter_le ..).trans_eq (card_range _)
      simp only [volume_arc,sum_const,← ENNReal.ofReal_nsmul]
      apply ENNReal.ofReal_le_ofReal
      rw [nsmul_eq_mul]
      have hcR : ((numSet q).card : ℝ) ≤ 2*(q : ℝ) := by
        have hh : ((numSet q).card : ℝ) ≤ q+1 := by exact_mod_cast hc
        linarith only [hh,hqR]
      calc
        _ ≤ (2*(q : ℝ))*(2*arcWidth n H q) :=
          mul_le_mul_of_nonneg_right hcR (by unfold arcWidth; positivity)
        _ = _ := by
          unfold arcWidth
          field_simp [hnR.ne',show (q : ℝ) ≠ 0 by linarith only [hqR]]
          ring
    calc
      _ ≤ ∑ q ∈ Icc 1 B, ENNReal.ofReal (4*(H : ℝ)/n) := sum_le_sum hrow
      _ = _ := by
        rw [sum_const,← ENNReal.ofReal_nsmul]
        simp only [Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul]
        congr 1
        ring

  have integral_norm_over_wide_le (n B H : ℕ) (hn : 0 < n) (f : ℝ → ℂ)
      (hf : Continuous f) :
      (∫ t in Set.Icc 0 1 ∩ wide n B H, ‖f t‖) ≤
        Real.sqrt (4*(H : ℝ)*B/n)*Real.sqrt (∫ t : ℝ in 0..1, ‖f t‖^2) := by
    let S := Set.Icc (0 : ℝ) 1 ∩ wide n B H
    let ν := volume.restrict S
    have hs : S ≤ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left
    have hn0 : 0 ≤ 4*(H : ℝ)*B/n := by positivity
    have hvol : volume S ≤ ENNReal.ofReal (4*(H : ℝ)*B/n) :=
      (measure_mono Set.inter_subset_right).trans (volume_wide_le n B H hn)
    let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol)
    have hmono : ν ≤ volume.restrict (Set.Icc (0 : ℝ) 1) := Measure.restrict_mono hs le_rfl
    have hsq0 : IntegrableOn (fun t => ‖f t‖^2) (Set.Icc (0 : ℝ) 1) :=
      (hf.norm.pow 2).continuousOn.integrableOn_Icc
    have hsq' : Integrable (fun t => ‖f t‖^2) (volume.restrict (Set.Icc (0 : ℝ) 1)) := hsq0
    have hsq : Integrable (fun t => ‖f t‖^2) ν := hsq'.mono_measure hmono
    have hmem : MemLp (fun t => ‖f t‖) 2 ν :=
      (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).2 hsq
    have hconst : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ν := memLp_const 1
    have hLp := integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
      (ae_of_all ν (fun _ => (zero_le_one : (0 : ℝ) ≤ 1))) (ae_of_all ν (fun t => norm_nonneg (f t)))
      (by simpa using hconst) (by simpa using hmem)
    have hc : (∫ t : ℝ, (1 : ℝ) ∂ν) = (volume S).toReal := by
      rw [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
    have hC : (volume S).toReal ≤ 4*(H : ℝ)*B/n := by
      rw [← ENNReal.toReal_ofReal hn0]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    have henergy : (∫ t : ℝ, ‖f t‖^2 ∂ν) ≤ ∫ t : ℝ in 0..1, ‖f t‖^2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_mono_set hsq0 (ae_of_all _ (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hs)
    change (∫ t : ℝ, ‖f t‖ ∂ν) ≤ _
    exact (by simpa only [one_mul,Real.rpow_two,one_pow,← Real.sqrt_eq_rpow,hc] using hLp :
      (∫ t : ℝ, ‖f t‖ ∂ν) ≤ Real.sqrt (volume S).toReal * Real.sqrt (∫ t : ℝ, ‖f t‖^2 ∂ν)).trans
        (mul_le_mul (Real.sqrt_le_sqrt hC) (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))

  have sin_lower_of_band {x δ : ℝ} (hδ : 0 ≤ δ) (hl : δ ≤ x) (hu : x ≤ 1-δ) :
      2*δ ≤ |Real.sin (Real.pi*x)| := by
    by_cases hx : x ≤ 1/2
    · have h := Real.mul_le_sin (x := Real.pi*x) (mul_nonneg Real.pi_pos.le (hδ.trans hl))
          (by nlinarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
      have heq : 2/Real.pi*(Real.pi*x) = 2*x := by field_simp
      rw [heq] at h
      exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans (h.trans (le_abs_self _))
    · have hx0 : 0 ≤ 1-x := by linarith only [hδ,hu]
      have hx1 : 1-x ≤ 1/2 := by linarith only [le_of_not_ge hx]
      have h := Real.mul_le_sin (x := Real.pi*(1-x)) (by positivity)
          (by nlinarith only [mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le])
      have heq : 2/Real.pi*(Real.pi*(1-x)) = 2*(1-x) := by field_simp
      rw [heq, show Real.pi*(1-x) = Real.pi-Real.pi*x by ring, Real.sin_pi_sub] at h
      exact (by linarith only [hu] : 2*δ ≤ 2*(1-x)).trans (h.trans (le_abs_self _))

  have nonresonant_wave_le {q a v : ℕ} {β : ℝ} (hq : 0 < q) (hc : a.Coprime q)
      (hn : ¬q ∣ v) (hβ : |(v : ℝ)*β| ≤ 1/(2*(q : ℝ))) (l r : ℕ) :
      ‖wave v l r ((a : ℝ)/q+β)‖ ≤
        (q : ℝ)/min (Nat.mod (v*a) q) (q-Nat.mod (v*a) q) := by
    let j := (v*a)/q
    let s := Nat.mod (v*a) q
    let m := min s (q-s)
    let w : ℝ := (s : ℝ)/q+(v : ℝ)*β
    have hs₁ : 1 ≤ s := by
      by_contra h
      have he : s = 0 := by omega
      have hdiv := Nat.dvd_of_mod_eq_zero he
      exact hn (hc.symm.dvd_of_dvd_mul_right hdiv)
    have hsq : s < q := Nat.mod_lt _ hq
    have hm : 0 < m := Nat.lt_min.mpr ⟨by omega,by omega⟩
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hms : (m : ℝ) ≤ s := by exact_mod_cast min_le_left s (q-s)
    have hmqs : (m : ℝ) ≤ (q : ℝ)-s := by
      rw [← Nat.cast_sub hsq.le]
      exact_mod_cast (show m ≤ q-s from min_le_right ..)
    have hs₂ : (1 : ℝ) ≤ s := by exact_mod_cast hs₁
    have hsq' : (s : ℝ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hsq
    have hβ' := abs_le.mp hβ
    have hlow : (m : ℝ)/(2*q) ≤ w := by
      have hcalc : (m : ℝ)/(2*q) ≤ (s : ℝ)/q-1/(2*q) := by
        have hu : (s : ℝ)/q-1/(2*q) = (2*(s : ℝ)-1)/(2*q) := by
          field_simp [hq'.ne']
        rw [hu]
        exact div_le_div_of_nonneg_right (by linarith only [hms,hs₂]) (by positivity)
      exact hcalc.trans (by dsimp only [w]; linarith only [hβ'.1])
    have hhigh : w ≤ 1-(m : ℝ)/(2*q) := by
      have hcalc : (s : ℝ)/q+1/(2*q) ≤ 1-(m : ℝ)/(2*q) := by
        have he : (s : ℝ)/q+1/(2*q)+(m : ℝ)/(2*q) = (2*(s : ℝ)+1+m)/(2*q) := by
          field_simp [hq'.ne']
        have hh := (div_le_one (by positivity : 0 < (2 : ℝ)*q)).mpr
          (by linarith only [hmqs,hsq'] : 2*(s : ℝ)+1+m ≤ 2*q)
        rw [← he] at hh
        linarith only [hh]
      exact (by dsimp only [w]; linarith only [hβ'.2] : w ≤ (s : ℝ)/q+1/(2*q)).trans hcalc
    have hsine := sin_lower_of_band (by positivity : 0 ≤ (m : ℝ)/(2*q)) hlow hhigh
    have hshift : (v : ℝ)*((a : ℝ)/q+β) = w+(j : ℝ) := by
      have he : (s : ℝ)+(q : ℝ)*j = (v : ℝ)*a := by exact_mod_cast Nat.mod_add_div (v*a) q
      dsimp only [w]
      rw [mul_add]
      have hqeq : (v : ℝ)*((a : ℝ)/q) = (s : ℝ)/q+j := by
        field_simp [hq'.ne']
        linarith only [he]
      rw [hqeq]
      ring
    have he : |Real.sin (Real.pi*((v : ℝ)*((a : ℝ)/q+β)))| = |Real.sin (Real.pi*w)| := by
      rw [hshift, mul_add, mul_comm Real.pi (j : ℝ), Real.sin_add_nat_mul_pi, abs_mul, abs_pow]
      norm_num
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hh : (m : ℝ)/q ≤ |Real.sin (Real.pi*((v : ℝ)*((a : ℝ)/q+β)))| := by
      rw [he]
      convert hsine using 1
      field_simp [hq'.ne']
    have hsin : Real.sin (Real.pi*((v : ℝ)*((a : ℝ)/q+β))) ≠ 0 :=
      abs_pos.mp ((div_pos hmR hq').trans_le hh)
    have hbound := wave_sin v l r ((a : ℝ)/q+β) hsin
    have hm0 : 0 < (m : ℝ)/q := div_pos hmR hq'
    exact hbound.trans ((one_div_le_one_div_of_le hm0 hh).trans_eq (by
      change 1/((m : ℝ)/q) = (q : ℝ)/m
      field_simp [hq'.ne',hmR.ne']))

  have sum_inverse_residue_le (q : ℕ) :
      (∑ s ∈ Ioo 0 q, ((min s (q-s) : ℕ) : ℝ)⁻¹) ≤ 2*(1+Real.log q) := by
    have hsub : Ioo 0 q ⊆ Icc 1 q := by
      intro s hs
      have hh := mem_Ioo.mp hs
      exact mem_Icc.mpr (by omega)
    have hsum : (∑ s ∈ Ioo 0 q, (s : ℝ)⁻¹) ≤ 1+Real.log q :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inverse_Icc_le q)
    have hflip : (∑ s ∈ Ioo 0 q, ((q-s : ℕ) : ℝ)⁻¹) = ∑ s ∈ Ioo 0 q, (s : ℝ)⁻¹ := by
      refine sum_bij (fun s _ => q-s) ?_ ?_ ?_ ?_
      · intro s hs
        have h := mem_Ioo.mp hs
        exact mem_Ioo.mpr (by omega)
      · intro s hs t ht h
        have h₁ := mem_Ioo.mp hs
        have h₂ := mem_Ioo.mp ht
        omega
      · intro t ht
        have h := mem_Ioo.mp ht
        exact ⟨q-t,mem_Ioo.mpr (by omega),by omega⟩
      · intro s hs
        rfl
    calc
      _ ≤ ∑ s ∈ Ioo 0 q, ((s : ℝ)⁻¹+((q-s : ℕ) : ℝ)⁻¹) := by
        refine sum_le_sum fun s hs => ?_
        rcases le_total s (q-s) with h|h
        · rw [min_eq_left h]
          exact le_add_of_nonneg_right (by positivity)
        · rw [min_eq_right h]
          exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := by rw [sum_add_distrib,hflip]; linarith only [hsum]

  have sum_residue_kernel_le (q a V : ℕ) (hq : 0 < q) (hc : a.Coprime q) :
      (∑ v ∈ (Icc 1 V).filter (fun v => ¬q ∣ v),
          ((min (Nat.mod (v*a) q) (q-Nat.mod (v*a) q) : ℕ) : ℝ)⁻¹) ≤
        2*((V : ℝ)/q+1)*(1+Real.log q) := by
    let S := (Icc 1 V).filter (fun v => ¬q ∣ v)
    let T := Ioo 0 q
    let residue (v : ℕ) := Nat.mod (v*a) q
    let H (s : ℕ) : ℝ := ((min s (q-s) : ℕ) : ℝ)⁻¹
    have hmaps : (S : Set ℕ).MapsTo residue T := by
      intro v hv
      have hb := (mem_filter.mp (show v ∈ S from hv)).2
      refine mem_Ioo.mpr ⟨?_,Nat.mod_lt _ hq⟩
      refine Nat.zero_lt_of_ne_zero fun he => ?_
      exact hb (hc.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero he))
    have hcard (s : ℕ) : (S.filter (fun v => residue v = s)).card ≤ V/q+1 := by
      rw [← card_range (V/q+1)]
      refine card_le_card_of_injOn (fun v => v/q) ?_ ?_
      · intro v hv
        have hV := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (show v ∈ _ from hv)).1).1).2
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hV))
      · intro v hv w hw he
        have hv' := (mem_filter.mp (show v ∈ _ from hv)).2
        have hw' := (mem_filter.mp (show w ∈ _ from hw)).2
        have hmod : v ≡ w [MOD q] :=
          Nat.ModEq.cancel_right_of_coprime hc.symm.gcd_eq_one (hv'.trans hw'.symm)
        change Nat.mod v q = Nat.mod w q at hmod
        change v/q = w/q at he
        calc
          v = Nat.mod v q+q*(v/q) := (Nat.mod_add_div _ _).symm
          _ = Nat.mod w q+q*(w/q) := by rw [hmod,he]
          _ = w := Nat.mod_add_div _ _
    have hquot : (((V/q : ℕ) : ℝ)+1) ≤ (V : ℝ)/q+1 := by
      have h := (le_div_iff₀ (by exact_mod_cast hq : 0 < (q : ℝ))).mpr
        (by exact_mod_cast Nat.div_mul_le_self V q : ((V/q : ℕ) : ℝ)*q ≤ V)
      linarith only [h]
    change (∑ v ∈ S, H (residue v)) ≤ _
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc
      _ = ∑ s ∈ T, ((S.filter (fun v => residue v = s)).card : ℝ)*H s := by
        refine sum_congr rfl fun s hs => ?_
        calc
          _ = ∑ _v ∈ S.filter (fun v => residue v = s), H s := by
            refine sum_congr rfl fun v hv => ?_
            rw [(mem_filter.mp hv).2]
          _ = _ := by simp [nsmul_eq_mul]
      _ ≤ ∑ s ∈ T, ((V : ℝ)/q+1)*H s := by
        refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (by exact_mod_cast hcard s : ((S.filter (fun v => residue v = s)).card : ℝ) ≤
          (((V/q : ℕ) : ℝ)+1)).trans hquot
      _ ≤ _ := by
        rw [← mul_sum]
        have h := mul_le_mul_of_nonneg_left (sum_inverse_residue_le q)
          (by positivity : 0 ≤ (V : ℝ)/q+1)
        convert h using 1
        ring

  have norm_weighted_nonresonant_le (S : Finset (Sigma (fun _ : ℕ => ℕ))) (step lo hi : (Sigma (fun _ : ℕ => ℕ)) → ℕ)
      (weight : (Sigma (fun _ : ℕ => ℕ)) → ℂ) {q a V : ℕ} {β W : ℝ} (hq : 0 < q) (hc : a.Coprime q)
      (hW : 0 ≤ W) (hβ : |(V : ℝ)*β| ≤ 1/(2*(q : ℝ)))
      (hstep : ∀ i ∈ S, 0 < step i ∧ step i ≤ V)
      (hw : ∀ v ∈ Icc 1 V, ∑ i ∈ S.filter (fun i => step i = v), ‖weight i‖ ≤ W) :
      ‖∑ i ∈ S.filter (fun i => ¬q ∣ step i),
          weight i*wave (step i) (lo i) (hi i) ((a : ℝ)/q+β)‖ ≤
        2*W*((V : ℝ)+q)*(1+Real.log q) := by
    classical
    let S' := S.filter (fun i => ¬q ∣ step i)
    let T := (Icc 1 V).filter (fun v => ¬q ∣ v)
    let term (i : (Sigma (fun _ : ℕ => ℕ))) := weight i*wave (step i) (lo i) (hi i) ((a : ℝ)/q+β)
    let K (v : ℕ) : ℝ := (q : ℝ)/min (Nat.mod (v*a) q) (q-Nat.mod (v*a) q)
    have hmaps : (S' : Set (Sigma (fun _ : ℕ => ℕ))).MapsTo step T := by
      intro i hi'
      obtain ⟨hi,hn⟩ := mem_filter.mp (show i ∈ S' from hi')
      exact mem_filter.mpr ⟨mem_Icc.mpr (hstep i hi),hn⟩
    have hβ' (v : ℕ) (hv : v ≤ V) : |(v : ℝ)*β| ≤ 1/(2*(q : ℝ)) := by
      refine (show |(v : ℝ)*β| ≤ |(V : ℝ)*β| from ?_).trans hβ
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) V)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (abs_nonneg _)
    have hvbound (v : ℕ) (hv : v ∈ T) : ∑ i ∈ S'.filter (fun i => step i=v), ‖term i‖ ≤ W*K v := by
      have hv' := mem_filter.mp hv
      calc
        _ ≤ ∑ i ∈ S'.filter (fun i => step i=v), ‖weight i‖*K v := by
          refine sum_le_sum fun i hmem => ?_
          have hstep' := (mem_filter.mp hmem).2
          change ‖weight i*wave (step i) (lo i) (hi i) _‖ ≤ _
          rw [norm_mul,hstep']
          exact mul_le_mul_of_nonneg_left (nonresonant_wave_le hq hc hv'.2
            (hβ' v (mem_Icc.mp hv'.1).2) (lo i) (hi i)) (norm_nonneg _)
        _ ≤ _ := by
          rw [← sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [K]; positivity)
          refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => norm_nonneg _)).trans (hw v hv'.1)
          exact filter_subset_filter _ (filter_subset _ _)
    change ‖∑ i ∈ S', term i‖ ≤ _
    calc
      _ ≤ ∑ i ∈ S', ‖term i‖ := norm_sum_le _ _
      _ = ∑ v ∈ T, ∑ i ∈ S'.filter (fun i => step i=v), ‖term i‖ :=
        (sum_fiberwise_of_maps_to hmaps (fun i => ‖term i‖)).symm
      _ ≤ ∑ v ∈ T, W*K v := sum_le_sum hvbound
      _ ≤ _ := by
        have he : (∑ v ∈ T, W*K v) = W*q*∑ v ∈ T, ((min (Nat.mod (v*a) q) (q-Nat.mod (v*a) q) : ℕ) : ℝ)⁻¹ := by
          rw [mul_sum]
          refine sum_congr rfl fun v _ => ?_
          simp only [K,div_eq_mul_inv,mul_assoc]
        rw [he]
        have h := mul_le_mul_of_nonneg_left (sum_residue_kernel_le q a V hq hc)
          (mul_nonneg hW (Nat.cast_nonneg q))
        refine h.trans_eq ?_
        field_simp [show (q : ℝ) ≠ 0 from by exact_mod_cast hq.ne']

  have norm_weighted_nonresonant_on_arc_le (S : Finset (Sigma (fun _ : ℕ => ℕ))) (step lo hi : (Sigma (fun _ : ℕ => ℕ)) → ℕ)
      (weight : (Sigma (fun _ : ℕ => ℕ)) → ℂ) {n H q a V : ℕ} {t W : ℝ} (hn : 0 < n) (hq : 0 < q) (hc : a.Coprime q)
      (hW : 0 ≤ W) (hwidth : 2*H*V ≤ n) (ht : |t-(a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n))
      (hstep : ∀ i ∈ S, 0 < step i ∧ step i ≤ V)
      (hw : ∀ v ∈ Icc 1 V, ∑ i ∈ S.filter (fun i => step i = v), ‖weight i‖ ≤ W) :
      ‖∑ i ∈ S.filter (fun i => ¬q ∣ step i), weight i*wave (step i) (lo i) (hi i) t‖ ≤
        2*W*((V : ℝ)+q)*(1+Real.log q) := by
    let β := t-(a : ℝ)/q
    have hβ : |(V : ℝ)*β| ≤ 1/(2*(q : ℝ)) := by
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
      have hh : (2 : ℝ)*H*V ≤ n := by exact_mod_cast hwidth
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) V)]
      refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hh hqR.le]
    have h := norm_weighted_nonresonant_le S step lo hi weight hq hc hW hβ hstep hw
    have he : (a : ℝ)/q+β = t := by dsimp [β]; ring
    simpa only [he] using h

  let nonresBasePolynomial (S : Finset (Sigma (fun _ : ℕ => ℕ))) (step lo hi : (Sigma (fun _ : ℕ => ℕ)) → ℕ) (weight : (Sigma (fun _ : ℕ => ℕ)) → ℂ)
      (n B H : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ cutCenters B, (arc n H i).indicator (fun x =>
      ∑ j ∈ S.filter (fun j => ¬i.1 ∣ step j), weight j*wave (step j) (lo j) (hi j) x) t

  have nonresBaseIntegral (S : Finset (Sigma (fun _ : ℕ => ℕ))) (step lo hi : (Sigma (fun _ : ℕ => ℕ)) → ℕ)
      (weight : (Sigma (fun _ : ℕ => ℕ)) → ℂ) {n B H V : ℕ} {W : ℝ} (hn : 0 < n) (hB : 0 < B) (hW : 0 ≤ W)
      (hwidth : 2*H*B < n) (hstepWidth : 2*H*V ≤ n)
      (hstep : ∀ i ∈ S, 0 < step i ∧ step i ≤ V)
      (hw : ∀ v ∈ Icc 1 V, ∑ i ∈ S.filter (fun i => step i = v), ‖weight i‖ ≤ W)
      (A : ℝ → ℂ) (hA : Continuous A) :
      ‖∫ t : ℝ in 0..1, A t*nonresBasePolynomial S step lo hi weight n B H t‖ ≤
        2*W*((V : ℝ)+B)*(1+Real.log B)*Real.sqrt (4*(H : ℝ)*B/n)*
          Real.sqrt (∫ t : ℝ in 0..1, ‖A t‖^2) := by
    let P := nonresBasePolynomial S step lo hi weight n B H
    let C := 2*W*((V : ℝ)+B)*(1+Real.log B)
    let Ω := Set.Icc (0 : ℝ) 1 ∩ wide n B H
    have hlnB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    have hP0 (t : ℝ) (ht : t ∉ wide n B H) : P t = 0 := by
      unfold P nonresBasePolynomial
      refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
      intro h
      apply ht
      rw [wide_eq_arcs]
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,h⟩⟩
    have hP (t : ℝ) : ‖P t‖ ≤ C := by
      by_cases ht : t ∈ wide n B H
      · have hh := ht
        rw [wide_eq_arcs] at hh
        obtain ⟨⟨q,a⟩,hidx,ha⟩ := by simpa only [Set.mem_iUnion] using hh
        let i : Sigma (fun _ : ℕ => ℕ) := ⟨q,a⟩
        have hpar : (1 ≤ q ∧ q ≤ B) ∧ (a ∈ range (q+1) ∧ a.Coprime q) := by
          simpa only [cutCenters,mem_sigma,mem_Icc,numSet,mem_filter] using hidx
        have heq : P t = ∑ j ∈ S.filter (fun j => ¬q ∣ step j),
            weight j*wave (step j) (lo j) (hi j) t := by
          unfold P nonresBasePolynomial
          rw [sum_eq_single_of_mem i hidx]
          · exact Set.indicator_of_mem ha _
          · intro k hk hne
            refine Set.indicator_of_notMem ?_ _
            intro hkt
            exact Set.disjoint_left.mp (arcs_disjoint hn hwidth hk hidx hne) hkt ha
        rw [heq]
        refine (norm_weighted_nonresonant_on_arc_le S step lo hi weight hn
          hpar.1.1 hpar.2.2 hW hstepWidth ha hstep hw).trans ?_
        have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hpar.1.1)
        have hlog : Real.log (q : ℝ) ≤ Real.log (B : ℝ) :=
          Real.log_le_log (by exact_mod_cast hpar.1.1 : (0 : ℝ) < q) (by exact_mod_cast hpar.1.2)
        dsimp only [C]
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hh : (q : ℝ) ≤ B := by exact_mod_cast hpar.1.2
          linarith only [hh]
        · linarith only [hlog]
        · positivity
        · positivity
      · rw [hP0 t ht,norm_zero]
        exact hC
    have hmeas : Measurable P := by
      unfold P nonresBasePolynomial
      refine Finset.measurable_fun_sum _ fun i _ => Measurable.indicator ?_ (arc_measurable n H i)
      exact (show Continuous (fun x => ∑ j ∈ S.filter (fun j => ¬i.1 ∣ step j),
          weight j*wave (step j) (lo j) (hi j) x) from by unfold wave phase; fun_prop).measurable
    have heq : (fun t => A t*P t) = (wide n B H).indicator (fun t => A t*P t) := by
      funext t
      by_cases ht : t ∈ wide n B H
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht,hP0 t ht,mul_zero]
    have hprod : (∫ t : ℝ in 0..1, A t*P t) = ∫ t in Ω, A t*P t := by
      calc
        _ = ∫ t : ℝ in 0..1, (wide n B H).indicator (fun x => A x*P x) t :=
          congrArg (fun F : ℝ → ℂ => ∫ t : ℝ in 0..1, F t) heq
        _ = _ := by
          rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
            setIntegral_indicator (wide_measurable n B H)]
    have hdom : IntegrableOn (fun t => C*‖A t‖) Ω :=
      ((continuous_const.mul hA.norm).continuousOn.integrableOn_Icc).mono_set Set.inter_subset_left
    have hpoint (t : ℝ) : ‖A t*P t‖ ≤ C*‖A t‖ := by
      rw [norm_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hP t) (norm_nonneg _)
    have hInt : IntegrableOn (fun t => A t*P t) Ω :=
      (show Integrable (fun t => C*‖A t‖) (volume.restrict Ω) from hdom).mono'
        (hA.measurable.mul hmeas).aestronglyMeasurable (ae_of_all _ hpoint)
    rw [hprod]
    calc
      _ ≤ ∫ t in Ω, ‖A t*P t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ω, C*‖A t‖ := integral_mono hInt.norm hdom hpoint
      _ ≤ _ := by
        rw [integral_const_mul]
        have h := mul_le_mul_of_nonneg_left (integral_norm_over_wide_le n B H hn A hA) hC
        simpa only [C,mul_assoc] using h

  have prove_nonresonant_child : longNonresonantTerm := by
    dsimp only [longNonresonantTerm]
    intro S v l r w n B H V W f hn hB hW hwidth hstepWidth hstep hw hf
    have h := nonresBaseIntegral S v l r w hn hB
      hW hwidth hstepWidth hstep hw f hf
    have hnum (q : ℕ) : numSet q = (Icc 0 q).filter (fun a => a.Coprime q) := by
      ext x
      simp [numSet]
    simpa only [nonresBasePolynomial,cutCenters,sum_sigma,hnum,arc,
      Real.fourierChar_apply,wave,phase] using h

  exact prove_nonresonant_child
