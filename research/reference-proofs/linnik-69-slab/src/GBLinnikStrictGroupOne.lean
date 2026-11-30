import GBLinnikMinor
import GBLinnikPrimeReplacement

open MeasureTheory Set
noncomputable section
namespace GBLinnikStrictGroupOne

theorem square_energy_difference (S M : ℂ) :
    |‖S‖^2-‖M‖^2| ≤ ‖S^2-M^2‖ := by
  have h := abs_norm_sub_norm_le (S^(2:ℕ)) (M^(2:ℕ))
  rw [Complex.norm_pow,Complex.norm_pow] at h
  exact h

theorem core_pointwise (S M w : ℂ) {b H : ℝ} (hw : ‖w‖≤1) (hb : 0≤b) (hbH : b≤H) :
    (M^2*w).re+b*‖M‖^2-‖S^2-M^2‖-H*‖S^2-M^2‖ ≤ (S^2*w).re+b*‖S‖^2 := by
  have he : (M^2*w).re-(S^2*w).re ≤ ‖S^2-M^2‖ := by
    have h := Complex.re_le_norm ((M^2-S^2)*w)
    rw [sub_mul,Complex.sub_re] at h
    refine h.trans ?_
    rw [← sub_mul,norm_mul,norm_sub_rev]
    exact mul_le_of_le_one_right (norm_nonneg _) hw
  have hb' := square_energy_difference M S
  rw [norm_sub_rev] at hb'
  have q := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb') hb
  rw [mul_sub] at q
  have h := mul_le_mul_of_nonneg_right hbH (norm_nonneg (S^2-M^2))
  linarith only [he,q,h]

theorem noncore_pointwise (S M w : ℂ) {b : ℝ} (hw : ‖w‖≤1) (hb : 0≤b) (hb1 : b≤1) :
    (b-‖w‖)*‖M‖^2-‖S^2-M^2‖ ≤ (S^2*w).re+b*‖S‖^2 := by
  have hRe := (abs_le.mp (Complex.abs_re_le_norm (S^2*w))).1
  rw [norm_mul,Complex.norm_pow] at hRe
  have hab : |b-‖w‖| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith [norm_nonneg w]⟩
  have hq : (b-‖w‖)*(‖M‖^2-‖S‖^2) ≤ ‖S^2-M^2‖ := by
    have hA := square_energy_difference M S
    rw [norm_sub_rev] at hA
    calc
      _ ≤ |(b-‖w‖)*(‖M‖^2-‖S‖^2)| := le_abs_self _
      _ = |b-‖w‖| * |‖M‖^2-‖S‖^2| := abs_mul _ _
      _ ≤ 1*‖S^2-M^2‖ := mul_le_mul hab hA (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  nlinarith only [hRe,hq]

/-- With the same real clipping coefficient on the whole major region, a
model replacement costs once everywhere and H additionally on the core only.
In particular the noncore model contribution is retained in full. -/
theorem major_bound {S M w : ℝ → ℂ} {g : ℝ → ℝ} {A B : Set ℝ} {H : ℝ}
    (hH : 0≤H) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (hS : IntegrableOn (fun t => (S t^2*w t).re) B)
    (hQ : IntegrableOn (fun t => g t*‖S t‖^2) B)
    (hE : IntegrableOn (fun t => ‖S t^2-M t^2‖) B)
    (hR : IntegrableOn (fun t => (M t^2*w t).re) A)
    (hP : IntegrableOn (fun t => ‖w t‖*‖M t‖^2) (B \ A))
    (hM : IntegrableOn (fun t => g t*‖M t‖^2) B)
    (hw : ∀ t ∈ B, ‖w t‖≤1)
    (hg : ∀ t ∈ B, 0≤g t ∧ g t≤1)
    (hH1 : H≤1) :
    (∫ t in A, (M t^2*w t).re) - (∫ t in B \ A, ‖w t‖*‖M t‖^2) +
      H*(∫ t in B, g t*‖M t‖^2) -
      (∫ t in B, ‖S t^2-M t^2‖) - H*(∫ t in A, ‖S t^2-M t^2‖)
      ≤ (∫ t in B, (S t^2*w t).re) + H*(∫ t in B, g t*‖S t‖^2) := by
  have hI : IntegrableOn (fun t => (S t^2*w t).re+H*(g t*‖S t‖^2)) B :=
    hS.add (hQ.const_mul _)
  have hC (t : ℝ) (ht : t∈B) : 0≤H*g t ∧ H*g t≤H :=
    ⟨mul_nonneg hH (hg t ht).1,mul_le_of_le_one_right hH (hg t ht).2⟩
  have hsub : B \ A ⊆ B := sdiff_subset
  have hI₁ : IntegrableOn
     (fun t => (M t^2*w t).re+H*(g t*‖M t‖^2)-‖S t^2-M t^2‖-H*‖S t^2-M t^2‖) A :=
    ((hR.add ((hM.mono_set hAB).const_mul _)).sub (hE.mono_set hAB)).sub
      ((hE.mono_set hAB).const_mul _)
  have hI₂ : IntegrableOn
      (fun t => H*(g t*‖M t‖^2)-‖w t‖*‖M t‖^2-‖S t^2-M t^2‖) (B \ A) :=
    (((hM.mono_set hsub).const_mul _).sub hP).sub (hE.mono_set hsub)
  have h1 := setIntegral_mono_on hI₁ (hI.mono_set hAB) hA (fun t ht => by
    have h := core_pointwise (S t) (M t) (w t) (hw t (hAB ht))
      (hC t (hAB ht)).1 (hC t (hAB ht)).2
    simpa only [mul_assoc] using h)
  /- Monotonicity on the complement needs no separate Borel hypothesis for B:
     the pointwise comparison is available on the entire restricted space
     when B is measurable.  We use the a.e. version through this subset. -/
  have h2 := setIntegral_mono_on hI₂ (hI.mono_set hsub)
    (show MeasurableSet (B \ A) from by
      exact hB.diff hA) (fun t ht => by
    have hc := hC t ht.1
    have h := noncore_pointwise (S t) (M t) (w t) (hw t ht.1) hc.1 (hc.2.trans hH1)
    simpa only [sub_mul,mul_assoc] using h)
  have hA1 : IntegrableOn (fun t => H*(g t*‖M t‖^2)) A :=
    (hM.mono_set hAB).const_mul _
  have hA2 : IntegrableOn (fun t => (M t^2*w t).re+H*(g t*‖M t‖^2)) A := hR.add hA1
  have hA3 : IntegrableOn (fun t => (M t^2*w t).re+H*(g t*‖M t‖^2)-‖S t^2-M t^2‖) A :=
    hA2.sub (hE.mono_set hAB)
  have hA4 : IntegrableOn (fun t => H*‖S t^2-M t^2‖) A :=
    (hE.mono_set hAB).const_mul _
  have hA5 : IntegrableOn (fun t => H*(g t*‖S t‖^2)) A :=
    (hQ.mono_set hAB).const_mul _
  rw [integral_sub hA3 hA4,integral_sub hA2 (hE.mono_set hAB),integral_add hR hA1,
    integral_const_mul,integral_const_mul,integral_add (hS.mono_set hAB) hA5,
    integral_const_mul] at h1
  have hB1 : IntegrableOn (fun t => H*(g t*‖M t‖^2)) (B \ A) :=
    (hM.mono_set hsub).const_mul _
  have hB2 : IntegrableOn (fun t => H*(g t*‖M t‖^2)-‖w t‖*‖M t‖^2) (B \ A) :=
    hB1.sub hP
  have hB3 : IntegrableOn (fun t => H*(g t*‖S t‖^2)) (B \ A) :=
    (hQ.mono_set hsub).const_mul _
  rw [integral_sub hB2 (hE.mono_set hsub),integral_sub hB1 hP,integral_const_mul,
    integral_add (hS.mono_set hsub) hB3,integral_const_mul] at h2
  have split (f : ℝ → ℝ) (hf : IntegrableOn f B) :
      (∫ t in A, f t)+(∫ t in B \ A, f t) = ∫ t in B, f t := by
    have hd : Disjoint (B \ A) A := disjoint_sdiff_self_right.symm
    rw [add_comm, ← setIntegral_union hd hA (hf.mono_set hsub) (hf.mono_set hAB),
      sdiff_union_of_subset hAB]
  have hMM := congrArg (fun x : ℝ => H*x) (split _ hM)
  have hQQ := congrArg (fun x : ℝ => H*x) (split _ hQ)
  simp only [mul_add] at hMM hQQ
  linarith only [h1,h2,split _ hE,split _ hS,hMM,hQQ]

#print axioms major_bound
end GBLinnikStrictGroupOne

namespace GBLinnikStrictGroupOne

/-- Pure final accounting, with the strict Group-1 convention. This real
identity can be applied before or after dividing by twice the taper energy. -/
theorem assemble {Jmaj Jmin Jcore Eloss Emodel Etotal Emajor Eminor Eone
    errorAll errorOne excess dyadic H : ℝ}
    (hA : Jcore-Eloss+H*Emodel-errorAll-H*errorOne ≤ Jmaj+H*Emajor)
    (hB : -H*Eminor-excess-dyadic ≤ Jmin)
    (hE : Emajor+Eminor=Etotal) :
    Jcore-Eloss-H*(Etotal-Emodel)-excess-errorAll-H*errorOne-dyadic ≤ Jmaj+Jmin := by
  rw [← hE]
  linarith only [hA,hB]

end GBLinnikStrictGroupOne
#print axioms GBLinnikStrictGroupOne.assemble
