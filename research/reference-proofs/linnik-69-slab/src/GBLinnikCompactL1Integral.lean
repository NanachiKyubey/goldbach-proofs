import GBLinnikCompactL1Table

open MeasureTheory
namespace GBLinnikCompactL1
open GBLinnikLaplaceTail

private theorem cast_dbl (x : ℚ) : (dblQ x : ℝ) = dbl (x:ℝ) := by
  unfold dblQ dbl
  simp [Rat.cast_max]

private theorem certified_cell (i : ℕ) (hi : check i = true) (v : ℝ)
    (hl : (l i : ℝ) ≤ v) (hu : v ≤ (u1 i : ℝ)) :
    ‖kernel (6/5) v‖ ≤ (b i : ℝ) := by
  have ht := of_decide_eq_true hi
  change D i ≤ 1/2 ∧ 0 ≤ d1 i ∧ _ at ht
  obtain ⟨hD,hd1,harith⟩ := ht
  have hD' : (D i : ℝ) ≤ 1/2 := by
    have h : (D i : ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr hD
    push_cast at h
    exact h
  have hd1' : 0 ≤ (d1 i : ℝ) := by exact_mod_cast hd1
  have hL : (l i : ℝ) = (i:ℝ)/64 := by simp [l]
  have hU : (u1 i : ℝ) = ((i:ℝ)+1)/64 := by simp [u1]
  have h0 : 0 ≤ (l i : ℝ) := by rw [hL]; positivity
  refine cell_bound (m := (m i:ℤ)) (D := (D i:ℝ)) (d₀ := (l i:ℝ))
    (d₁ := (d1 i:ℝ)) (d₂ := (l i:ℝ)+1) (B := (b i:ℝ)) hD' ?_ h0 hd1' ?_ ?_ ?_ ?_ ?_ ?_
  · unfold D
    simp only [Rat.cast_max, Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, Int.cast_natCast]
    apply abs_le.mpr
    constructor
    · have hh := neg_abs_le ((l i : ℝ)-(m i:ℝ))
      linarith [le_max_left (|(l i:ℝ)-(m i:ℝ)|) (|(u1 i:ℝ)-(m i:ℝ)|)]
    · have hh := le_abs_self ((u1 i : ℝ)-(m i:ℝ))
      linarith [le_max_right (|(l i:ℝ)-(m i:ℝ)|) (|(u1 i:ℝ)-(m i:ℝ)|)]
  · linarith
  · unfold b; push_cast; positivity
  · exact hl.trans (le_abs_self _)
  · unfold d1
    split_ifs with h
    · push_cast
      linarith [neg_abs_le (v-1)]
    · push_cast
      linarith [le_abs_self (v-1)]
  · linarith [le_abs_self (v+1)]
  · apply (Rat.cast_le (K := ℝ)).2 at harith
    push_cast [cast_dbl] at harith
    simpa only [cast_dbl] using harith

private theorem norm_even (v : ℝ) :
    ‖kernel (6/5) (-v)‖ = ‖kernel (6/5) v‖ := by
  have hu₁ (x : ℝ) : u (6/5) x + c = u (6/5) (x-1) := by
    unfold u c
    push_cast
    ring
  have hu₂ (x : ℝ) : u (6/5) x - c = u (6/5) (x+1) := by
    unfold u c
    push_cast
    ring
  have h (x : ℝ) : ‖kernel (6/5) x‖^2 =
    (2*Real.pi^2)^2 * (Real.exp (6/5)^2 + 1 - 2*Real.exp (6/5)*Real.cos (2*Real.pi*x)) /
    (( (6/5)^2+(2*Real.pi*x)^2) * ((6/5)^2+(2*Real.pi*(x-1))^2) *
      ((6/5)^2+(2*Real.pi*(x+1))^2)) := by
    unfold kernel
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_pow,
      numerator_sq, norm_mul, norm_mul, mul_pow, mul_pow, hu₁, hu₂]
    simp only [mul_pow, denom_factor]
  have he : ‖kernel (6/5) (-v)‖^2 = ‖kernel (6/5) v‖^2 := by
    rw [h, h, show 2*Real.pi*(-v)=-(2*Real.pi*v) by ring, Real.cos_neg]
    congr 1
    ring
  nlinarith [norm_nonneg (kernel (6/5) (-v)), norm_nonneg (kernel (6/5) v)]

theorem full_l1_from_certificate (hcheck : ∀ i < 1024, check i = true)
    (hSum : (∑ i ∈ Finset.range 1024, (b i : ℝ)) ≤ 66.508) :
    (∫ v, ‖kernel (6/5) v‖) ≤ 2.081 := by
  let f : ℝ → ℝ := fun v => ‖kernel (6/5) v‖
  have hc : Continuous f := (kernel_continuous (6/5) (by norm_num)).norm
  have hI : Integrable f := (kernel_integrable (6/5) (by norm_num)).norm
  have hc' : Continuous (fun x : ℝ => f (16*x)) := hc.comp (continuous_const.mul continuous_id)
  have h₀ := GBLinnikCompactL1Cells.integrate_cell_envelope 10 measurableSet_Ico
    (Set.Subset.refl (Set.Ico 0 1)) (fun x => f (16*x)) (fun i => (b i:ℝ))
    (hc'.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ico_subset_Icc_self)
    (by intro k _; unfold b; push_cast; positivity) (by
      intro x _ k hk hx
      apply certified_cell k (hcheck k (by norm_num at hk ⊢; exact hk))
      · have h := hx.1
        change (k:ℝ)/(2:ℝ)^10 ≤ x at h
        simp only [l, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        norm_num at h ⊢
        linarith
      · have h := hx.2
        change (((k:ℤ)+1:ℤ):ℝ)/(2:ℝ)^10 > x at h
        push_cast at h
        simp only [u1,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]
        norm_num at h ⊢
        linarith)
  have hs₁ : (∫ x in (0:ℝ)..1, f (16*x)) ≤ 66.508/1024 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ico]
    exact (by
      norm_num at h₀
      exact h₀.trans (div_le_div_of_nonneg_right hSum (by norm_num)))
  have hs₂ : (∫ v in (0:ℝ)..16, f v) ≤ 66.508/64 := by
    have h := intervalIntegral.smul_integral_comp_mul_left f (a := (0:ℝ)) (b := (1:ℝ)) (16:ℝ)
    simp only [mul_zero,mul_one,smul_eq_mul] at h
    rw [← h]
    linarith
  have hn : (∫ v in (-16:ℝ)..0, f v) = ∫ v in (0:ℝ)..16, f v := by
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := (16:ℝ)) f
    simp only [f, norm_even, neg_zero] at h
    exact h.symm
  have ha : (∫ v in (Set.Icc (-16:ℝ) 16), f v) ≤ 2*(66.508/64) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-16) 0) (hc.intervalIntegrable 0 16), hn]
    linarith
  have htail : (Set.Icc (-16:ℝ) 16)ᶜ = {v : ℝ | 16 < |v|} := by
    ext x
    change ¬ (-16 ≤ x ∧ x ≤ 16) ↔ 16 < |x|
    rw [← abs_le, not_le]
  rw [← integral_add_compl measurableSet_Icc hI, htail]
  have ht := moment_zero
  change (∫ v in {v : ℝ | 16 < |v|}, f v) ≤ 0.001349 at ht
  linarith
#print axioms full_l1_from_certificate

end GBLinnikCompactL1
