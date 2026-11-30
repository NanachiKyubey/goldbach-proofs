import Mathlib

open scoped BigOperators ComplexConjugate

namespace Conjectures.Cuts.Taska224db9a8d4c9463095a3bd4_aux

noncomputable def eFn (t : ℝ) : ℂ :=
  Complex.exp ((↑((2 : ℝ) * Real.pi * t) : ℂ) * Complex.I)

noncomputable def sFn (w : ℕ → ℝ) (n : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((w k : ℝ) : ℂ) * eFn ((k : ℝ) * α)

lemma continuous_eFn : Continuous eFn :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id : Continuous (fun t : ℝ => 2 * Real.pi * t))).mul
      continuous_const)

lemma continuous_sFn (w : ℕ → ℝ) (n : ℕ) : Continuous (sFn w n) := by
  unfold sFn
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_eFn.comp
      (continuous_const.mul continuous_id : Continuous (fun α : ℝ => (k : ℝ) * α)))

lemma sum_range_const (M : ℕ) (c : ℝ) :
    (∑ _n ∈ Finset.range (M + 1), c) = ((M : ℝ) + 1) * c := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

lemma integral_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume 0 1) :
    ∫ α in (0 : ℝ)..(1 : ℝ), ∑ i ∈ s, F i α =
      ∑ i ∈ s, ∫ α in (0 : ℝ)..(1 : ℝ), F i α := by
  classical
  revert hF
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hF
    have hFa : IntervalIntegrable (F a) MeasureTheory.volume 0 1 := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume 0 1 :=
      fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun α => ∑ i ∈ s, F i α) MeasureTheory.volume 0 1 :=
      (IntervalIntegrable.sum s hFs).congr fun α _ => Finset.sum_apply α s F
    have hL : (fun α => ∑ i ∈ insert a s, F i α) = (fun α => F a α + ∑ i ∈ s, F i α) := by
      funext α
      exact Finset.sum_insert ha
    rw [hL, intervalIntegral.integral_add hFa hsum, Finset.sum_insert ha, ih hFs]

lemma intervalIntegrable_indicator {f : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : Continuous f) :
    IntervalIntegrable (fun α => s.indicator f α) MeasureTheory.volume 0 1 := by
  have h1 : MeasureTheory.IntegrableOn (fun α => s.indicator f α) (Set.Ioc 0 1) MeasureTheory.volume :=
    (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hs
  refine ⟨h1, ?_⟩
  have hempty : Set.Ioc (1 : ℝ) 0 = ∅ := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    linarith
  rw [hempty]
  exact MeasureTheory.integrableOn_empty

private lemma norm_one_sub_exp (t : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((t : ℂ) * Complex.I)‖ = 2 * |Real.sin (t / 2)| := by
  have h : (t : ℂ) * Complex.I = Complex.I * (t : ℂ) := mul_comm _ _
  rw [norm_sub_rev, h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma sin_pi_mul_ge (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have hx1' : Real.pi * x ≤ Real.pi / 2 := by
    calc Real.pi * x ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have h := Real.mul_le_sin (x := Real.pi * x) (by positivity) hx1'
  have hpi : (2 : ℝ) / Real.pi * (Real.pi * x) = 2 * x := by
    field_simp [Real.pi_ne_zero]
  linarith

private lemma abs_sin_pi_mul_gt (α r : ℝ) (hr : 0 < r) (hα1 : r < α) (hα2 : α < 1 - r) :
    2 * r < |Real.sin (Real.pi * α)| := by
  rcases le_or_gt α (1 / 2) with h | h
  · have h1 : 2 * α ≤ Real.sin (Real.pi * α) := sin_pi_mul_ge α (by linarith) h
    rw [abs_of_pos (by linarith)]
    linarith
  · have hx : 1 - α ≤ 1 / 2 := by linarith
    have h2 : 2 * (1 - α) ≤ Real.sin (Real.pi * (1 - α)) :=
      sin_pi_mul_ge (1 - α) (by linarith) hx
    have h3 : Real.sin (Real.pi * (1 - α)) = Real.sin (Real.pi * α) := by
      have h4 : Real.pi * (1 - α) = Real.pi - Real.pi * α := by ring
      rw [h4, Real.sin_pi_sub]
    rw [h3] at h2
    rw [abs_of_pos (by linarith)]
    linarith

lemma kernel_bound (n : ℕ) {α r : ℝ} (hr : 0 < r) (hα1 : r < α) (hα2 : α < 1 - r) :
    ‖∑ m ∈ Finset.Icc n (2 * n), eFn (-(m : ℝ) * α)‖ ≤ 1 / (2 * r) := by
  set z : ℂ := Complex.exp ((↑((2 : ℝ) * Real.pi * (-(1 : ℝ) * α)) : ℂ) * Complex.I)
  have hznorm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hterm : ∀ m : ℕ, eFn (-(m : ℝ) * α) = z ^ m := by
    intro m
    have h : (↑((2 : ℝ) * Real.pi * (-(m : ℝ) * α)) : ℂ) * Complex.I
        = (m : ℂ) * ((↑((2 : ℝ) * Real.pi * (-(1 : ℝ) * α)) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [show eFn (-(m : ℝ) * α) =
        Complex.exp ((↑((2 : ℝ) * Real.pi * (-(m : ℝ) * α)) : ℂ) * Complex.I) from rfl, h,
      Complex.exp_nat_mul]
  have hgeo : (1 - z) * ∑ m ∈ Finset.Icc n (2 * n), z ^ m = z ^ n - z ^ (2 * n + 1) := by
    have hIcc : Finset.Icc n (2 * n) = Finset.Ico n (2 * n + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hfac : ∑ k ∈ Finset.range (n + 1), z ^ (n + k)
        = z ^ n * ∑ k ∈ Finset.range (n + 1), z ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_add]
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hsub : 2 * n + 1 - n = n + 1 := by omega
    rw [hsub, hfac]
    calc (1 - z) * (z ^ n * ∑ k ∈ Finset.range (n + 1), z ^ k)
      _ = z ^ n * ((1 - z) * ∑ k ∈ Finset.range (n + 1), z ^ k) := by ring
      _ = z ^ n * (1 - z ^ (n + 1)) := by rw [mul_neg_geom_sum]
      _ = z ^ n - z ^ (2 * n + 1) := by
        rw [mul_sub, mul_one, ← pow_add]
        have : n + (n + 1) = 2 * n + 1 := by omega
        rw [this]
  have hnorm1 : ‖(1 : ℂ) - z‖ = 2 * |Real.sin (Real.pi * α)| := by
    have h := norm_one_sub_exp ((2 : ℝ) * Real.pi * (-(1 : ℝ) * α))
    have h2 : (2 : ℝ) * Real.pi * (-(1 : ℝ) * α) / 2 = -(Real.pi * α) := by ring
    rw [h2, Real.sin_neg, abs_neg] at h
    exact h
  have hsin : 2 * r < |Real.sin (Real.pi * α)| := abs_sin_pi_mul_gt α r hr hα1 hα2
  have hpos : 0 < ‖(1 : ℂ) - z‖ := by linarith
  have hS : ‖∑ m ∈ Finset.Icc n (2 * n), z ^ m‖ ≤ 2 / ‖(1 : ℂ) - z‖ := by
    have hn : ‖(1 - z) * ∑ m ∈ Finset.Icc n (2 * n), z ^ m‖ ≤ 2 := by
      rw [hgeo]
      calc ‖z ^ n - z ^ (2 * n + 1)‖ ≤ ‖z ^ n‖ + ‖z ^ (2 * n + 1)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_pow, hznorm, one_pow, one_pow]; ring
    rw [norm_mul] at hn
    exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hn)
  have hfin : 2 / ‖(1 : ℂ) - z‖ ≤ 1 / (2 * r) := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    linarith
  simp_rw [hterm]
  exact hS.trans hfin

lemma conj_eFn (t : ℝ) : conj (eFn t) = eFn (-t) := by
  unfold eFn
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma integral_eFn (m : ℤ) :
    (∫ α in (0 : ℝ)..(1 : ℝ), eFn ((m : ℝ) * α)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · have hfun : (fun α : ℝ => eFn ((m : ℝ) * α)) = fun _ => (1 : ℂ) := by
      ext α
      simp [hm, eFn]
    rw [hfun, ite_eq_left hm]
    simp
  · rw [ite_eq_right hm]
    have hC : ((↑((2 : ℝ) * Real.pi * (m : ℝ)) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)
    have hfun : (fun α : ℝ => eFn ((m : ℝ) * α)) =
        fun α : ℝ => Complex.exp
          (((↑((2 : ℝ) * Real.pi * (m : ℝ)) : ℂ) * Complex.I) * (α : ℂ)) := by
      ext α
      unfold eFn
      congr 1
      push_cast
      ring
    rw [hfun]
    have hexp : Complex.exp ((↑((2 : ℝ) * Real.pi * (m : ℝ)) : ℂ) * Complex.I) = 1 := by
      have hrew : ((↑((2 : ℝ) * Real.pi * (m : ℝ)) : ℂ) * Complex.I) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hrew]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [integral_exp_mul_complex hC]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero, hexp,
      sub_self, zero_div]

lemma integral_eFn_sub (j k : ℕ) :
    (∫ α in (0 : ℝ)..(1 : ℝ), eFn (((j : ℝ) - (k : ℝ)) * α)) = if j = k then (1 : ℂ) else 0 := by
  have h : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, integral_eFn]
  have h2 : ((j : ℤ) - (k : ℤ)) = 0 ↔ j = k := by omega
  simp [h2]

noncomputable def term (w : ℕ → ℝ) (j k : ℕ) (α : ℝ) : ℂ :=
  ((w j * w k : ℝ) : ℂ) * eFn (((j : ℝ) - (k : ℝ)) * α)

lemma continuous_term (w : ℕ → ℝ) (j k : ℕ) : Continuous (term w j k) := by
  unfold term
  refine continuous_const.mul (continuous_eFn.comp ?_)
  fun_prop

lemma intervalIntegrable_term (w : ℕ → ℝ) (j k : ℕ) :
    IntervalIntegrable (term w j k) MeasureTheory.volume 0 1 :=
  (continuous_term w j k).intervalIntegrable 0 1

lemma integral_term (w : ℕ → ℝ) (j k : ℕ) :
    (∫ α in (0 : ℝ)..(1 : ℝ), term w j k α) = if j = k then ((w j * w k : ℝ) : ℂ) else 0 := by
  unfold term
  rw [intervalIntegral.integral_const_mul, integral_eFn_sub]
  split_ifs <;> simp

lemma eFn_mul_eFn (a b : ℝ) : eFn a * eFn b = eFn (a + b) := by
  unfold eFn
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma pointwise (w : ℕ → ℝ) (n : ℕ) (α : ℝ) :
    sFn w n α * conj (sFn w n α) =
    ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), term w j k α := by
  unfold sFn
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_eFn]
  have hrew : (((w j : ℝ) : ℂ) * eFn ((j : ℝ) * α)) * (((w k : ℝ) : ℂ) * eFn (-((k : ℝ) * α))) =
      ((w j * w k : ℝ) : ℂ) * (eFn ((j : ℝ) * α) * eFn (-((k : ℝ) * α))) := by
    rw [Complex.ofReal_mul]
    ring
  have harg : ((j : ℝ) * α) + -((k : ℝ) * α) = ((j : ℝ) - (k : ℝ)) * α := by ring
  rw [hrew, eFn_mul_eFn, harg]
  rfl

lemma integral_mul_conj (w : ℕ → ℝ) (n : ℕ) :
    (∫ α in (0 : ℝ)..(1 : ℝ), sFn w n α * conj (sFn w n α)) =
      ((∑ k ∈ Finset.range (n + 1), (w k) ^ (2 : ℕ) : ℝ) : ℂ) := by
  have hfun : (fun α : ℝ => sFn w n α * conj (sFn w n α)) =
      fun α : ℝ => ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), term w j k α :=
    funext (pointwise w n)
  rw [hfun]
  have h1 : (∫ α in (0 : ℝ)..(1 : ℝ),
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), term w j k α) =
      ∑ j ∈ Finset.range (n + 1),
        ∫ α in (0 : ℝ)..(1 : ℝ), ∑ k ∈ Finset.range (n + 1), term w j k α := by
    refine intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
      (s := Finset.range (n + 1))
      (f := fun j α => ∑ k ∈ Finset.range (n + 1), term w j k α) fun j _ => ?_
    have hsum := IntervalIntegrable.sum (Finset.range (n + 1)) (f := fun k => term w j k)
      fun k _ => intervalIntegrable_term w j k
    rw [Finset.sum_fn] at hsum
    exact hsum
  rw [h1]
  have h2 : ∀ j ∈ Finset.range (n + 1),
      (∫ α in (0 : ℝ)..(1 : ℝ), ∑ k ∈ Finset.range (n + 1), term w j k α) =
        ((w j * w j : ℝ) : ℂ) := by
    intro j hj
    rw [intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) fun k _ =>
      intervalIntegrable_term w j k]
    simp_rw [integral_term]
    exact Finset.sum_ite_eq_of_mem _ j (fun k => ((w j * w k : ℝ) : ℂ)) hj
  rw [Finset.sum_congr rfl h2]
  rw [← Complex.ofReal_sum]
  congr 1
  simp only [sq]

lemma norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ (2 : ℕ) : ℝ) : ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]

lemma parseval (w : ℕ → ℝ) (n : ℕ) :
    (∫ α in (0 : ℝ)..(1 : ℝ), ‖sFn w n α‖ ^ (2 : ℕ)) =
      ∑ k ∈ Finset.range (n + 1), (w k) ^ (2 : ℕ) := by
  have h := integral_mul_conj w n
  refine Complex.ofReal_inj.mp ?_
  rw [← intervalIntegral.integral_ofReal]
  have hfun : ∀ α : ℝ, ((‖sFn w n α‖ ^ (2 : ℕ) : ℝ) : ℂ) = sFn w n α * conj (sFn w n α) :=
    fun α => norm_sq_eq_mul_conj _
  simp_rw [hfun]
  exact h

end Conjectures.Cuts.Taska224db9a8d4c9463095a3bd4_aux

open Conjectures.Cuts.Taska224db9a8d4c9463095a3bd4_aux in
theorem Conjectures.Cuts.Taska224db9a8d4c9463095a3bd4 :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => (256 : ℕ) * x5 x6 * x4 x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x6 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x8)ᶜ.indicator (fun (x11 : ℝ) => x3 x8 x11 ^ (2 : ℕ) * x2 (-(↑x9 : ℝ) * x11)) x10).re; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → (1 : ℝ) / ((↑x12 : ℝ) + (1 : ℝ)) * ∑ x15 ∈ Finset.Icc x12 ((2 : ℕ) * x12), x8 x12 x15 ≤ x9 * (↑x12 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 hε hεpos
  have hx2 : x2 = eFn := rfl
  have hEv1 : ∀ᶠ N : ℝ in Filter.atTop, Real.log N ≤ N ^ (1 / 12 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).def one_pos,
      Filter.eventually_ge_atTop (1 : ℝ)] with N hN hN1
    have h' : |Real.log N| ≤ |N ^ (1 / 12 : ℝ)| := by simpa using hN
    rw [abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h'
    exact h'
  have hEv2 : ∀ᶠ N : ℝ in Filter.atTop, (1 : ℝ) ≤ 256 * hε * N ^ (1 / 6 : ℝ) := by
    have ht : Filter.Tendsto (fun N : ℝ => 256 * hε * N ^ (1 / 6 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul_atTop (by positivity)
    exact ht.eventually_ge_atTop 1
  obtain ⟨a1, ha1⟩ := Filter.eventually_atTop.mp hEv1
  obtain ⟨a2, ha2⟩ := Filter.eventually_atTop.mp hEv2
  refine ⟨max 8 ⌈max a1 a2⌉₊, ?_⟩
  intro n hn _
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hceil : ⌈max a1 a2⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hna : max a1 a2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hlog12 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) :=
    ha1 (n : ℝ) (le_trans (le_max_left _ _) hna)
  have hlog16 : (1 : ℝ) ≤ 256 * hε * (n : ℝ) ^ (1 / 6 : ℝ) :=
    ha2 (n : ℝ) (le_trans (le_max_right _ _) hna)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hx5one : (1 : ℕ) ≤ x5 n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact Nat.le_floor h1
  have hn13 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h8]
    exact Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 8) (by exact_mod_cast hn8)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hx5r : (n : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (x5 n : ℝ) := by
    have hfloor : (n : ℝ) ^ (1 / 3 : ℝ) - 1 < (x5 n : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 3 : ℝ))
      have hx5eq : (x5 n : ℝ) = ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℕ) : ℝ) := rfl
      rw [hx5eq]
      linarith
    linarith
  have hx4one : (1 : ℝ) ≤ (x4 n : ℝ) := by
    have h : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
    have h1 : 1 ≤ Nat.log 2 (n + 2) := by omega
    have hx4eq : (x4 n : ℝ) = ((Nat.log 2 (n + 2) ^ (2 : ℕ) : ℕ) : ℝ) := rfl
    rw [hx4eq]
    exact_mod_cast Nat.one_le_pow 2 _ h1
  have hx6 : (x6 n : ℝ) = 256 * (x5 n : ℝ) * (x4 n : ℝ) := by
    dsimp only [x6]
    push_cast
    ring
  set r : ℝ := (x6 n : ℝ) / ((1 : ℝ) * (n : ℝ))
  have hr : 128 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) * r := by
    have h : (n : ℝ) * r = 256 * (x5 n : ℝ) * (x4 n : ℝ) := by
      dsimp only [r]
      rw [hx6, one_mul, mul_div_cancel₀ _ hnpos.ne']
    rw [h]
    calc 128 * (n : ℝ) ^ (1 / 3 : ℝ) = 256 * ((n : ℝ) ^ (1 / 3 : ℝ) / 2) * 1 := by ring
      _ ≤ 256 * (x5 n : ℝ) * (x4 n : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx5r (by norm_num)) hx4one (by norm_num)
            (by positivity)
  have h13pos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hnpos (1 / 3)
  have hpos13 : 0 < 128 * (n : ℝ) ^ (1 / 3 : ℝ) := mul_pos (by norm_num) h13pos
  have hrpos : 0 < r := by
    have h1 : 0 < (n : ℝ) * r := lt_of_lt_of_le hpos13 hr
    by_contra hle
    have hle' : r ≤ 0 := le_of_not_gt hle
    have h2 : (n : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnpos.le hle'
    linarith
  have hmeas : MeasurableSet (x7 n) := by
    have heq : x7 n = ⋃ q ∈ Finset.range (x5 n + 1), ⋃ a ∈ Finset.range (q + 1),
        {x : ℝ | (1 ≤ q ∧ a ≤ q ∧ a.Coprime q) ∧
          |x - (a : ℝ) / (q : ℝ)| ≤ (x6 n : ℝ) / ((q : ℝ) * (n : ℝ))} := by
      dsimp only [x7]
      ext x
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
        refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
        · simpa using (show q < x5 n + 1 by omega)
        · refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
          · simpa using (show a < q + 1 by omega)
          · exact ⟨⟨h1, h3, h4⟩, h5⟩
      · intro hx
        obtain ⟨q, hmem⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hq, hmem⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨a, hmem⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨ha, hmem⟩ := Set.mem_iUnion.mp hmem
        rcases hmem with ⟨⟨h1, h3, h4⟩, h5⟩
        have hq' : q ≤ x5 n := by
          have : q < x5 n + 1 := by simpa using hq
          omega
        have ha' : a ≤ q := by
          have : a < q + 1 := by simpa using ha
          omega
        exact ⟨q, a, h1, hq', h3, h4, h5⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun q _ =>
      Finset.measurableSet_biUnion _ fun a _ => ?_
    by_cases h : (1 ≤ q ∧ a ≤ q ∧ a.Coprime q)
    · have hset : {x : ℝ | (1 ≤ q ∧ a ≤ q ∧ a.Coprime q) ∧
          |x - (a : ℝ) / (q : ℝ)| ≤ (x6 n : ℝ) / ((q : ℝ) * (n : ℝ))} =
          Set.Icc ((a : ℝ) / (q : ℝ) - (x6 n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((a : ℝ) / (q : ℝ) + (x6 n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
        ext x
        constructor
        · rintro ⟨_, hx⟩
          have hx' := abs_le.mp hx
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨hx1, hx2⟩
          exact ⟨h, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      rw [hset]
      exact measurableSet_Icc
    · have hset : {x : ℝ | (1 ≤ q ∧ a ≤ q ∧ a.Coprime q) ∧
          |x - (a : ℝ) / (q : ℝ)| ≤ (x6 n : ℝ) / ((q : ℝ) * (n : ℝ))} = ∅ := by
        ext x
        constructor
        · rintro ⟨hh, _⟩
          exact h hh
        · intro hx
          simp at hx
      rw [hset]
      exact MeasurableSet.empty
  have hminor : ∀ α ∈ Set.Icc (0 : ℝ) 1, α ∈ (x7 n)ᶜ → r < α ∧ α < 1 - r := by
    intro α hα hmem
    rw [Set.mem_Icc] at hα
    have hr' : r = (x6 n : ℝ) / ((↑(1 : ℕ) : ℝ) * (n : ℝ)) := rfl
    constructor
    · by_contra hle
      have hle' : α ≤ r := le_of_not_gt hle
      apply hmem
      refine ⟨1, 0, le_rfl, hx5one, Nat.zero_le 1, by simp, ?_⟩
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, sub_zero, abs_of_nonneg hα.1]
      linarith
    · by_contra hle
      have hle' : 1 - r ≤ α := le_of_not_gt hle
      apply hmem
      refine ⟨1, 1, le_rfl, hx5one, le_rfl, by simp, ?_⟩
      simp only [Nat.cast_one, div_one, abs_of_nonpos (by linarith : α - 1 ≤ 0)]
      linarith
  set S : ℝ → ℂ := x3 n
  have hS : S = sFn x1 n := rfl
  set K : ℝ → ℂ := fun α => ∑ m ∈ Finset.Icc n (2 * n), x2 (-(m : ℝ) * α)
  have hK : ∀ α, K α = ∑ m ∈ Finset.Icc n (2 * n), eFn (-(m : ℝ) * α) := fun α => rfl
  have hcontS : Continuous S := by
    rw [hS]
    exact continuous_sFn x1 n
  have hF : ∀ m ∈ Finset.Icc n (2 * n), IntervalIntegrable
      (fun α => (x7 n)ᶜ.indicator (fun β => S β ^ (2 : ℕ) * x2 (-(m : ℝ) * β)) α)
      MeasureTheory.volume 0 1 := by
    intro m _
    refine intervalIntegrable_indicator hmeas.compl ?_
    exact (hcontS.pow 2).mul (by
      rw [hx2]
      exact continuous_eFn.comp
        (continuous_const.mul continuous_id : Continuous (fun α : ℝ => -(m : ℝ) * α)))
  have hsum : (∑ m ∈ Finset.Icc n (2 * n), x8 n m) =
      (∫ α in (0 : ℝ)..(1 : ℝ),
        (x7 n)ᶜ.indicator (fun β => S β ^ (2 : ℕ) * K β) α).re := by
    have h1 : (∑ m ∈ Finset.Icc n (2 * n), x8 n m) =
        ∑ m ∈ Finset.Icc n (2 * n),
          (∫ α in (0 : ℝ)..(1 : ℝ),
            (x7 n)ᶜ.indicator (fun β => S β ^ (2 : ℕ) * x2 (-(m : ℝ) * β)) α).re := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [x8]
    rw [h1, ← Complex.re_sum,
      ← integral_finset_sum (Finset.Icc n (2 * n))
        (fun m α => (x7 n)ᶜ.indicator
          (fun β => S β ^ (2 : ℕ) * x2 (-(m : ℝ) * β)) α) hF]
    refine congrArg Complex.re (intervalIntegral.integral_congr ?_)
    intro α _
    by_cases hα : α ∈ (x7 n)ᶜ
    · simp only [Set.indicator_of_mem hα, Finset.mul_sum, K]
    · simp [Set.indicator_of_notMem hα]
  have hnorm : ‖∫ α in (0 : ℝ)..(1 : ℝ),
      (x7 n)ᶜ.indicator (fun β => S β ^ (2 : ℕ) * K β) α‖ ≤
      ∫ α in (0 : ℝ)..(1 : ℝ), (1 / (2 * r)) * ‖S α‖ ^ (2 : ℕ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ ?_
    · refine Filter.Eventually.of_forall fun α hα => ?_
      by_cases hmem : α ∈ (x7 n)ᶜ
      · rw [Set.indicator_of_mem hmem, norm_mul, Complex.norm_pow]
        have hKb : ‖K α‖ ≤ 1 / (2 * r) := by
          rw [hK α]
          exact kernel_bound n hrpos (hminor α ⟨hα.1.le, hα.2⟩ hmem).1
            (hminor α ⟨hα.1.le, hα.2⟩ hmem).2
        calc ‖S α‖ ^ (2 : ℕ) * ‖K α‖ ≤ ‖S α‖ ^ (2 : ℕ) * (1 / (2 * r)) :=
              mul_le_mul_of_nonneg_left hKb (by positivity)
          _ = (1 / (2 * r)) * ‖S α‖ ^ (2 : ℕ) := by ring
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg (div_nonneg one_pos.le (by linarith)) (by positivity)
    · exact (continuous_const.mul (hcontS.norm.pow 2)).intervalIntegrable 0 1
  have hint : (∫ α in (0 : ℝ)..(1 : ℝ), (1 / (2 * r)) * ‖S α‖ ^ (2 : ℕ)) =
      (1 / (2 * r)) * ∑ k ∈ Finset.range (n + 1), (x1 k) ^ (2 : ℕ) := by
    rw [intervalIntegral.integral_const_mul, hS, parseval]
  have hsq : (∑ k ∈ Finset.range (n + 1), (x1 k) ^ (2 : ℕ)) ≤
      ((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ (2 : ℕ) := by
    calc (∑ k ∈ Finset.range (n + 1), (x1 k) ^ (2 : ℕ))
        ≤ ∑ _k ∈ Finset.range (n + 1), (Real.log (n : ℝ)) ^ (2 : ℕ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k ≤ n := by
            simp only [Finset.mem_range] at hk
            omega
          dsimp only [x1]
          split_ifs with hp
          · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hp.pos
            have hle : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
              Real.log_le_log hkpos (by exact_mod_cast hk')
            have h0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
            exact pow_le_pow_left₀ h0 hle 2
          · simpa using sq_nonneg (Real.log (n : ℝ))
      _ = ((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ (2 : ℕ) := sum_range_const n _
  have hmain : (∑ m ∈ Finset.Icc n (2 * n), x8 n m) ≤
      (1 / (2 * r)) * (((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ (2 : ℕ)) := by
    calc (∑ m ∈ Finset.Icc n (2 * n), x8 n m)
        = (∫ α in (0 : ℝ)..(1 : ℝ),
            (x7 n)ᶜ.indicator (fun β => S β ^ (2 : ℕ) * K β) α).re := hsum
      _ ≤ ‖∫ α in (0 : ℝ)..(1 : ℝ),
            (x7 n)ᶜ.indicator (fun β => S β ^ (2 : ℕ) * K β) α‖ := Complex.re_le_norm _
      _ ≤ ∫ α in (0 : ℝ)..(1 : ℝ), (1 / (2 * r)) * ‖S α‖ ^ (2 : ℕ) := hnorm
      _ = (1 / (2 * r)) * ∑ k ∈ Finset.range (n + 1), (x1 k) ^ (2 : ℕ) := hint
      _ ≤ (1 / (2 * r)) * (((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hsq (div_nonneg one_pos.le (by linarith))
  have hr2 : (1 : ℝ) / (2 * r) ≤ (n : ℝ) / (256 * (n : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hlogsq : (Real.log (n : ℝ)) ^ (2 : ℕ) ≤ 256 * hε * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (Real.log (n : ℝ)) ^ (2 : ℕ) ≤ ((n : ℝ) ^ (1 / 12 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hlog0 hlog12 2
    have h2 : ((n : ℝ) ^ (1 / 12 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      congr 1
      norm_num
    have h4 : (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      norm_num
    have h3 : (n : ℝ) ^ (1 / 6 : ℝ) ≤ 256 * hε * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [h4]
      calc (n : ℝ) ^ (1 / 6 : ℝ) = 1 * (n : ℝ) ^ (1 / 6 : ℝ) := by ring
        _ ≤ (256 * hε * (n : ℝ) ^ (1 / 6 : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_right hlog16 (by positivity)
        _ = 256 * hε * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
    linarith
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  calc (∑ m ∈ Finset.Icc n (2 * n), x8 n m)
      ≤ (1 / (2 * r)) * (((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ (2 : ℕ)) := hmain
    _ ≤ ((n : ℝ) / (256 * (n : ℝ) ^ (1 / 3 : ℝ))) *
        (((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_right hr2 (by positivity)
    _ = ((n : ℝ) + 1) *
        ((n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) / (256 * (n : ℝ) ^ (1 / 3 : ℝ))) := by ring
    _ ≤ ((n : ℝ) + 1) * ((n : ℝ) * hε) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hstep : (n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) ≤
            (n : ℝ) * (256 * hε * (n : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogsq hnpos.le
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = hε * (n : ℝ) * ((n : ℝ) + 1) := by ring
