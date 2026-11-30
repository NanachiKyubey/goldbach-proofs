import Conjectures.Goldbach.ContinuousParseval

open Finset MeasureTheory Set
open scoped Interval

private theorem weightedApprox {A : Set ℝ} (hA : MeasurableSet A)
    {w q : ℝ → ℝ} (hw : Continuous w) (hq : Measurable q)
    {K : ℝ → ℂ} (hK : Continuous K) {e : ℝ} (he : 0 ≤ e)
    (herr : ∀ t, |w t - q t| ≤ e) :
    |(∫ t in (0:ℝ)..1, A.indicator (fun u => (w u : ℂ)*K u) t).re -
     (∫ t in (0:ℝ)..1, A.indicator (fun u => (q u : ℂ)*K u) t).re| ≤
      e * ∫ t in (0:ℝ)..1, ‖K t‖ := by
  let f := A.indicator (fun u => (w u : ℂ) * K u)
  let g := A.indicator (fun u => (q u : ℂ) * K u)
  have hfm : Measurable f := ((Complex.continuous_ofReal.measurable.comp hw.measurable).mul hK.measurable).indicator hA
  have hgm : Measurable g := ((Complex.continuous_ofReal.measurable.comp hq).mul hK.measurable).indicator hA
  have hfi : IntervalIntegrable f volume 0 1 := by
    have hc : Continuous (fun t => (w t : ℂ) * K t) := (Complex.continuous_ofReal.comp hw).mul hK
    apply (hc.intervalIntegrable (a := 0) (b := 1)).mono_fun hfm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _
  have hdom (t : ℝ) : ‖f t - g t‖ ≤ e * ‖K t‖ := by
    by_cases h : t ∈ A
    · simp only [f,g,indicator_of_mem h, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (herr t) (norm_nonneg _)
    · simp [f,g, h, mul_nonneg he (norm_nonneg (K t))]
  have hmajor : IntervalIntegrable (fun t => e * ‖K t‖) volume 0 1 :=
    (continuous_const.mul hK.norm).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun t => f t-g t) volume 0 1 :=
    hmajor.mono_fun' (hfm.sub hgm).aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  have hgi : IntervalIntegrable g volume 0 1 := by
    simpa only [Pi.sub_apply, sub_sub_cancel] using hfi.sub hd
  change |(∫ t in (0:ℝ)..1, f t).re - (∫ t in (0:ℝ)..1, g t).re| ≤ _
  rw [← Complex.sub_re, ← intervalIntegral.integral_sub hfi hgi, ← intervalIntegral.integral_const_mul]
  exact (Complex.abs_re_le_norm _).trans
    (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall fun t _ => hdom t) hmajor)

theorem Conjectures.Cuts.Task080ddd4bc85e6a4483f13409 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℝ → ℝ) → ℝ := fun (x8 : ℕ) (x9 : ℝ → ℝ) => (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x11 : ℝ) => ↑(x9 x11) * x3 x8 (x7 x8) x11 * x3 x8 (x7 x8) x11 * x2 (-↑x8 * x11)) x10).re; have x9 : ℕ → ℝ := fun (x9 : ℕ) => (1 : ℝ) + ↑(Nat.log (2 : ℕ) (x9 + (2 : ℕ))); ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∀ (x13 : ℝ → ℝ), Continuous x13 → |x8 x11 x13 - x8 x11 fun (x15 : ℝ) => ↑⌊x9 x11 ^ (4 : ℕ) * x13 x15⌋ / x9 x11 ^ (4 : ℕ)| ≤ ↑x11 / x9 x11) := by
  intro w E S Q arcs low high J L
  refine ⟨4, ?_⟩
  intro n hn f hf
  let l := L n
  have hlogN : 1 ≤ Nat.log 2 (n+2) :=
    (show 1 ≤ Nat.log 2 2 by decide).trans (Nat.log_mono_right (by omega))
  have hl : 2 ≤ l := by
    change 2 ≤ 1 + (Nat.log 2 (n+2) : ℝ)
    exact_mod_cast (show 2 ≤ 1 + Nat.log 2 (n+2) by omega)
  have hlpos : 0 < l := by linarith
  have hlog (k : ℕ) (hk : k ≤ n) (hpos : 0 < k) : Real.log k ≤ l := by
    have hk2 : k < 2^(Nat.log 2 (n+2)+1) :=
      lt_trans (show k < n+2 by omega) (Nat.lt_pow_succ_log_self (by decide) _)
    have hr : (k:ℝ) < (2:ℝ)^(Nat.log 2 (n+2)+1) := by exact_mod_cast hk2
    have hh := (Real.log_lt_log (by exact_mod_cast hpos) hr).le
    rw [Real.log_pow] at hh
    have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    change Real.log (k:ℝ) ≤ 1 + (Nat.log 2 (n+2) : ℝ)
    apply hh.trans
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ (Nat.log 2 (n+2):ℝ))]
  have henergy : (∫ t in (0:ℝ)..1, ‖S n (high n) t‖^2) ≤ ((n:ℝ)+1)*l^2 := by
    have hp := Conjectures.Goldbach.ContinuousParseval n (high n)
    change (∫ t in (0:ℝ)..1, ‖S n (high n) t‖^2) = _ at hp
    rw [hp]
    calc
      _ ≤ ∑ _k ∈ range (n+1), l^2 := by
        apply sum_le_sum
        intro k hk
        have hkn : k ≤ n := by simpa using mem_range.mp hk
        by_cases hpr : k.Prime
        · have hnon := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hpr.one_le)
          have hupper := hlog k hkn hpr.pos
          by_cases hc : k^3 ≤ n <;> simp [high, low, w, hc, hpr] <;> nlinarith
        · simp [high, low, w, hpr, sq_nonneg]
      _ = _ := by simp
  let q := fun t : ℝ => (⌊l^4*f t⌋ : ℝ)/l^4
  have hq : Measurable q := by dsimp [q]; fun_prop
  have herr (t : ℝ) : |f t-q t| ≤ 1/l^4 := by
    have hpos : 0 < l^4 := by positivity
    have hlo := Int.floor_le (l^4*f t)
    have hhi := Int.lt_floor_add_one (l^4*f t)
    have ident : f t - q t = (l^4*f t - (⌊l^4*f t⌋ : ℝ))/l^4 := by
      rw [sub_div, mul_comm (l^4) (f t), mul_div_cancel_right₀ _ hpos.ne']
      simp only [q, mul_comm (l^4) (f t)]
    rw [ident, abs_div, abs_of_pos hpos, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact (div_le_div_iff_of_pos_right hpos).2 (by linarith only [hhi])
  have hA : MeasurableSet (arcs n) := by
    dsimp [arcs]
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion; intro p
    apply MeasurableSet.iUnion; intro a
    simp only [Set.ofPred_and]
    apply (MeasurableSet.const _).inter
    apply (MeasurableSet.const _).inter
    apply (MeasurableSet.const _).inter
    apply (MeasurableSet.const _).inter
    exact (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  let T := S n (high n)
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hT : Continuous T := by dsimp [T,S]; fun_prop
  let K := fun t : ℝ => T t * (T t * E (-(n:ℝ)*t))
  have hK : Continuous K := hT.mul (hT.mul (hE.comp (continuous_const.mul continuous_id)))
  have hnK (t : ℝ) : ‖K t‖ = ‖T t‖^2 := by
    have hu : ‖E (-(n:ℝ)*t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [K, norm_mul, hu, mul_one, sq]
  have h := weightedApprox hA.compl hf hq hK (by positivity) herr
  simp_rw [hnK] at h
  change |J n f - J n q| ≤ (n:ℝ)/l
  have hc : |J n f - J n q| ≤ (1/l^4) * (∫ t in (0:ℝ)..1, ‖T t‖^2) := by
    simpa only [J,K,T,mul_assoc] using h
  apply hc.trans
  apply (mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 1/l^4)).trans
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsize : (n:ℝ)+1 ≤ n*l := by nlinarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)), hnn]
  field_simp [ne_of_gt hlpos]
  nlinarith [mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ l^2)]
