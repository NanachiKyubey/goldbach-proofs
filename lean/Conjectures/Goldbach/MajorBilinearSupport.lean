import Mathlib
import Conjectures.Goldbach.WeightArcSplit

open MeasureTheory
open Conjectures.Goldbach.WeightArcSplit_aux

namespace Conjectures.Goldbach.MajorBilinearSupport_aux

/-- Bilinear major-arc form: the integral over the major arcs of `S n a · S n b · E(-n·t)`. -/
noncomputable def majorB (n : ℕ) (a b : ℕ → ℝ) : ℂ :=
  intervalIntegral
    (fun t => (arcs n).indicator (fun s => S n a s * S n b s * E (-(n : ℝ) * s)) t)
    (0 : ℝ) 1 volume

noncomputable def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

noncomputable def cutU (K : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ := if k ≤ K then u k else 0

noncomputable def restU (K : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ := u k - cutU K u k

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

lemma continuous_S (n : ℕ) (u : ℕ → ℝ) : Continuous (S n u) := by
  unfold S
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (by unfold E; fun_prop))

lemma norm_S_le (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    ‖S n u t‖ ≤ Finset.sum (Finset.range (n + 1)) (fun k => |u k|) := by
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_E, mul_one]

lemma continuous_integrand (n : ℕ) (a b : ℕ → ℝ) :
    Continuous (fun s : ℝ => S n a s * S n b s * E (-(n : ℝ) * s)) :=
  ((continuous_S n a).mul (continuous_S n b)).mul (by unfold E; fun_prop)

lemma intervalIntegrable_majorB (n : ℕ) (a b : ℕ → ℝ) :
    IntervalIntegrable
      (fun t => (arcs n).indicator (fun s => S n a s * S n b s * E (-(n : ℝ) * s)) t)
      volume (0 : ℝ) 1 := by
  have h := (continuous_integrand n a b).intervalIntegrable (μ := volume) (0 : ℝ) 1
  exact ⟨h.1.indicator (measurable_arcs (Q n) n), h.2.indicator (measurable_arcs (Q n) n)⟩

/-- The total length of the major arcs inside one period is at most `4 Q^2 / n`. -/
lemma measure_arcs_le (n : ℕ) (hn : 1 ≤ n) :
    volume (arcs n ∩ Set.Ioc (0 : ℝ) 1) ≤ ENNReal.ofReal (4 * (Q n : ℝ) ^ 2 / (n : ℝ)) := by
  have hsub : arcs n ∩ Set.Ioc (0 : ℝ) 1 ⊆
      ⋃ q ∈ Finset.Icc 1 (Q n), ⋃ a ∈ Finset.Icc 0 q,
        Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
    rintro t ⟨ht, _⟩
    rcases ht with ⟨q, a, hq1, hqQ, haq, _, hbd⟩
    refine Set.mem_iUnion₂.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨a, Finset.mem_Icc.mpr ⟨Nat.zero_le a, haq⟩, ?_⟩
    rw [Set.mem_Icc]
    constructor <;> linarith [abs_le.mp hbd]
  have hvol : ∀ q ∈ Finset.Icc 1 (Q n), ∀ a ∈ Finset.Icc 0 (q : ℕ),
      volume (Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) =
        ENNReal.ofReal (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
    intro q hq a ha
    rw [Real.volume_Icc]
    congr 1
    ring
  have hinner : ∀ q ∈ Finset.Icc 1 (Q n),
      (∑ a ∈ Finset.Icc 0 (q : ℕ), ENNReal.ofReal (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) ≤
        ENNReal.ofReal (4 * (Q n : ℝ) / (n : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hnn : 0 ≤ (Q n : ℝ) := Nat.cast_nonneg _
    have hcard : (Finset.Icc (0 : ℕ) q).card = q + 1 := by simp
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hcast : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    field_simp
    have hkey : 2 * ((q : ℝ) + 1) ≤ 4 * (q : ℝ) := by linarith
    nlinarith [mul_nonneg hnn (sub_nonneg.mpr hkey)]
  calc volume (arcs n ∩ Set.Ioc (0 : ℝ) 1)
      ≤ volume (⋃ q ∈ Finset.Icc 1 (Q n), ⋃ a ∈ Finset.Icc 0 q,
          Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) := measure_mono hsub
    _ ≤ ∑ q ∈ Finset.Icc 1 (Q n), volume (⋃ a ∈ Finset.Icc 0 q,
          Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ Finset.Icc 0 q,
          volume (Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
        refine Finset.sum_le_sum (fun q _ => measure_biUnion_finset_le _ _)
    _ = ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ Finset.Icc 0 q,
          ENNReal.ofReal (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
        refine Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun a ha => hvol q hq a ha))
    _ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ENNReal.ofReal (4 * (Q n : ℝ) / (n : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = ENNReal.ofReal (4 * (Q n : ℝ) ^ 2 / (n : ℝ)) := by
        have hcardQ : (Finset.Icc 1 (Q n)).card = Q n := by simp
        rw [Finset.sum_const, hcardQ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

lemma measureReal_arcs_le (n : ℕ) (hn : 1 ≤ n) :
    volume.real (arcs n ∩ Set.Ioc (0 : ℝ) 1) ≤ 4 * (Q n : ℝ) ^ 2 / (n : ℝ) := by
  have h := measure_arcs_le n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hnn : 0 ≤ (Q n : ℝ) := Nat.cast_nonneg _
  have hto : (ENNReal.ofReal (4 * (Q n : ℝ) ^ 2 / (n : ℝ))).toReal = 4 * (Q n : ℝ) ^ 2 / (n : ℝ) :=
    ENNReal.toReal_ofReal (by positivity)
  rw [measureReal_def]
  have hmono : (volume (arcs n ∩ Set.Ioc (0 : ℝ) 1)).toReal ≤
      (ENNReal.ofReal (4 * (Q n : ℝ) ^ 2 / (n : ℝ))).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  linarith

/-- An integral over the major arcs is bounded by the arc length times a supremum bound. -/
lemma norm_arcs_integral_le (n : ℕ) (hn : 1 ≤ n) {g : ℝ → ℂ} {C : ℝ}
    (hcont : Continuous g) (hC : 0 ≤ C) (hg : ∀ t, ‖g t‖ ≤ C) :
    ‖intervalIntegral (fun t => (arcs n).indicator g t) (0 : ℝ) 1 volume‖ ≤
      4 * (Q n : ℝ) ^ 2 / (n : ℝ) * C := by
  have hmeas : MeasurableSet (arcs n) := measurable_arcs (Q n) n
  have hint : IntervalIntegrable (fun t => (arcs n).indicator g t) volume (0 : ℝ) 1 := by
    have h := hcont.intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨h.1.indicator hmeas, h.2.indicator hmeas⟩
  have hintC : IntervalIntegrable (fun t => (arcs n).indicator (fun _ => C) t) volume (0 : ℝ) 1 := by
    have h := (continuous_const : Continuous (fun _ : ℝ => C)).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨h.1.indicator hmeas, h.2.indicator hmeas⟩
  have h1 : ‖intervalIntegral (fun t => (arcs n).indicator g t) (0 : ℝ) 1 volume‖ ≤
      intervalIntegral (fun t => ‖(arcs n).indicator g t‖) (0 : ℝ) 1 volume :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have h2 : intervalIntegral (fun t => ‖(arcs n).indicator g t‖) (0 : ℝ) 1 volume ≤
      intervalIntegral (fun t => (arcs n).indicator (fun _ => C) t) (0 : ℝ) 1 volume := by
    have hintN : IntervalIntegrable (fun t => ‖(arcs n).indicator g t‖) volume (0 : ℝ) 1 :=
      ⟨hint.1.norm, hint.2.norm⟩
    refine intervalIntegral.integral_mono_on zero_le_one hintN hintC (fun t _ => ?_)
    by_cases ht : t ∈ arcs n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      exact hg t
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero]
  have h3 : intervalIntegral (fun t => (arcs n).indicator (fun _ => C) t) (0 : ℝ) 1 volume =
      volume.real (arcs n ∩ Set.Ioc (0 : ℝ) 1) * C := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hset : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (arcs n) =
        volume.real (arcs n ∩ Set.Ioc (0 : ℝ) 1) := by
      rw [measureReal_def, measureReal_def, Measure.restrict_apply hmeas]
    have hint2 : ∫ x, (arcs n).indicator (fun _ => C) x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) =
        (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (arcs n) • C := integral_indicator_const C hmeas
    rw [hint2, hset, smul_eq_mul]
  have h4 := measureReal_arcs_le n hn
  have h5 : volume.real (arcs n ∩ Set.Ioc (0 : ℝ) 1) * C ≤ 4 * (Q n : ℝ) ^ 2 / (n : ℝ) * C :=
    mul_le_mul_of_nonneg_right h4 hC
  linarith

lemma majorB_self (n : ℕ) (u : ℕ → ℝ) : majorB n u u = majorU n u := by
  unfold majorB majorU
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  by_cases ht : t ∈ arcs n
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    unfold fU
    rw [pow_two]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]

lemma S_sub (n : ℕ) (u₁ u₂ : ℕ → ℝ) (t : ℝ) :
    S n (fun k => u₁ k - u₂ k) t = S n u₁ t - S n u₂ t := by
  unfold S
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring

lemma majorB_sub_left (n : ℕ) (a₁ a₂ b : ℕ → ℝ) :
    majorB n (fun k => a₁ k - a₂ k) b = majorB n a₁ b - majorB n a₂ b := by
  unfold majorB
  have hpt : ∀ t : ℝ,
      (arcs n).indicator (fun s => S n (fun k => a₁ k - a₂ k) s * S n b s * E (-(n : ℝ) * s)) t =
        (arcs n).indicator (fun s => S n a₁ s * S n b s * E (-(n : ℝ) * s)) t -
          (arcs n).indicator (fun s => S n a₂ s * S n b s * E (-(n : ℝ) * s)) t := by
    intro t
    by_cases ht : t ∈ arcs n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht, S_sub]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      ring
  simp_rw [hpt]
  exact intervalIntegral.integral_sub (intervalIntegrable_majorB n a₁ b) (intervalIntegrable_majorB n a₂ b)

lemma majorB_sub_right (n : ℕ) (a b₁ b₂ : ℕ → ℝ) :
    majorB n a (fun k => b₁ k - b₂ k) = majorB n a b₁ - majorB n a b₂ := by
  unfold majorB
  have hpt : ∀ t : ℝ,
      (arcs n).indicator (fun s => S n a s * S n (fun k => b₁ k - b₂ k) s * E (-(n : ℝ) * s)) t =
        (arcs n).indicator (fun s => S n a s * S n b₁ s * E (-(n : ℝ) * s)) t -
          (arcs n).indicator (fun s => S n a s * S n b₂ s * E (-(n : ℝ) * s)) t := by
    intro t
    by_cases ht : t ∈ arcs n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht, S_sub]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      ring
  simp_rw [hpt]
  exact intervalIntegral.integral_sub (intervalIntegrable_majorB n a b₁) (intervalIntegrable_majorB n a b₂)

lemma majorB_comm (n : ℕ) (a b : ℕ → ℝ) : majorB n a b = majorB n b a := by
  unfold majorB
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  by_cases ht : t ∈ arcs n
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    ring
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]

/-- The major arc of a truncated weight is the full major arc minus the two cross terms plus the
major arc of the removed part. -/
lemma majorU_rest (n K : ℕ) (u : ℕ → ℝ) :
    majorU n (restU K u) = majorU n u - 2 * majorB n u (cutU K u) + majorU n (cutU K u) := by
  have hrest : restU K u = fun k => u k - cutU K u k := rfl
  calc majorU n (restU K u) = majorB n (restU K u) (restU K u) :=
        (majorB_self n (restU K u)).symm
    _ = majorB n (fun k => u k - cutU K u k) (fun k => u k - cutU K u k) := by rw [hrest]
    _ = majorB n u (fun k => u k - cutU K u k) -
          majorB n (cutU K u) (fun k => u k - cutU K u k) :=
        majorB_sub_left n u (cutU K u) _
    _ = (majorB n u u - majorB n u (cutU K u)) -
          (majorB n (cutU K u) u - majorB n (cutU K u) (cutU K u)) := by
        rw [majorB_sub_right, majorB_sub_right]
    _ = majorU n u - 2 * majorB n u (cutU K u) + majorU n (cutU K u) := by
        rw [majorB_comm n (cutU K u) u, majorB_self, majorB_self]
        ring

lemma norm_majorB_le (n : ℕ) (a b : ℕ → ℝ) (hn : 1 ≤ n) :
    ‖majorB n a b‖ ≤ 4 * (Q n : ℝ) ^ 2 / (n : ℝ) *
      ((Finset.sum (Finset.range (n + 1)) (fun k => |a k|)) *
        (Finset.sum (Finset.range (n + 1)) (fun k => |b k|))) := by
  unfold majorB
  refine norm_arcs_integral_le n hn (continuous_integrand n a b) ?_ ?_
  · exact mul_nonneg (Finset.sum_nonneg (fun k _ => abs_nonneg _))
      (Finset.sum_nonneg (fun k _ => abs_nonneg _))
  · intro t
    rw [norm_mul, norm_mul, norm_E, mul_one]
    exact mul_le_mul (norm_S_le n a t) (norm_S_le n b t) (norm_nonneg _)
      (Finset.sum_nonneg (fun k _ => abs_nonneg (a k)))

lemma abs_w_le_log (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) : |w k| ≤ Real.log (n : ℝ) := by
  unfold w
  split_ifs with hp
  · rw [abs_of_pos (Real.log_pos (by exact_mod_cast hp.one_lt))]
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
  · rw [abs_zero]
    exact Real.log_nonneg (by exact_mod_cast hn)

lemma abs_cutU_le_log (n K k : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) (hk : k ≤ K) :
    |cutU K w k| ≤ Real.log (n : ℝ) := by
  unfold cutU
  rw [if_pos hk]
  exact abs_w_le_log n k hn (le_trans hk hK)

lemma sum_abs_cutU_le (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    Finset.sum (Finset.range (n + 1)) (fun k => |cutU K w k|) ≤ (K + 1 : ℝ) * Real.log (n : ℝ) := by
  have hsplit : Finset.sum (Finset.range (n + 1)) (fun k => |cutU K w k|) =
      Finset.sum (Finset.range (K + 1)) (fun k => |cutU K w k|) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k hk2 hk1
    have hk1' : K + 1 ≤ k := by simpa [Finset.mem_range] using hk1
    have hz : cutU K w k = 0 := by
      unfold cutU
      rw [if_neg (by omega)]
    rw [hz, abs_zero]
  rw [hsplit]
  calc Finset.sum (Finset.range (K + 1)) (fun k => |cutU K w k|)
      ≤ Finset.sum (Finset.range (K + 1)) (fun _ => Real.log (n : ℝ)) :=
        Finset.sum_le_sum (fun k hk =>
          abs_cutU_le_log n K k hn hK (by have := Finset.mem_range.mp hk; omega))
    _ = (K + 1 : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma sum_abs_w_le (n : ℕ) (hn : 1 ≤ n) :
    Finset.sum (Finset.range (n + 1)) (fun k => |w k|) ≤ (n + 1 : ℝ) * Real.log (n : ℝ) := by
  calc Finset.sum (Finset.range (n + 1)) (fun k => |w k|)
      ≤ Finset.sum (Finset.range (n + 1)) (fun _ => Real.log (n : ℝ)) :=
        Finset.sum_le_sum (fun k hk =>
          abs_w_le_log n k hn (by have := Finset.mem_range.mp hk; omega))
    _ = (n + 1 : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end Conjectures.Goldbach.MajorBilinearSupport_aux

open Conjectures.Goldbach.MajorBilinearSupport_aux

theorem Conjectures.Goldbach.MajorBilinearSupport :
    ∀ (n K : ℕ), 1 ≤ n → K ≤ n →
      ‖majorB n (cutU K w) (cutU K w)‖ ≤
        4 * (Q n : ℝ) ^ 2 / (n : ℝ) * ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 ∧
      ‖majorB n w (cutU K w)‖ ≤
        4 * (Q n : ℝ) ^ 2 / (n : ℝ) * (((n + 1 : ℝ) * Real.log (n : ℝ)) *
          ((K + 1 : ℝ) * Real.log (n : ℝ))) ∧
      majorU n (restU K w) = majorU n w - 2 * majorB n w (cutU K w) + majorU n (cutU K w) := by
  intro n K hn hK
  have hfac : 0 ≤ 4 * (Q n : ℝ) ^ 2 / (n : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    positivity
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h1 := norm_majorB_le n (cutU K w) (cutU K w) hn
  have hS := sum_abs_cutU_le n K hn hK
  have hS0 : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => |cutU K w k|) :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hSS : Finset.sum (Finset.range (n + 1)) (fun k => |cutU K w k|) *
      Finset.sum (Finset.range (n + 1)) (fun k => |cutU K w k|) ≤
      ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 := by
    have hL : 0 ≤ (K + 1 : ℝ) * Real.log (n : ℝ) := by positivity
    nlinarith
  have hF1 : 4 * (Q n : ℝ) ^ 2 / (n : ℝ) *
      (Finset.sum (Finset.range (n + 1)) (fun k => |cutU K w k|) *
        Finset.sum (Finset.range (n + 1)) (fun k => |cutU K w k|)) ≤
      4 * (Q n : ℝ) ^ 2 / (n : ℝ) * ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hSS hfac
  have h2 := norm_majorB_le n w (cutU K w) hn
  have hW := sum_abs_w_le n hn
  have hW0 : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => |w k|) :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hWS : Finset.sum (Finset.range (n + 1)) (fun k => |w k|) *
      Finset.sum (Finset.range (n + 1)) (fun k => |cutU K w k|) ≤
      ((n + 1 : ℝ) * Real.log (n : ℝ)) * ((K + 1 : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul hW hS hS0 (le_trans hW0 hW)
  have hF2 : 4 * (Q n : ℝ) ^ 2 / (n : ℝ) *
      (Finset.sum (Finset.range (n + 1)) (fun k => |w k|) *
        Finset.sum (Finset.range (n + 1)) (fun k => |cutU K w k|)) ≤
      4 * (Q n : ℝ) ^ 2 / (n : ℝ) * (((n + 1 : ℝ) * Real.log (n : ℝ)) *
        ((K + 1 : ℝ) * Real.log (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hWS hfac
  refine ⟨?_, ?_, majorU_rest n K w⟩
  · linarith
  · linarith
