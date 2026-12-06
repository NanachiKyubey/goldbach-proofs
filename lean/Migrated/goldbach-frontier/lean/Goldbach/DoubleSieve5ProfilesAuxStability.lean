import Goldbach.DoubleSieve5ProfilesAuxCoarea

/-! Absolute stability of the eliminated-coordinate densities. -/

namespace Goldbach.DS5Profile

open MeasureTheory Set

noncomputable section

private def intervalBit (a b u : ℝ) : ℝ := (Ioc a b).indicator 1 u

private theorem intervalBit_nonneg (a b u : ℝ) : 0 ≤ intervalBit a b u := by
  simp only [intervalBit, indicator_apply]
  split_ifs <;> norm_num

private theorem intervalBit_integrable (a b : ℝ) : Integrable (intervalBit a b) := by
  unfold intervalBit
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const (by simp)

private theorem intervalBit_integral {a b : ℝ} (h : a ≤ b) : (∫ u, intervalBit a b u) = b - a := by
  simp [intervalBit, integral_indicator_one measurableSet_Ioc, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

private theorem intervalBit_diff {a b a' b' : ℝ} (hab : a ≤ b) (hab' : a' ≤ b') (u : ℝ) :
    |intervalBit a b u - intervalBit a' b' u| ≤
      intervalBit (min a a') (max a a') u + intervalBit (min b b') (max b b') u := by
  let F (v : ℝ) : ℝ := if u ≤ v then 1 else 0
  have he (i j : ℝ) (hij : i ≤ j) : intervalBit i j u = F j - F i := by
    by_cases hi : u ≤ i
    · simp [intervalBit, mem_Ioc, F, hi, hi.trans hij, not_lt_of_ge hi]
    by_cases hj : u ≤ j
    · simp [intervalBit, mem_Ioc, F, hi, hj, lt_of_not_ge hi]
    · simp [intervalBit, mem_Ioc, F, hi, hj]
  have h (c d : ℝ) : |F c - F d| = intervalBit (min c d) (max c d) u := by
    rcases le_total c d with hcd | hcd
    · rw [min_eq_left hcd, max_eq_right hcd, he c d hcd, abs_sub_comm]
      apply abs_of_nonneg
      dsimp [F]
      split_ifs <;> norm_num at * <;> linarith
    · rw [min_eq_right hcd, max_eq_left hcd, he d c hcd]
      apply abs_of_nonneg
      dsimp [F]
      split_ifs <;> norm_num at * <;> linarith
  rw [he a b hab, he a' b' hab', ← h a a', ← h b b']
  calc |F b - F a - (F b' - F a')| = |(F b - F b') - (F a - F a')| := by ring_nf
    _ ≤ _ := by simpa [add_comm] using abs_sub (F b - F b') (F a - F a')

private def boundedInv (a u : ℝ) : ℝ := 1 / max a u

private theorem boundedInv_bounds {a : ℝ} (ha : 0 < a) (u : ℝ) :
    0 ≤ boundedInv a u ∧ boundedInv a u ≤ 1 / a :=
  ⟨one_div_nonneg.mpr (ha.le.trans (le_max_left ..)), one_div_le_one_div_of_le ha (le_max_left ..)⟩

private theorem boundedInv_lip {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    |boundedInv a u - boundedInv a v| ≤ |u - v| / a ^ 2 := by
  have hu := ha.trans_le (le_max_left a u)
  have hv := ha.trans_le (le_max_left a v)
  unfold boundedInv
  rw [div_sub_div _ _ hu.ne' hv.ne', one_mul, mul_one, abs_div,
    abs_of_pos (mul_pos hu hv), abs_sub_comm (max a v) (max a u)]
  refine div_le_div₀ (abs_nonneg _) ?_ (by positivity) ?_
  · simpa using abs_max_sub_max_le_max a u a v
  · simpa [pow_two] using mul_le_mul (le_max_left a u) (le_max_left a v) ha.le hu.le

private theorem kernel_eq {a : ℝ} {e : ℝ × ℝ} (he : a ≤ e.1) (u : ℝ) :
    exponentKernel e u = boundedInv a u * intervalBit e.1 e.2 u := by
  simp only [exponentKernel, intervalBit, indicator_apply, Pi.one_apply]
  split_ifs with hu
  · rw [boundedInv, max_eq_right (he.trans hu.1.le), mul_one]
  · simp

theorem exponentKernel_bound {a : ℝ} (ha : 0 < a) {e : ℝ × ℝ} (he : a ≤ e.1) (u : ℝ) :
    |exponentKernel e u| ≤ 1 / a := by
  simp only [exponentKernel, indicator_apply]
  split_ifs with hu
  · rw [abs_of_nonneg (one_div_nonneg.mpr ((ha.le.trans he).trans hu.1.le))]
    exact one_div_le_one_div_of_le ha (he.trans hu.1.le)
  · simp [ha.le]

theorem exponentKernel_integrable {a : ℝ} (ha : 0 < a) {e : ℝ × ℝ} (he : a ≤ e.1) :
    Integrable (exponentKernel e) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  refine Measure.integrableOn_of_bounded (M := 1 / a) (by simp)
    (measurable_const.div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu => ?_))
  rw [Real.norm_eq_abs, ← indicator_of_mem hu (fun s : ℝ => 1 / s)]
  exact exponentKernel_bound ha he u

private theorem shiftedKernel_integrable {a : ℝ} (ha : 0 < a) {e : ℝ × ℝ} (he : a ≤ e.1) (d : ℝ) :
    Integrable (fun u => exponentKernel e (u + d)) :=
  (exponentKernel_integrable ha he).comp_add_right d

/-- Moving either endpoint costs its absolute displacement in `L¹`. -/
theorem exponentKernel_endpoint_error {a : ℝ} (ha : 0 < a) {e e' : ℝ × ℝ}
    (he : a ≤ e.1) (hee : e.1 ≤ e.2) (he' : a ≤ e'.1) (hee' : e'.1 ≤ e'.2) :
    (∫ u, |exponentKernel e u - exponentKernel e' u|) ≤ (|e.1 - e'.1| + |e.2 - e'.2|) / a := by
  let I := intervalBit (min e.1 e'.1) (max e.1 e'.1)
  let J := intervalBit (min e.2 e'.2) (max e.2 e'.2)
  have hI : Integrable I := intervalBit_integrable ..
  have hJ : Integrable J := intervalBit_integrable ..
  have hpt (u : ℝ) : |exponentKernel e u - exponentKernel e' u| ≤ (1 / a) * (I u + J u) := by
    rw [kernel_eq he, kernel_eq he', ← mul_sub, abs_mul, abs_of_nonneg (boundedInv_bounds ha u).1]
    exact mul_le_mul (boundedInv_bounds ha u).2 (intervalBit_diff hee hee' u) (abs_nonneg _) (by positivity)
  calc _ ≤ ∫ u, (1 / a) * (I u + J u) :=
        integral_mono ((exponentKernel_integrable ha he).sub (exponentKernel_integrable ha he')).abs
          ((hI.add hJ).const_mul _) hpt
    _ = _ := by
      rw [integral_const_mul, integral_add hI hJ, intervalBit_integral (min_le_max ..),
        intervalBit_integral (min_le_max ..), max_sub_min_eq_abs, max_sub_min_eq_abs]
      rw [abs_sub_comm e'.1 e.1, abs_sub_comm e'.2 e.2]
      ring

/-- Translating a clipped reciprocal kernel costs `O(|d|)` in `L¹`, including both jumps. -/
theorem exponentKernel_translation_error {a b : ℝ} (ha : 0 < a) {e : ℝ × ℝ}
    (he : a ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ b) (d : ℝ) :
    (∫ u, |exponentKernel e (u + d) - exponentKernel e u|) ≤
      ((b - a) / a ^ 2 + 2 / a) * |d| := by
  let I := intervalBit (e.1 - d) (e.2 - d)
  let J := intervalBit (min (e.1 - d) e.1) (max (e.1 - d) e.1)
  let K := intervalBit (min (e.2 - d) e.2) (max (e.2 - d) e.2)
  have hI : Integrable I := intervalBit_integrable ..
  have hJ : Integrable J := intervalBit_integrable ..
  have hK : Integrable K := intervalBit_integrable ..
  have hshift (u : ℝ) : intervalBit e.1 e.2 (u + d) = I u := by
    have h : u + d ∈ Ioc e.1 e.2 ↔ u ∈ Ioc (e.1 - d) (e.2 - d) := by
      simp only [mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    simp [I, intervalBit, indicator_apply, h]
  have hpt (u : ℝ) : |exponentKernel e (u + d) - exponentKernel e u| ≤
      (|d| / a ^ 2) * I u + (1 / a) * (J u + K u) := by
    rw [kernel_eq he.1, kernel_eq he.1, hshift,
      show boundedInv a (u + d) * I u - boundedInv a u * intervalBit e.1 e.2 u =
        (boundedInv a (u + d) - boundedInv a u) * I u +
          boundedInv a u * (I u - intervalBit e.1 e.2 u) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (intervalBit_nonneg ..)]
      exact mul_le_mul_of_nonneg_right (by simpa using boundedInv_lip ha (u + d) u) (intervalBit_nonneg ..)
    · rw [abs_mul, abs_of_nonneg (boundedInv_bounds ha u).1]
      exact mul_le_mul (boundedInv_bounds ha u).2
        (intervalBit_diff (sub_le_sub_right he.2.1 d) he.2.1 u) (abs_nonneg _) (by positivity)
  calc _ ≤ ∫ u, (|d| / a ^ 2) * I u + (1 / a) * (J u + K u) :=
        integral_mono ((shiftedKernel_integrable ha he.1 d).sub (exponentKernel_integrable ha he.1)).abs
          ((hI.const_mul _).add ((hJ.add hK).const_mul _)) hpt
    _ = (|d| / a ^ 2) * (e.2 - e.1) + (1 / a) * (|d| + |d|) := by
        have hJK : Integrable (fun u => J u + K u) := hJ.add hK
        rw [integral_add (hI.const_mul _) (hJK.const_mul _), integral_const_mul,
          integral_const_mul, integral_add hJ hK, intervalBit_integral (sub_le_sub_right he.2.1 d),
          intervalBit_integral (min_le_max ..), intervalBit_integral (min_le_max ..),
          max_sub_min_eq_abs, max_sub_min_eq_abs]
        rw [show e.2 - d - (e.1 - d) = e.2 - e.1 by ring,
          show e.1 - (e.1 - d) = d by ring, show e.2 - (e.2 - d) = d by ring]
    _ ≤ _ := by
      calc _ ≤ (|d| / a ^ 2) * (b - a) + (1 / a) * (|d| + |d|) :=
             add_le_add (mul_le_mul_of_nonneg_left (by linarith [he.1, he.2.2]) (by positivity)) le_rfl
        _ = _ := by ring

private def convolve (f g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ u, f u * g (s - u)

private theorem sliceDensity_cons {e : ℝ × ℝ} {l : List (ℝ × ℝ)} (hl : l ≠ [])
    (he : e.1 ≤ e.2) (s : ℝ) :
    sliceDensity (e :: l) s = convolve (exponentKernel e) (sliceDensity l) s := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons q l =>
    rw [sliceDensity, convolve, intervalIntegral.integral_of_le he]
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by
      simp only [exponentKernel, indicator_apply]
      split_ifs <;> ring

private theorem convolve_change_left {f f' g : ℝ → ℝ} (hf : Integrable f) (hf' : Integrable f')
    (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) (s : ℝ) :
    |convolve f g s - convolve f' g s| ≤ M * (∫ u, |f u - f' u|) := by
  let G (u : ℝ) := g (s - u)
  have hGa : AEStronglyMeasurable G volume := (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hGb : ∀ᵐ u ∂volume, ‖G u‖ ≤ M := Filter.Eventually.of_forall fun u => by
    simpa [Real.norm_eq_abs, G] using hM (s - u)
  unfold convolve
  rw [← integral_sub (hf.mul_bdd hGa hGb) (hf'.mul_bdd hGa hGb)]
  simp_rw [← sub_mul]
  calc |∫ u, (f u - f' u) * G u| ≤ ∫ u, |(f u - f' u) * G u| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => (f u - f' u) * G u)
    _ ≤ ∫ u, M * |f u - f' u| :=
        integral_mono ((hf.sub hf').mul_bdd hGa hGb).abs ((hf.sub hf').abs.const_mul M)
          (fun u => by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
    _ = _ := integral_const_mul _ _

/-- Degree at least two gives a uniform Lipschitz bound by translating one coordinate
in `L¹` and taking the other slice in `L∞`. No positive-density assumption is used. -/
theorem sliceDensity_translation_error {a b : ℝ} (ha : 0 < a) {l : List (ℝ × ℝ)}
    (hdeg : 2 ≤ l.length) (hl : ∀ e ∈ l, a ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ b) (s d : ℝ) :
    |sliceDensity l (s + d) - sliceDensity l s| ≤
      ((max 1 (1 / a) * max 1 (b / a)) ^ (l.length - 1) * ((b - a) / a ^ 2 + 2 / a)) * |d| := by
  cases l with
  | nil => simp at hdeg
  | cons e l =>
    have hne : l ≠ [] := by intro h; simp [h] at hdeg
    have he := hl e List.mem_cons_self
    have ht (z : ℝ × ℝ) (hz : z ∈ l) := hl z (List.mem_cons_of_mem _ hz)
    have hmeas := sliceDensity_measurable (l := l) (fun z hz => (ht z hz).2.1)
    let M := (max 1 (1 / a) * max 1 (b / a)) ^ l.length
    have hM (v : ℝ) : |sliceDensity l v| ≤ M := by
      rw [abs_of_nonneg (sliceDensity_nonneg (fun z hz => ⟨ha.trans_le (ht z hz).1, (ht z hz).2.1⟩) _)]
      exact sliceDensity_le ha ht _
    rw [sliceDensity_cons hne he.2.1, sliceDensity_cons hne he.2.1]
    have hshift : convolve (exponentKernel e) (sliceDensity l) (s + d) =
        convolve (fun u => exponentKernel e (u + d)) (sliceDensity l) s := by
      unfold convolve
      rw [← integral_add_right_eq_self (μ := volume)
        (fun u => exponentKernel e u * sliceDensity l (s + d - u)) d]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by
        dsimp only
        rw [show s + d - (u + d) = s - u by ring]
    rw [hshift]
    have hb := convolve_change_left (shiftedKernel_integrable ha he.1 d)
      (exponentKernel_integrable ha he.1) hmeas hM s
    refine hb.trans ((mul_le_mul_of_nonneg_left (exponentKernel_translation_error ha he d) (by positivity)).trans_eq ?_)
    simp only [List.length_cons, Nat.add_sub_cancel, M, mul_assoc]

private theorem convolve_flip (f g : ℝ → ℝ) (s : ℝ) : convolve f g s = convolve g f s := by
  unfold convolve
  rw [← integral_sub_left_eq_self (fun u => f u * g (s - u)) volume s]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by simp [mul_comm]

private theorem convolve_change_right {f g g' : ℝ → ℝ} (hf : Integrable f)
    (hg : Measurable g) (hg' : Measurable g') {M E : ℝ}
    (hM : ∀ u, |g u| ≤ M) (hM' : ∀ u, |g' u| ≤ M)
    (hE : ∀ u, |g u - g' u| ≤ E) (s : ℝ) :
    |convolve f g s - convolve f g' s| ≤ (∫ u, |f u|) * E := by
  have h₁ : Integrable (fun u => f u * g (s - u)) :=
    hf.mul_bdd (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hM (s - u))
  have h₂ : Integrable (fun u => f u * g' (s - u)) :=
    hf.mul_bdd (hg'.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hM' (s - u))
  unfold convolve
  rw [← integral_sub h₁ h₂]
  calc |∫ u, f u * g (s - u) - f u * g' (s - u)| ≤ ∫ u, |f u * g (s - u) - f u * g' (s - u)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun u => f u * g (s - u) - f u * g' (s - u))
    _ ≤ (∫ u, |f u| * E) := integral_mono (h₁.sub h₂).abs (hf.abs.mul_const _)
      (fun u => by rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hE _) (abs_nonneg _))
    _ = _ := integral_mul_const _ _

private theorem exponentKernel_mass_le {a b : ℝ} (ha : 0 < a) {e : ℝ × ℝ}
    (he : a ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ b) :
    (∫ u, |exponentKernel e u|) ≤ max 1 (1 / a) * max 1 (b / a) := by
  have h (u : ℝ) : |exponentKernel e u| ≤ (1 / a) * intervalBit e.1 e.2 u := by
    rw [kernel_eq he.1, abs_mul, abs_of_nonneg (boundedInv_bounds ha u).1,
      abs_of_nonneg (intervalBit_nonneg ..)]
    exact mul_le_mul_of_nonneg_right (boundedInv_bounds ha u).2 (intervalBit_nonneg ..)
  calc _ ≤ ∫ u, (1 / a) * intervalBit e.1 e.2 u := integral_mono
        (exponentKernel_integrable ha he.1).abs ((intervalBit_integrable ..).const_mul _) h
    _ = (e.2 - e.1) / a := by rw [integral_const_mul, intervalBit_integral he.2.1]; ring
    _ ≤ b / a := div_le_div_of_nonneg_right (by linarith [he.1, he.2.2]) ha.le
    _ ≤ _ := (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))

/-- The slice density changes uniformly by an absolute error when the endpoints in each
coordinate move by at most `δ`. The estimate still holds when a clipped interval collapses. -/
theorem sliceDensity_endpoint_error {a b δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    {l l' : List (ℝ × ℝ)} (hdeg : 2 ≤ l.length)
    (hl : ∀ e ∈ l, a ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ b)
    (hl' : ∀ e ∈ l', a ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ b)
    (hends : List.Forall₂ (fun e e' : ℝ × ℝ => |e.1 - e'.1| + |e.2 - e'.2| ≤ δ) l l') (s : ℝ) :
    |sliceDensity l s - sliceDensity l' s| ≤ (l.length : ℝ) *
      (max 1 (1 / a) * max 1 (b / a)) ^ (l.length - 1) * (δ / a) := by
  let C := max 1 (1 / a) * max 1 (b / a)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbounded (L : List (ℝ × ℝ)) (hL : ∀ e ∈ L, a ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ b) (u : ℝ) :
      |sliceDensity L u| ≤ C ^ L.length := by
    rw [abs_of_nonneg (sliceDensity_nonneg (fun e he => ⟨ha.trans_le (hL e he).1, (hL e he).2.1⟩) u)]
    exact sliceDensity_le ha hL u
  induction l generalizing l' s with
  | nil => simp at hdeg
  | cons e l ih =>
    cases hends with
    | cons hedd ht =>
      rename_i e' l'
      have hne : l ≠ [] := by intro h; simp [h] at hdeg
      have hlen := ht.length_eq
      have hne' : l' ≠ [] := by intro h; rw [h, List.length_nil] at hlen; exact hne (List.length_eq_zero_iff.mp hlen)
      have he := hl e List.mem_cons_self
      have he' := hl' e' List.mem_cons_self
      have ht₁ (z : ℝ × ℝ) (hz : z ∈ l) := hl z (List.mem_cons_of_mem _ hz)
      have ht₂ (z : ℝ × ℝ) (hz : z ∈ l') := hl' z (List.mem_cons_of_mem _ hz)
      have hmeas := sliceDensity_measurable (l := l) (fun z hz => (ht₁ z hz).2.1)
      have hmeas' := sliceDensity_measurable (l := l') (fun z hz => (ht₂ z hz).2.1)
      have hi := exponentKernel_integrable ha he.1
      have hi' := exponentKernel_integrable ha he'.1
      have haErr : |convolve (exponentKernel e) (sliceDensity l) s -
          convolve (exponentKernel e') (sliceDensity l) s| ≤ C ^ l.length * (δ / a) := by
        refine (convolve_change_left hi hi' hmeas (hbounded l ht₁) s).trans ?_
        exact mul_le_mul_of_nonneg_left ((exponentKernel_endpoint_error ha he.1 he.2.1 he'.1 he'.2.1).trans
          (div_le_div_of_nonneg_right hedd ha.le)) (pow_nonneg hC _)
      have hbErr : |convolve (exponentKernel e') (sliceDensity l) s -
          convolve (exponentKernel e') (sliceDensity l') s| ≤ (l.length : ℝ) * C ^ l.length * (δ / a) := by
        by_cases ht' : 2 ≤ l.length
        · have heach (u : ℝ) : |sliceDensity l u - sliceDensity l' u| ≤
              (l.length : ℝ) * C ^ (l.length - 1) * (δ / a) := ih ht' ht₁ ht₂ ht u
          have hbb (u : ℝ) : |sliceDensity l' u| ≤ C ^ l.length := by rw [hlen]; exact hbounded l' ht₂ u
          refine (convolve_change_right hi' hmeas hmeas' (hbounded l ht₁) hbb heach s).trans ?_
          calc _ ≤ C * ((l.length : ℝ) * C ^ (l.length - 1) * (δ / a)) :=
                  mul_le_mul_of_nonneg_right (exponentKernel_mass_le ha he') (by positivity)
            _ = _ := by
              rw [show l.length = l.length - 1 + 1 by omega, pow_succ]
              simp only [Nat.add_sub_cancel]
              ring
        · have h1 : l.length = 1 := by
            have hp := List.length_pos_iff.mpr hne
            omega
          obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp h1
          have hlen' : l'.length = 1 := by simpa using hlen.symm
          obtain ⟨z', rfl⟩ := List.length_eq_one_iff.mp hlen'
          have hz := ht₁ z (by simp)
          have hz' := ht₂ z' (by simp)
          have hbox : |z.1 - z'.1| + |z.2 - z'.2| ≤ δ := (List.forall₂_cons.mp ht).1
          simp only [sliceDensity, List.length_singleton, Nat.cast_one, one_mul, pow_one]
          rw [convolve_flip (exponentKernel e') (exponentKernel z),
            convolve_flip (exponentKernel e') (exponentKernel z')]
          have hb (u : ℝ) : |exponentKernel e' u| ≤ C := by
            simpa only [sliceDensity, List.length_singleton, pow_one] using hbounded [e'] (by simpa using he') u
          refine (convolve_change_left (exponentKernel_integrable ha hz.1) (exponentKernel_integrable ha hz'.1)
            (exponentKernel_measurable e') hb s).trans ?_
          exact mul_le_mul_of_nonneg_left ((exponentKernel_endpoint_error ha hz.1 hz.2.1 hz'.1 hz'.2.1).trans
            (div_le_div_of_nonneg_right hbox ha.le)) hC
      rw [sliceDensity_cons hne he.2.1, sliceDensity_cons hne' he'.2.1]
      calc _ ≤ _ := abs_sub_le _ (convolve (exponentKernel e') (sliceDensity l) s) _
        _ ≤ C ^ l.length * (δ / a) + (l.length : ℝ) * C ^ l.length * (δ / a) := add_le_add haErr hbErr
        _ = _ := by simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

end

end Goldbach.DS5Profile
