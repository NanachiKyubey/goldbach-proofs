import Goldbach.SieveRange4MeanAuxBox

/-! The prime harmonic interface: fixed boxes and moving cell boundaries. -/

namespace Goldbach

open Finset Filter MeasureTheory
open GoldbachBridge.RoughReflection
open scoped Classical Interval Topology

noncomputable section

namespace SieveRange4Mean

open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)

/-- The upper corner sum of a box, in units of `1/1001`. -/
def boxTop (l : List ℕ) : ℕ := (l.map (· + 1)).sum

lemma boxTop_cons (b : ℕ) (l : List ℕ) : boxTop (b :: l) = (b + 1) + boxTop l := by
  simp [boxTop]

/-- The generated boxes are sorted, start at `lo` and have cell sum at most `budget`. -/
lemma boxes_props : ∀ (k lo budget : ℕ) (l : List ℕ), l ∈ sr4Boxes k lo budget →
    l.length = k ∧ (∀ v ∈ l, lo ≤ v) ∧ l.sum ≤ budget ∧ l.Pairwise (· ≤ ·)
  | 0, lo, budget, l, h => by
    simp only [sr4Boxes, List.mem_singleton] at h
    subst h
    simp
  | k + 1, lo, budget, l, h => by
    simp only [sr4Boxes, List.mem_flatMap, List.mem_map, List.mem_range'_1] at h
    obtain ⟨b, ⟨hb1, hb2⟩, l', hl', rfl⟩ := h
    obtain ⟨hlen, hge, hsum, hpw⟩ := boxes_props k b (budget - b) l' hl'
    have hbk : b < budget / (k + 1) + 1 := by omega
    have hbb : b ≤ budget := by
      have := Nat.div_le_self budget (k + 1)
      omega
    refine ⟨by simp [hlen], ?_, ?_, List.pairwise_cons.mpr ⟨hge, hpw⟩⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hb1
      · exact hb1.trans (hge v hv)
    · simp only [List.sum_cons]
      omega

lemma map_succ_sum : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length
  | [] => by simp
  | a :: t => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, map_succ_sum t]
    omega

lemma markBoxes_sum_le {l : List ℕ} (hl : l ∈ sr4MarkBoxes) : l.sum ≤ 571 := by
  simp only [sr4MarkBoxes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
  obtain ⟨k, hk, hlk⟩ := hl
  exact (boxes_props k 143 571 l hlk).2.2.1

lemma markBoxes_props {l : List ℕ} (hl : l ∈ sr4MarkBoxes) :
    1 ≤ l.length ∧ l.length ≤ 3 ∧ (∀ v ∈ l, 143 ≤ v ∧ v ≤ 571) ∧
      (l.map (· + 1)).sum ≤ 574 ∧ l.Pairwise (· ≤ ·) := by
  simp only [sr4MarkBoxes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
  obtain ⟨k, hk, hlk⟩ := hl
  obtain ⟨hlen, hge, hsum, hpw⟩ := boxes_props k 143 571 l hlk
  have hlen3 : l.length ≤ 3 := by rcases hk with rfl | rfl | rfl <;> omega
  refine ⟨by rcases hk with rfl | rfl | rfl <;> omega, hlen3,
    fun v hv => ⟨hge v hv, ?_⟩, ?_, hpw⟩
  · have : v ≤ l.sum := List.le_sum_of_mem hv
    omega
  · rw [map_succ_sum]
    omega

lemma primeBox_congr {X : ℕ} (hX : 1 < X) {g g' : ℝ → ℝ} :
    ∀ (bs seen : List ℕ) (s : ℝ),
      (∀ v ∈ Set.Icc (s - (boxTop bs : ℝ) / 1001) (s - (bs.sum : ℝ) / 1001),
        g v = g' v) →
      sr4PrimeBox X g bs seen s = sr4PrimeBox X g' bs seen s
  | [], _, s, h => by
    simp only [sr4PrimeBox]
    exact h s ⟨by simp [boxTop], by simp⟩
  | b :: bs, seen, s, h => by
    rw [primeBox_cons, primeBox_cons]
    refine sum_congr rfl fun q hq => ?_
    have hqC := (mem_filter.mp hq).1
    obtain ⟨h1, h2⟩ := exponent_of_cellPrimes hX hqC
    rw [primeBox_congr hX bs (q :: seen) (s - primeExponent X q) ?_]
    intro v hv
    apply h
    simp only [boxTop_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at hv ⊢
    constructor
    · have := hv.1
      linarith
    · have := hv.2
      linarith

lemma intBox_congr {g g' : ℝ → ℝ} :
    ∀ (bs : List ℕ) (s : ℝ),
      (∀ v ∈ Set.Icc (s - (boxTop bs : ℝ) / 1001) (s - (bs.sum : ℝ) / 1001),
        g v = g' v) →
      sr4IntBox g bs s = sr4IntBox g' bs s
  | [], s, h => by
    simp only [sr4IntBox]
    exact h s ⟨by simp [boxTop], by simp⟩
  | b :: bs, s, h => by
    rw [intBox_cons, intBox_cons]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    simp only
    rw [intBox_congr bs (s - u) ?_]
    intro v hv
    apply h
    simp only [boxTop_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at hv ⊢
    constructor
    · have := hv.1
      have := hu.2
      linarith
    · have := hv.2
      have := hu.1
      linarith

lemma level_eq : sr4Level = 572 / 1001 := rfl

/-- The clamped extension of a weight continuous on `[2/5, 1]`. -/
def clampWeight (g : ℝ → ℝ) (s : ℝ) : ℝ := g (max (2 / 5) (min s 1))

lemma clampWeight_continuous {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (2 / 5) 1)) :
    Continuous (clampWeight g) := by
  apply hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
  intro s
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma clampWeight_eq {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (2 / 5) 1) :
    clampWeight g s = g s := by
  unfold clampWeight
  rw [min_eq_left hs.2, max_eq_right hs.1]

lemma box_range {l : List ℕ} (hl : l ∈ sr4MarkBoxes) :
    Set.Icc (1 - (boxTop l : ℝ) / 1001) (1 - (l.sum : ℝ) / 1001) ⊆
      Set.Icc (2 / 5) 1 := by
  obtain ⟨-, -, -, hsum, -⟩ := markBoxes_props hl
  have h1 : (boxTop l : ℝ) ≤ 574 := by unfold boxTop; exact_mod_cast hsum
  have h2 : (0 : ℝ) ≤ l.sum := Nat.cast_nonneg _
  intro v hv
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

lemma markBox_tendsto {l : List ℕ} (hl : l ∈ sr4MarkBoxes) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (2 / 5) 1)) :
    Tendsto (fun X : ℕ => sr4PrimeBox X g l [] 1) atTop (𝓝 (sr4IntBox g l 1)) := by
  obtain ⟨-, -, hv, -, -⟩ := markBoxes_props hl
  have hcl := clampWeight_continuous hg
  have hrange := box_range hl
  have hI : sr4IntBox g l 1 = sr4IntBox (clampWeight g) l 1 :=
    intBox_congr l 1 fun v hv' => (clampWeight_eq (hrange hv')).symm
  rw [hI]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hU := box_uniform hcl l (fun b hb => ⟨(hv b hb).1, by have := (hv b hb).2; omega⟩)
    1 1 0 (show 0 < ε / 2 by positivity)
  filter_upwards [hU, eventually_gt_atTop (1 : ℕ)] with X hX hX1
  rw [primeBox_congr hX1 l [] 1 fun v hv' => (clampWeight_eq (hrange hv')).symm, Real.dist_eq]
  exact (hX 1 ⟨le_rfl, le_rfl⟩ [] le_rfl).trans_lt (by linarith)

/-- A moving cell boundary carries vanishing reciprocal prime mass. -/
lemma moving_window_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (fun X : ℕ => ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4) ^ u ≤ (q : ℝ) ∧ (q : ℝ) ≤ (x X) ^ u), (q : ℝ)⁻¹) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  set δ := u * min (1 / 2) (ε / 4) with hδ
  have hmin0 : 0 < min (1 / 2 : ℝ) (ε / 4) := lt_min (by norm_num) (by positivity)
  have hδ0 : 0 < δ := mul_pos hu hmin0
  have hδu : δ ≤ u / 2 := by
    rw [hδ]
    nlinarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
  have hud : 0 < u - δ := by linarith
  have hlogbound : Real.log (u / (u - δ)) < ε := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu hud)
    have h2 : u / (u - δ) - 1 = δ / (u - δ) := by field_simp; ring
    have h3 : δ / (u - δ) ≤ 2 * δ / u := by
      rw [div_le_div_iff₀ hud hu]
      nlinarith
    have h4 : 2 * δ / u ≤ ε / 2 := by
      rw [div_le_iff₀ hu, hδ]
      nlinarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
    linarith
  have hwin := prime_reciprocal_window_tendsto hud (show u - δ < u by linarith)
  have hgrow : Tendsto (fun X : ℕ => x X ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hwin.eventually_lt_const hlogbound,
    hgrow.eventually_gt_atTop ((4 : ℝ) ^ u), eventually_gt_atTop (1 : ℕ)] with X hXw hXg hX
  have hx : 1 < x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith
  have hsub : (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4) ^ u ≤ (q : ℝ) ∧ (q : ℝ) ≤ (x X) ^ u) ⊆ primeReciprocalWindow X (u - δ) u := by
    intro q hq
    obtain ⟨-, hp, hlo, hhi⟩ := mem_filter.mp hq
    refine mem_primeReciprocalWindow.mpr ⟨?_, hhi, hp⟩
    refine lt_of_lt_of_le ?_ hlo
    show x X ^ (u - δ) < (x X / 4) ^ u
    rw [Real.div_rpow hx0.le (by norm_num), Real.rpow_sub hx0]
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hx0 _) (by positivity) hXg
  have hnn : 0 ≤ ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4) ^ u ≤ (q : ℝ) ∧ (q : ℝ) ≤ (x X) ^ u), (q : ℝ)⁻¹ :=
    sum_nonneg fun _ _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
  simpa only [one_div] using hXw

end SieveRange4Mean

open SieveRange4Mean

theorem sr4_prime_harmonic_of : sr4_prime_harmonic := by
  refine ⟨fun b hb g hg => markBox_tendsto hb hg, fun u hu => ?_⟩
  exact moving_window_tendsto (lt_of_lt_of_le (by norm_num [sr4Theta]) hu.1)

end
end Goldbach
