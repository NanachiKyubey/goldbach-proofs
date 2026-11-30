import Mathlib
import Conjectures.Goldbach.WeightArcSplit

open MeasureTheory
open Conjectures.Goldbach.WeightArcSplit_aux

namespace Conjectures.Goldbach.MajorArcLocalModel_aux

/-- Left endpoint of the neighbourhood of the rational point `a / q` of width `Q n / (q * n)`. -/
noncomputable def arcLo (n q a : ℕ) : ℝ :=
  (a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ))

/-- Right endpoint of the neighbourhood of the rational point `a / q` of width `Q n / (q * n)`. -/
noncomputable def arcHi (n q a : ℕ) : ℝ :=
  (a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))

/-- The closed neighbourhood of `a / q` used in the definition of the major arcs. -/
noncomputable def arcIcc (n q a : ℕ) : Set ℝ := Set.Icc (arcLo n q a) (arcHi n q a)

/-- The left endpoint clipped to the unit interval. -/
noncomputable def arcLo1 (n q a : ℕ) : ℝ := max 0 (arcLo n q a)

/-- The right endpoint clipped to the unit interval. -/
noncomputable def arcHi1 (n q a : ℕ) : ℝ := min 1 (arcHi n q a)

/-- The numerators `0 ≤ a ≤ q` that are coprime to `q`. -/
def redRange (q : ℕ) : Finset ℕ :=
  (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)

lemma redRange_one : redRange 1 = {0, 1} := by
  ext a
  simp only [redRange, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, ha1⟩, _⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · exact ⟨⟨Nat.zero_le 0, Nat.zero_le 1⟩, by decide⟩
    · exact ⟨⟨Nat.zero_le 1, le_rfl⟩, by decide⟩

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp_ofReal_mul_I]

lemma norm_S_le (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    ‖S n u t‖ ≤ Finset.sum (Finset.range (n + 1)) (fun k => |u k|) := by
  unfold S
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The integrand is bounded by the squared one-norm of the weight. -/
lemma norm_fU_le (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    ‖fU n u t‖ ≤ (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2 := by
  unfold fU
  rw [norm_mul, norm_pow, norm_E, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_S_le n u t) 2

/-- Any interval integral of the integrand is bounded by the length times the squared one-norm. -/
lemma norm_arc_integral_le (n : ℕ) (u : ℕ → ℝ) (c d : ℝ) (hcd : c ≤ d) :
    ‖intervalIntegral (fU n u) c d volume‖ ≤
      (d - c) * (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2) ?_).trans_eq ?_
  · intro x _
    exact norm_fU_le n u x
  · rw [abs_of_nonneg (sub_nonneg.mpr hcd), mul_comm]

/-- The major arcs are exactly the union of the rational neighbourhoods. -/
lemma arcs_eq_iUnion (n : ℕ) :
    arcs n = ⋃ q ∈ Finset.Icc 1 (Q n), ⋃ a ∈ redRange q, arcIcc n q a := by
  apply Set.Subset.antisymm
  · intro t ht
    have ht' : ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := ht
    rcases ht' with ⟨q, a, hq1, hqQ, haq, hcop, hrad⟩
    refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, ?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le a, haq⟩, hcop⟩, ?_⟩⟩
    have h1 := (abs_le.mp hrad).1
    have h2 := (abs_le.mp hrad).2
    simp only [arcIcc, arcLo, arcHi]
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  · intro t ht
    rcases Set.mem_iUnion.mp ht with ⟨q, hq⟩
    rcases Set.mem_iUnion.mp hq with ⟨hqmem, hq'⟩
    rcases Set.mem_iUnion.mp hq' with ⟨a, ha⟩
    rcases Set.mem_iUnion.mp ha with ⟨hamem, hmem⟩
    rcases Finset.mem_Icc.mp hqmem with ⟨hq1, hqQ⟩
    rcases Finset.mem_filter.mp hamem with ⟨haIcc, hcop⟩
    rcases Finset.mem_Icc.mp haIcc with ⟨_, haq⟩
    rcases Set.mem_Icc.mp hmem with ⟨hlo, hhi⟩
    simp only [arcLo, arcHi] at hlo hhi
    show ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))
    exact ⟨q, a, hq1, hqQ, haq, hcop, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma arcs_subset (n : ℕ) :
    arcs n ⊆ ⋃ q ∈ Finset.Icc 1 (Q n),
      ⋃ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
        Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
  intro t ht
  have ht' := ht
  rw [arcs_eq_iUnion] at ht'
  simpa only [redRange, arcIcc, arcLo, arcHi] using ht'

/-- Neighbourhoods of two distinct reduced rationals are disjoint once `2 * (Q n) ^ 2 < n`. -/
lemma arcIcc_disjoint (n q r a b : ℕ) (hq1 : 1 ≤ q) (hqQ : q ≤ Q n) (hr1 : 1 ≤ r)
    (hrQ : r ≤ Q n) (_ha : a ≤ q) (_hb : b ≤ r) (hne : a * r ≠ b * q)
    (hn : 2 * (Q n) ^ 2 < n) :
    Disjoint (arcIcc n q a) (arcIcc n r b) := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  rcases Set.mem_Icc.mp ht1 with ⟨hlo1, hhi1⟩
  rcases Set.mem_Icc.mp ht2 with ⟨hlo2, hhi2⟩
  simp only [arcLo, arcHi] at hlo1 hhi1 hlo2 hhi2
  have h1 : |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |t - (b : ℝ) / (r : ℝ)| ≤ (Q n : ℝ) / ((r : ℝ) * (n : ℝ)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq1
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr1
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsmall : Q n * r + Q n * q < n := by
    nlinarith [Nat.mul_le_mul_left (Q n) hrQ, Nat.mul_le_mul_left (Q n) hqQ]
  have hradii : (Q n : ℝ) / (q * n) + Q n / (r * n) < 1 / (q * r) := calc
    _ = ((Q n : ℝ) * r + Q n * q) / (q * r * n) := by field_simp
    _ < (n : ℝ) / (q * r * n) :=
      (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hsmall)
    _ = 1 / (q * r) := by field_simp
  have hsep : 1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - b / r| := by
    have hdiff : (a : ℝ) / q - b / r = (a * r - b * q) / (q * r) := by field_simp
    rw [hdiff, abs_div, abs_of_pos (mul_pos hqr hrr)]
    apply (div_le_div_iff_of_pos_right (mul_pos hqr hrr)).mpr
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hgap : (a : ℝ) * r + 1 ≤ b * q := by exact_mod_cast Nat.succ_le_of_lt hab
      linarith [neg_le_abs ((a : ℝ) * r - b * q)]
    · have hgap : (b : ℝ) * q + 1 ≤ a * r := by exact_mod_cast Nat.succ_le_of_lt hba
      linarith [le_abs_self ((a : ℝ) * r - b * q)]
  have htriangle := abs_sub_le ((a : ℝ) / q) t ((b : ℝ) / r)
  rw [abs_sub_comm ((a : ℝ) / q) t] at htriangle
  linarith

/-- The disjointness statement spelled out with the closed intervals of the rational
neighbourhoods. -/
lemma arcIcc_disjoint_explicit (n q r a b : ℕ) (hq1 : 1 ≤ q) (hqQ : q ≤ Q n) (hr1 : 1 ≤ r)
    (hrQ : r ≤ Q n) (ha : a ≤ q) (hb : b ≤ r) (hne : a * r ≠ b * q)
    (hn : 2 * (Q n) ^ 2 < n) :
    Disjoint
      (Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
        ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))))
      (Set.Icc ((b : ℝ) / (r : ℝ) - (Q n : ℝ) / ((r : ℝ) * (n : ℝ)))
        ((b : ℝ) / (r : ℝ) + (Q n : ℝ) / ((r : ℝ) * (n : ℝ)))) :=
  arcIcc_disjoint n q r a b hq1 hqQ hr1 hrQ ha hb hne hn

/-- Two reduced fractions with the same value are equal. -/
lemma coprime_cross_eq {q r a b : ℕ} (hr : 1 ≤ r) (hqa : Nat.Coprime a q)
    (hrb : Nat.Coprime b r) (h : a * r = b * q) : q = r ∧ a = b := by
  have hdvd1 : q ∣ a * r := ⟨b, by linarith⟩
  have hdvd2 : r ∣ b * q := ⟨a, by linarith⟩
  have hqr : q = r := Nat.dvd_antisymm (hqa.symm.dvd_of_dvd_mul_left hdvd1)
    (hrb.symm.dvd_of_dvd_mul_left hdvd2)
  refine ⟨hqr, ?_⟩
  have hmul : a * r = b * r := hqr ▸ h
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

lemma indicator_union_of_disjoint' {s t : Set ℝ} {f : ℝ → ℂ} (h : Disjoint s t) (x : ℝ) :
    (s ∪ t).indicator f x = s.indicator f x + t.indicator f x := by
  by_cases hx : x ∈ s
  · have hxt : x ∉ t := fun hxt => h.le_bot ⟨hx, hxt⟩
    rw [Set.indicator_of_mem (Set.mem_union_left t hx), Set.indicator_of_mem hx,
      Set.indicator_of_notMem hxt, add_zero]
  · by_cases hxt : x ∈ t
    · rw [Set.indicator_of_mem (Set.mem_union_right s hxt), Set.indicator_of_notMem hx,
        Set.indicator_of_mem hxt, zero_add]
    · rw [Set.indicator_of_notMem (fun h => (Set.mem_union x s t).mp h |>.elim hx hxt),
        Set.indicator_of_notMem hx, Set.indicator_of_notMem hxt, add_zero]

/-- The indicator of a finite disjoint union is the sum of the indicators. -/
lemma indicator_biUnion_eq_sum {ι : Type*} (s : Finset ι) (T : ι → Set ℝ) (f : ℝ → ℂ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j)) (x : ℝ) :
    (⋃ i ∈ s, T i).indicator f x = ∑ i ∈ s, (T i).indicator f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hd' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j) :=
      fun i hi j hj h => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) h
    have hda : ∀ i ∈ s, Disjoint (T a) (T i) := fun i hi =>
      hd a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, T i) = T a ∪ ⋃ i ∈ s, T i :=
      Finset.set_biUnion_insert a s T
    have hdisj : Disjoint (T a) (⋃ i ∈ s, T i) :=
      Set.disjoint_iUnion_right.mpr fun i =>
        Set.disjoint_iUnion_right.mpr fun hi => hda i hi
    rw [hunion, Finset.sum_insert ha]
    rw [← ih hd']
    exact indicator_union_of_disjoint' hdisj x

lemma disjoint_inner (n q : ℕ) (hq1 : 1 ≤ q) (hqQ : q ≤ Q n) (hn : 2 * (Q n) ^ 2 < n) :
    ∀ a ∈ redRange q, ∀ b ∈ redRange q, a ≠ b → Disjoint (arcIcc n q a) (arcIcc n q b) := by
  intro a ha b hb hab
  have haq : a ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have hbq : b ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
  refine arcIcc_disjoint n q q a b hq1 hqQ hq1 hqQ haq hbq ?_ hn
  intro h
  exact hab (Nat.eq_of_mul_eq_mul_right (by omega) h)

lemma disjoint_outer (n : ℕ) (hn : 2 * (Q n) ^ 2 < n) :
    ∀ q ∈ Finset.Icc 1 (Q n), ∀ r ∈ Finset.Icc 1 (Q n), q ≠ r →
      Disjoint (⋃ a ∈ redRange q, arcIcc n q a) (⋃ b ∈ redRange r, arcIcc n r b) := by
  intro q hq r hr hqr
  rw [Set.disjoint_left]
  rintro t ht1 ht2
  rcases Set.mem_iUnion.mp ht1 with ⟨a, ha1⟩
  rcases Set.mem_iUnion.mp ha1 with ⟨ha, ht1⟩
  rcases Set.mem_iUnion.mp ht2 with ⟨b, hb1⟩
  rcases Set.mem_iUnion.mp hb1 with ⟨hb, ht2⟩
  have hq' := Finset.mem_Icc.mp hq
  have hr' := Finset.mem_Icc.mp hr
  have haq : a ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have hbr : b ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
  have hcopq : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have hcopr : Nat.Coprime b r := (Finset.mem_filter.mp hb).2
  have hne : a * r ≠ b * q := fun h => hqr (coprime_cross_eq hr'.1 hcopq hcopr h).1
  exact (arcIcc_disjoint n q r a b hq'.1 hq'.2 hr'.1 hr'.2 haq hbr hne hn).le_bot ⟨ht1, ht2⟩

/-- The major-arc integrand splits as a finite sum of the indicators of the rational
neighbourhoods. -/
lemma indicator_arcs_eq_sum (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) (t : ℝ) :
    (arcs n).indicator (fU n u) t =
      ∑ q ∈ Finset.Icc 1 (Q n),
        (⋃ a ∈ redRange q, arcIcc n q a).indicator (fU n u) t := by
  rw [arcs_eq_iUnion, indicator_biUnion_eq_sum _ _ _ (disjoint_outer n hn) t]

lemma integral_indicator_of_superset (f : ℝ → ℂ) (s : Set ℝ) (c d : ℝ) (hcd : c ≤ d)
    (hs : Set.Ioc c d ⊆ s) (hmeas : MeasurableSet s) :
    intervalIntegral (fun t => s.indicator f t) c d volume = intervalIntegral f c d volume := by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
    intervalIntegral.intervalIntegral_eq_integral_uIoc, Set.uIoc_of_le hcd,
    MeasureTheory.setIntegral_indicator hmeas, Set.inter_eq_self_of_subset_left hs]

/-- Integrating the indicator of `[c, d]` over `[0, 1]` is the integral of `f` over `[c, d]`. -/
lemma integral_indicator_Icc_of_mem (f : ℝ → ℂ) (hf : Continuous f) (c d : ℝ)
    (hcd : c ≤ d) (hc : 0 ≤ c) (hd : d ≤ 1) :
    intervalIntegral (fun t => (Set.Icc c d).indicator f t) (0 : ℝ) 1 volume =
      intervalIntegral f c d volume := by
  have hg : ∀ x y, IntervalIntegrable (fun t => (Set.Icc c d).indicator f t) volume x y := by
    intro x y
    have h := hf.intervalIntegrable (μ := volume) x y
    exact ⟨h.1.indicator measurableSet_Icc, h.2.indicator measurableSet_Icc⟩
  have hz1 : intervalIntegral (fun t => (Set.Icc c d).indicator f t) (0 : ℝ) c volume = 0 := by
    have hcongr : ∀ t ∈ Set.uIoo (0 : ℝ) c, (Set.Icc c d).indicator f t = 0 := by
      intro t ht
      rw [Set.uIoo_of_le hc] at ht
      rw [Set.indicator_of_notMem]
      rintro ⟨h1, _⟩
      linarith [ht.2]
    rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_zero]
  have hz2 : intervalIntegral (fun t => (Set.Icc c d).indicator f t) d 1 volume = 0 := by
    have hcongr : ∀ t ∈ Set.uIoo d 1, (Set.Icc c d).indicator f t = 0 := by
      intro t ht
      rw [Set.uIoo_of_le hd] at ht
      rw [Set.indicator_of_notMem]
      rintro ⟨_, h2⟩
      linarith [ht.1]
    rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_zero]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hg 0 c) (hg c d)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hg 0 d) (hg d 1)
  rw [← hsplit2, ← hsplit1, hz1, hz2, add_zero, zero_add]
  exact integral_indicator_of_superset f (Set.Icc c d) c d hcd Set.Ioc_subset_Icc_self
    measurableSet_Icc

lemma arcLo1_le_arcHi1 (n q a : ℕ) (hq1 : 1 ≤ q) (haq : a ≤ q) (hn : 0 < n) :
    arcLo1 n q a ≤ arcHi1 n q a := by
  simp only [arcLo1, arcHi1, arcLo, arcHi]
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have haq' : (a : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq).mpr (by exact_mod_cast haq)
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq.le
  have hδ : (0 : ℝ) ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by positivity
  exact max_le (le_min zero_le_one (by linarith)) (le_min (by linarith) (by linarith))

/-- The integral over the unit interval of the indicator of one rational neighbourhood is the
integral of the integrand over the clipped interval. -/
lemma integral_indicator_arcIcc (n q a : ℕ) (u : ℕ → ℝ) (h : arcLo1 n q a ≤ arcHi1 n q a) :
    intervalIntegral (fun t => (arcIcc n q a).indicator (fU n u) t) (0 : ℝ) 1 volume =
      intervalIntegral (fU n u) (arcLo1 n q a) (arcHi1 n q a) volume := by
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (arcIcc n q a).indicator (fU n u) t =
        (Set.Icc (arcLo1 n q a) (arcHi1 n q a)).indicator (fU n u) t := by
    intro t ht
    have ht01 : (0 : ℝ) ≤ t ∧ t ≤ 1 := by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ht
    by_cases hmem : t ∈ arcIcc n q a
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem]
      show max 0 (arcLo n q a) ≤ t ∧ t ≤ min 1 (arcHi n q a)
      exact ⟨max_le ht01.1 hmem.1, le_min ht01.2 hmem.2⟩
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem]
      rintro ⟨h1, h2⟩
      simp only [arcLo1, arcHi1] at h1 h2
      exact hmem ⟨le_trans (le_max_right 0 _) h1, le_trans h2 (min_le_right 1 _)⟩
  rw [intervalIntegral.integral_congr hpt]
  exact integral_indicator_Icc_of_mem (fU n u) (continuous_fU n u) _ _ h
    (le_max_left 0 _) (min_le_left 1 _)

/-- The major-arc integral is the finite sum of the integrals over the rational neighbourhoods,
clipped to the unit interval. -/
lemma majorU_eq_sum (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) :
    majorU n u = ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      intervalIntegral (fU n u) (arcLo1 n q a) (arcHi1 n q a) volume := by
  have hint : ∀ s : Set ℝ, MeasurableSet s →
      IntervalIntegrable (s.indicator (fU n u)) volume (0 : ℝ) 1 := by
    intro s hs
    have h := (continuous_fU n u).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨h.1.indicator hs, h.2.indicator hs⟩
  have hmeas : ∀ q ∈ Finset.Icc 1 (Q n),
      MeasurableSet (⋃ a ∈ redRange q, arcIcc n q a) := fun q _ =>
    Finset.measurableSet_biUnion _ fun a _ => measurableSet_Icc
  unfold majorU
  rw [intervalIntegral.integral_congr (fun t _ => indicator_arcs_eq_sum n u hn t)]
  rw [intervalIntegral.integral_finsetSum fun q hq => hint _ (hmeas q hq)]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [intervalIntegral.integral_congr (fun t _ => indicator_biUnion_eq_sum _ _ _
    (fun a ha b hb hab => disjoint_inner n q (Finset.mem_Icc.mp hq).1
      (Finset.mem_Icc.mp hq).2 hn a ha b hb hab) t)]
  rw [intervalIntegral.integral_finsetSum
    fun a ha => hint (arcIcc n q a) measurableSet_Icc]
  refine Finset.sum_congr rfl fun a ha => ?_
  exact integral_indicator_arcIcc n q a u (arcLo1_le_arcHi1 n q a (Finset.mem_Icc.mp hq).1
    (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2 (by omega))

/-- The decomposition of the major-arc integral, spelled out. -/
lemma majorU_eq_sum_explicit (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) :
    majorU n u = Finset.sum (Finset.Icc 1 (Q n)) (fun q =>
      Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)) (fun a =>
        intervalIntegral (fU n u)
          (max 0 ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ))))
          (min 1 ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) volume)) := by
  simpa only [redRange, arcLo1, arcHi1, arcLo, arcHi] using majorU_eq_sum n u hn

lemma one_le_Q (n : ℕ) (hn1 : 1 ≤ n) : 1 ≤ Q n := by
  unfold Q
  have hlog : 1 ≤ Nat.log 2 (n + 2) := by
    have h := Nat.log_pos (b := 2) (by decide) (by omega : 2 ≤ n + 2)
    omega
  nlinarith

lemma Q_lt_n (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) : Q n < n := by
  have h1 : 1 ≤ Q n := one_le_Q n hn1
  nlinarith

/-- Only the arc around `0` with denominator `1` can reach to the left of the unit interval. -/
lemma arcLo_neg_imp (n q a : ℕ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) (hq : 1 ≤ q)
    (haq : a ≤ q) (hcop : Nat.Coprime a q) (hneg : arcLo n q a < 0) : q = 1 ∧ a = 0 := by
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < (q : ℝ) * (n : ℝ) := mul_pos hq' hn'
  simp only [arcLo] at hneg
  have hmul := mul_lt_mul_of_pos_right hneg hpos
  have heq : ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * ((q : ℝ) * (n : ℝ)) =
      (a : ℝ) * (n : ℝ) - (Q n : ℝ) := by field_simp
  have hkey : (a : ℝ) * (n : ℝ) < (Q n : ℝ) := by linarith
  have hkey' : a * n < Q n := by exact_mod_cast hkey
  have hlt : Q n < n := Q_lt_n n hn1 hn
  have ha0 : a = 0 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · rfl
    · exfalso
      nlinarith
  subst ha0
  refine ⟨?_, rfl⟩
  rw [Nat.coprime_zero_left] at hcop
  exact hcop

/-- Only the arc around `1` with denominator `1` can reach to the right of the unit interval. -/
lemma arcHi_gt_one_imp (n q a : ℕ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) (hq : 1 ≤ q)
    (haq : a ≤ q) (hcop : Nat.Coprime a q) (hgt : 1 < arcHi n q a) : q = 1 ∧ a = 1 := by
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < (q : ℝ) * (n : ℝ) := mul_pos hq' hn'
  simp only [arcHi] at hgt
  have hmul := mul_lt_mul_of_pos_right hgt hpos
  have heq : ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * ((q : ℝ) * (n : ℝ)) =
      (a : ℝ) * (n : ℝ) + (Q n : ℝ) := by field_simp
  have hkey : (q : ℝ) * (n : ℝ) < (a : ℝ) * (n : ℝ) + (Q n : ℝ) := by linarith
  have hsub : ((q - a : ℕ) : ℝ) = (q : ℝ) - (a : ℝ) := Nat.cast_sub haq
  have hkey' : (q - a) * n < Q n := by
    have hmul' : ((q - a : ℕ) : ℝ) * (n : ℝ) = (q : ℝ) * (n : ℝ) - (a : ℝ) * (n : ℝ) := by
      rw [hsub]
      ring
    have hreal : ((q - a : ℕ) : ℝ) * (n : ℝ) < (Q n : ℝ) := by linarith
    exact_mod_cast hreal
  have hlt : Q n < n := Q_lt_n n hn1 hn
  have hqa : q = a := by
    have hz : q - a = 0 := by
      rcases Nat.eq_zero_or_pos (q - a) with h | h
      · exact h
      · exfalso
        nlinarith
    omega
  subst hqa
  rw [Nat.coprime_self] at hcop
  exact ⟨hcop, hcop⟩

lemma arcLo_one_zero (n : ℕ) : arcLo n 1 0 = -(Q n : ℝ) / (n : ℝ) := by
  norm_num [arcLo]; ring

lemma arcLo1_one_zero (n : ℕ) (hn1 : 1 ≤ n) : arcLo1 n 1 0 = 0 := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnonneg : (0 : ℝ) ≤ (Q n : ℝ) / (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hn'.le
  have hle : -(Q n : ℝ) / (n : ℝ) ≤ 0 := by
    have h1 : -(Q n : ℝ) / (n : ℝ) = -((Q n : ℝ) / (n : ℝ)) := by ring
    rw [h1]
    linarith
  rw [arcLo1, arcLo_one_zero n, max_eq_left hle]

lemma arcLo_one_one_nonneg (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    0 ≤ arcLo n 1 1 := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlt : (Q n : ℝ) < (n : ℝ) := by exact_mod_cast Q_lt_n n hn1 hn
  have hdiv : (Q n : ℝ) / (n : ℝ) < 1 := (div_lt_one hn').mpr hlt
  have heq : arcLo n 1 1 = 1 - (Q n : ℝ) / (n : ℝ) := by norm_num [arcLo]
  linarith

lemma arcHi_one_one (n : ℕ) : arcHi n 1 1 = 1 + (Q n : ℝ) / (n : ℝ) := by
  norm_num [arcHi]

lemma arcHi1_one_one (n : ℕ) (hn1 : 1 ≤ n) : arcHi1 n 1 1 = 1 := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnonneg : (0 : ℝ) ≤ (Q n : ℝ) / (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hn'.le
  rw [arcHi1, arcHi_one_one n, min_eq_left (by linarith)]

lemma arcHi_one_zero_le_one (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    arcHi n 1 0 ≤ 1 := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlt : (Q n : ℝ) < (n : ℝ) := by exact_mod_cast Q_lt_n n hn1 hn
  have hdiv : (Q n : ℝ) / (n : ℝ) < 1 := (div_lt_one hn').mpr hlt
  have heq : arcHi n 1 0 = (Q n : ℝ) / (n : ℝ) := by norm_num [arcHi]
  linarith

/-- The sum of the integrals over the unclipped rational neighbourhoods equals the major-arc
integral plus the two pieces that stick out of the unit interval. -/
lemma sum_unclipped_eq (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (fU n u) (arcLo n q a) (arcHi n q a) volume) =
      majorU n u + intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume +
        intervalIntegral (fU n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) volume := by
  have hcont := continuous_fU n u
  have hterm : ∀ q ∈ Finset.Icc 1 (Q n), ∀ a ∈ redRange q,
      intervalIntegral (fU n u) (arcLo n q a) (arcHi n q a) volume =
        intervalIntegral (fU n u) (arcLo1 n q a) (arcHi1 n q a) volume +
        intervalIntegral (fU n u) (arcLo n q a) (arcLo1 n q a) volume +
        intervalIntegral (fU n u) (arcHi1 n q a) (arcHi n q a) volume := by
    intro q hq a ha
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (arcLo n q a) (arcLo1 n q a))
      (hcont.intervalIntegrable (μ := volume) (arcLo1 n q a) (arcHi1 n q a))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (arcLo n q a) (arcHi1 n q a))
      (hcont.intervalIntegrable (μ := volume) (arcHi1 n q a) (arcHi n q a))
    rw [← h2, ← h1]
    abel
  have hsum : (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (fU n u) (arcLo n q a) (arcHi n q a) volume) =
      (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (fU n u) (arcLo1 n q a) (arcHi1 n q a) volume) +
      (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (fU n u) (arcLo n q a) (arcLo1 n q a) volume) +
      (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (fU n u) (arcHi1 n q a) (arcHi n q a) volume) := by
    calc _ = ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
          (intervalIntegral (fU n u) (arcLo1 n q a) (arcHi1 n q a) volume +
            intervalIntegral (fU n u) (arcLo n q a) (arcLo1 n q a) volume +
            intervalIntegral (fU n u) (arcHi1 n q a) (arcHi n q a) volume) :=
        Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a ha => hterm q hq a ha
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hlo : (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      intervalIntegral (fU n u) (arcLo n q a) (arcLo1 n q a) volume) =
      intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume := by
    rw [Finset.sum_eq_single 1]
    · rw [redRange_one, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have hzero : intervalIntegral (fU n u) (arcLo n 1 1) (arcLo1 n 1 1) volume = 0 := by
        rw [arcLo1, max_eq_right (arcLo_one_one_nonneg n hn1 hn),
          intervalIntegral.integral_same]
      rw [hzero, add_zero, arcLo_one_zero n, arcLo1_one_zero n hn1]
    · intro q hq hq1
      refine Finset.sum_eq_zero fun a ha => ?_
      have hq' := Finset.mem_Icc.mp hq
      have ha' := Finset.mem_filter.mp ha
      have haq := (Finset.mem_Icc.mp ha'.1).2
      have hnonneg : 0 ≤ arcLo n q a := by
        by_contra hneg
        exact hq1 ((arcLo_neg_imp n q a hn1 hn hq'.1 haq ha'.2 (lt_of_not_ge hneg)).1)
      rw [arcLo1, max_eq_right hnonneg, intervalIntegral.integral_same]
    · intro h1
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, one_le_Q n hn1⟩) h1
  have hhi : (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      intervalIntegral (fU n u) (arcHi1 n q a) (arcHi n q a) volume) =
      intervalIntegral (fU n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) volume := by
    rw [Finset.sum_eq_single 1]
    · rw [redRange_one, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have hzero : intervalIntegral (fU n u) (arcHi1 n 1 0) (arcHi n 1 0) volume = 0 := by
        rw [arcHi1, min_eq_right (arcHi_one_zero_le_one n hn1 hn),
          intervalIntegral.integral_same]
      rw [hzero, zero_add, arcHi1_one_one n hn1, arcHi_one_one n]
    · intro q hq hq1
      refine Finset.sum_eq_zero fun a ha => ?_
      have hq' := Finset.mem_Icc.mp hq
      have ha' := Finset.mem_filter.mp ha
      have haq := (Finset.mem_Icc.mp ha'.1).2
      have hle : arcHi n q a ≤ 1 := by
        by_contra hgt
        exact hq1 ((arcHi_gt_one_imp n q a hn1 hn hq'.1 haq ha'.2 (lt_of_not_ge hgt)).1)
      rw [arcHi1, min_eq_right hle, intervalIntegral.integral_same]
    · intro h1
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, one_le_Q n hn1⟩) h1
  rw [hsum, majorU_eq_sum n u hn, hlo, hhi]

/-- The unclipped major-arc model differs from the major-arc integral by at most the width of
the two boundary arcs times the squared one-norm of the weight. -/
lemma norm_sum_unclipped_sub_majorU_le (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n)
    (hn : 2 * (Q n) ^ 2 < n) :
    ‖(∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (fU n u) (arcLo n q a) (arcHi n q a) volume) - majorU n u‖ ≤
      2 * (Q n : ℝ) / (n : ℝ) * (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2 := by
  have hQ : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hδ : (0 : ℝ) ≤ (Q n : ℝ) / (n : ℝ) := div_nonneg hQ hn'.le
  have hle1 : -(Q n : ℝ) / (n : ℝ) ≤ 0 := by
    have hneg : -(Q n : ℝ) / (n : ℝ) = -((Q n : ℝ) / (n : ℝ)) := by ring
    rw [hneg]
    linarith
  have h := sum_unclipped_eq n u hn1 hn
  have hdiff : (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (fU n u) (arcLo n q a) (arcHi n q a) volume) - majorU n u =
      intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume +
        intervalIntegral (fU n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) volume := by
    rw [h]
    abel
  have h1 := norm_arc_integral_le n u (-(Q n : ℝ) / (n : ℝ)) 0 hle1
  have h2 := norm_arc_integral_le n u 1 (1 + (Q n : ℝ) / (n : ℝ)) (by linarith)
  have hzero : (0 : ℝ) - -(Q n : ℝ) / (n : ℝ) = (Q n : ℝ) / (n : ℝ) := by ring
  have hone : (1 + (Q n : ℝ) / (n : ℝ)) - 1 = (Q n : ℝ) / (n : ℝ) := by ring
  rw [hzero] at h1
  rw [hone] at h2
  rw [hdiff]
  refine le_trans (norm_add_le _ _) ?_
  calc _ ≤ (Q n : ℝ) / (n : ℝ) * (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2 +
        (Q n : ℝ) / (n : ℝ) * (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2 :=
      (add_le_add h1 h2)
    _ = 2 * (Q n : ℝ) / (n : ℝ) * (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2 := by
      ring

/-- The five statements collected for the frozen statement of the module. -/
lemma main (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    (arcs n ⊆ ⋃ q ∈ Finset.Icc 1 (Q n),
      ⋃ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
        Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) ∧
    (∀ q r a b : ℕ, 1 ≤ q → q ≤ Q n → 1 ≤ r → r ≤ Q n → a ≤ q → b ≤ r → a * r ≠ b * q →
      Disjoint
        (Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))))
        (Set.Icc ((b : ℝ) / (r : ℝ) - (Q n : ℝ) / ((r : ℝ) * (n : ℝ)))
          ((b : ℝ) / (r : ℝ) + (Q n : ℝ) / ((r : ℝ) * (n : ℝ))))) ∧
    (majorU n u = Finset.sum (Finset.Icc 1 (Q n)) (fun q =>
      Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)) (fun a =>
        intervalIntegral (fU n u)
          (max 0 ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ))))
          (min 1 ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) volume))) ∧
    (Finset.sum (Finset.Icc 1 (Q n)) (fun q =>
      Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)) (fun a =>
        intervalIntegral (fU n u)
          ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume)) =
      majorU n u + intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume +
        intervalIntegral (fU n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) volume) ∧
    (∀ c d : ℝ, c ≤ d → ‖intervalIntegral (fU n u) c d volume‖ ≤
      (d - c) * (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2) :=
  ⟨arcs_subset n, fun q r a b hq1 hqQ hr1 hrQ ha hb hne =>
    arcIcc_disjoint_explicit n q r a b hq1 hqQ hr1 hrQ ha hb hne hn,
   majorU_eq_sum_explicit n u hn, sum_unclipped_eq n u hn1 hn,
   fun c d hcd => norm_arc_integral_le n u c d hcd⟩

end Conjectures.Goldbach.MajorArcLocalModel_aux

theorem Conjectures.Goldbach.MajorArcLocalModel :
    ∀ (n : ℕ) (u : ℕ → ℝ), 1 ≤ n → 2 * ((Nat.log 2 (n + 2)) ^ 2) ^ 2 < n →
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
        Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
      let f := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => (S n u t) ^ 2 * E (-(n : ℝ) * t)
      let major := fun (n : ℕ) (u : ℕ → ℝ) =>
        intervalIntegral (fun t => (arcs n).indicator (f n u) t) (0 : ℝ) 1 MeasureTheory.volume
      (arcs n ⊆ ⋃ q ∈ Finset.Icc 1 (Q n),
        ⋃ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
          Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) ∧
      (∀ q r a b : ℕ, 1 ≤ q → q ≤ Q n → 1 ≤ r → r ≤ Q n → a ≤ q → b ≤ r → a * r ≠ b * q →
        Disjoint
          (Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))))
          (Set.Icc ((b : ℝ) / (r : ℝ) - (Q n : ℝ) / ((r : ℝ) * (n : ℝ)))
            ((b : ℝ) / (r : ℝ) + (Q n : ℝ) / ((r : ℝ) * (n : ℝ))))) ∧
      (major n u = Finset.sum (Finset.Icc 1 (Q n)) (fun q =>
        Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          intervalIntegral (f n u)
            (max 0 ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ))))
            (min 1 ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))))
            MeasureTheory.volume))) ∧
      (Finset.sum (Finset.Icc 1 (Q n)) (fun q =>
        Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          intervalIntegral (f n u)
            ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) MeasureTheory.volume)) =
        major n u + intervalIntegral (f n u) (-(Q n : ℝ) / (n : ℝ)) 0 MeasureTheory.volume +
          intervalIntegral (f n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) MeasureTheory.volume) ∧
      (∀ c d : ℝ, c ≤ d → ‖intervalIntegral (f n u) c d MeasureTheory.volume‖ ≤
        (d - c) * (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2) := by
  intro n u hn1 hn
  dsimp only
  exact Conjectures.Goldbach.MajorArcLocalModel_aux.main n u hn1 hn
