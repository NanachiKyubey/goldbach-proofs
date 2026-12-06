import Goldbach.DoubleSieve6ProfilesScore
import Goldbach.DoubleSieve5MeanAuxExponentFibre
import Batteries.Tactic.OpenPrivate

/-! Prime-measure replacement on ordered tuples. The monotone gate counts
each squarefree factorization once and uses the sorted type density directly. -/

namespace Goldbach.DS6

open Finset MeasureTheory DS5Mean
open scoped Classical

noncomputable section

open private rel rel_measurable sum_measurable update_measurable total_update
  window_measurableSet fibreDomain_ordConnected group_sum_monotone_or_antitone
  from Goldbach.DoubleSieve5MeanAuxExponentFibre

def sortedScore (f : RoughType → ℝ) {k : ℕ} (u : Fin k → ℝ) : ℝ :=
  if Monotone u then f (.composite k u) else 0

theorem monotone_measurableSet (k : ℕ) : MeasurableSet {u : Fin k → ℝ | Monotone u} := by
  have he : {u : Fin k → ℝ | Monotone u} =
      ⋂ i : Fin k, ⋂ j : Fin k, {u | i ≤ j → u i ≤ u j} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Monotone]
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i ≤ j
  · simpa [h] using measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [h]

theorem sortedScore_measurable {g : Grid} {f : RoughType → ℝ} (hf : ChamberScore g f) (k : ℕ) :
    Measurable (sortedScore f (k := k)) :=
  Measurable.ite (monotone_measurableSet k) (hf.measurable k) measurable_const

theorem sortedScore_abs_le {f : RoughType → ℝ} {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : Fin k → ℝ, |f (.composite k u)| ≤ B) (u : Fin k → ℝ) :
    |sortedScore f u| ≤ B := by
  unfold sortedScore
  split_ifs
  · exact h u
  · simpa using hB

private theorem monotone_update_ordConnected {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    Set.OrdConnected {u : ℝ | Monotone (Function.update x i u)} := by
  rw [Set.ordConnected_def]
  intro a ha b hb c hc j l hjl
  change Monotone (Function.update x i a) at ha
  change Monotone (Function.update x i b) at hb
  by_cases hj : j = i
  · subst j
    by_cases hl : l = i
    · subst l
      exact le_rfl
    · have h : b ≤ x l := by simpa [Function.update_of_ne hl] using hb hjl
      simpa [Function.update_of_ne hl] using hc.2.trans h
  · by_cases hl : l = i
    · subst l
      have h : x j ≤ a := by simpa [Function.update_of_ne hj] using ha hjl
      simpa [Function.update_of_ne hj] using h.trans hc.1
    · simpa [Function.update_of_ne hj, Function.update_of_ne hl] using ha hjl

/-- Chamber tests, including the sorting restrictions, cut every
one-coordinate fibre into signed intervals. -/
private theorem chamber_fibre_ordConnected {k : ℕ} {g : Grid} {z : ℝ} (hz : 0 < z)
    (x : Fin k → ℝ) (i : Fin k) {D : Set ℝ} (hord : Set.OrdConnected D)
    (hD : ∀ u ∈ D, ∀ j, z ≤ Function.update x i u j) (tag : g.Wall k → Bool) :
    Set.OrdConnected {u ∈ D | g.chamberTag (rel (Function.update x i u)) = tag} := by
  rw [Set.ordConnected_def]
  intro a ha b hb c hc
  have hcD := (Set.ordConnected_def.mp hord ha.1 hb.1) hc
  refine ⟨hcD, ?_⟩
  funext p
  let v (u : ℝ) := (g.denominator : ℝ) * ∑ j ∈ p.val.1, rel (Function.update x i u) j
  have hv := group_sum_monotone_or_antitone hz x i p.val.1 hD
  have htest (u : ℝ) : g.chamberTag (rel (Function.update x i u)) p = decide (v u < (p.val.2 : ℝ)) := rfl
  have he : decide (v a < (p.val.2 : ℝ)) = decide (v b < (p.val.2 : ℝ)) := by
    rw [← htest, ← htest, ha.2, hb.2]
  rw [htest, ← congrFun ha.2 p, htest]
  have hMid {l m r d : ℝ} (hl : l ≤ m) (hr : m ≤ r)
      (h : decide (l < d) = decide (r < d)) : decide (m < d) = decide (l < d) := by
    simp only [decide_eq_decide] at h ⊢
    exact ⟨fun hm => hl.trans_lt hm, fun hh => hr.trans_lt (h.mp hh)⟩
  rcases hv with hm | hm
  · exact hMid (mul_le_mul_of_nonneg_left (hm ha.1 hcD hc.1) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hm hcD hb.1 hc.2) (Nat.cast_nonneg _)) he
  · exact (hMid (mul_le_mul_of_nonneg_left (hm hcD hb.1 hc.2) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hm ha.1 hcD hc.1) (Nat.cast_nonneg _)) he.symm).trans he.symm

private theorem monotone_rel_iff {k : ℕ} {i : Fin k} {x : Fin k → ℝ} {z : ℝ} (hz : 0 < z)
    (hx : ∀ j, z ≤ x j) : Monotone (rel x) ↔ Monotone x := by
  have hsum : 0 < ∑ j, x j := (hz.trans_le (hx i)).trans_le
    (single_le_sum (fun j _ => hz.le.trans (hx j)) (mem_univ i))
  constructor <;> intro h a b hab
  · exact (div_le_div_iff_of_pos_right hsum).mp (h hab)
  · exact (div_le_div_iff_of_pos_right hsum).mpr (h hab)

/-- Replace the prime measure one coordinate at a time, with a uniform
absolute error for any bounded signed chamber score on the sorted slice. -/
theorem ordered_product_replacement {k : ℕ} {g : Grid} {f : RoughType → ℝ}
    (hf : ChamberScore g f) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ u : Fin k → ℝ, |f (.composite k u)| ≤ B)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M ε z a b C : ℝ} (hM : 1 ≤ M) (hμ : μ.real Set.univ ≤ M) (hν : ν.real Set.univ ≤ M)
    (hε : 0 ≤ ε) (hdis : IntervalDiscrepancy μ ν ε) (hz : 0 < z)
    {W : ℝ → ℝ} (hW : Measurable W) (hmono : MonotoneOn W (Set.Ioc a b)) (hC : 0 ≤ C)
    (hcap : ∀ s ∈ Set.Ioc a b, 0 ≤ W s ∧ W s ≤ C) :
    let F := windowIntegrand z a b (sortedScore f (k := k)) W
    |(∫ x, F x ∂Measure.pi (fun _ : Fin k => μ)) - ∫ x, F x ∂Measure.pi (fun _ : Fin k => ν)| ≤
      (k : ℝ) * M ^ k * ((Fintype.card (g.Wall k → Bool) : ℝ) * B * C * ε) := by
  dsimp only
  let T := g.Wall k → Bool
  let N := Fintype.card T
  let F := windowIntegrand z a b (sortedScore f (k := k)) W
  refine product_replacement hM hμ hν (by positivity : 0 ≤ (N : ℝ) * B * C * ε)
    (windowIntegrand_measurable z a b (sortedScore_measurable hf k) hW)
    (windowIntegrand_bound hB hC (sortedScore_abs_le hB hF) hcap) ?_
  intro i x
  let U := (Function.update x i : ℝ → Fin k → ℝ)
  let S (u : ℝ) := ∑ j, U u j
  let D : Set ℝ := {u | ((∀ j, z ≤ U u j) ∧ S u ∈ Set.Ioc a b) ∧ Monotone (U u)}
  let tag (u : ℝ) : T := g.chamberTag (rel (U u))
  let cell (t : T) : Set ℝ := {u ∈ D | tag u = t}
  let G (u : ℝ) := W (S u)
  let coeff (t : T) : ℝ := if h : (cell t).Nonempty then f (.composite k (rel (U h.some))) else 0
  have hD : MeasurableSet D :=
    ((window_measurableSet z a b).inter (monotone_measurableSet k)).preimage (update_measurable x i)
  have htag : Measurable tag := (g.chamberTag_measurable k).comp (rel_measurable.comp (update_measurable x i))
  have hcell (t : T) : MeasurableSet (cell t) := hD.inter (htag (measurableSet_singleton t))
  have hOrdD : Set.OrdConnected D :=
    (fibreDomain_ordConnected x i z a b).inter (monotone_update_ordConnected x i)
  have hord (t : T) : Set.OrdConnected (cell t) :=
    chamber_fibre_ordConnected hz x i hOrdD (fun _ hu j => hu.1.1 j) t
  have hG : Measurable G := hW.comp (sum_measurable.comp (update_measurable x i))
  have hGm (t : T) : MonotoneOn G (cell t) := by
    intro u hu v hv huv
    apply hmono hu.1.1.2 hv.1.1.2
    change (∑ j, Function.update x i u j) ≤ ∑ j, Function.update x i v j
    rw [total_update, total_update]
    exact add_le_add_right huv _
  have hGcap (t : T) (u : ℝ) (hu : u ∈ cell t) : 0 ≤ G u ∧ G u ≤ C := hcap _ hu.1.1.2
  have hc_eq (t : T) (u : ℝ) (hu : u ∈ cell t) : coeff t = f (.composite k (rel (U u))) := by
    have h : (cell t).Nonempty := ⟨u, hu⟩
    dsimp only [coeff]
    rw [dif_pos h]
    exact hf (h.some_mem.2.trans hu.2.symm)
  have hc_cap (t : T) : |coeff t| ≤ B := by
    by_cases h : (cell t).Nonempty
    · rw [hc_eq t h.some h.some_mem]
      exact hF _
    · simpa only [coeff, dif_neg h, abs_zero] using hB
  have hdecomp (u : ℝ) : F (U u) = ∑ t : T, coeff t * (cell t).indicator G u := by
    by_cases hu : u ∈ D
    · rw [Finset.sum_eq_single (tag u), Set.indicator_of_mem (show u ∈ cell (tag u) from ⟨hu, rfl⟩),
        hc_eq _ u ⟨hu, rfl⟩]
      · have hMono := (monotone_rel_iff (i := i) hz hu.1.1).mpr hu.2
        simp [F, windowIntegrand, show (∀ j, z ≤ U u j) ∧ S u ∈ Set.Ioc a b from hu.1,
          sortedScore, hMono, G, S, mul_comm]
      · intro t _ ht
        rw [Set.indicator_of_notMem (show u ∉ cell t from fun h => ht h.2.symm), mul_zero]
      · simp
    · have hnot (t : T) : u ∉ cell t := fun h => hu h.1
      have hF₀ : F (U u) = 0 := by
        by_cases hwin : (∀ j, z ≤ U u j) ∧ S u ∈ Set.Ioc a b
        · have hAnti : ¬ Monotone (rel (U u)) := fun h =>
            hu ⟨hwin, (monotone_rel_iff (i := i) hz hwin.1).mp h⟩
          simp [F, windowIntegrand, sortedScore, hwin, hAnti, S]
        · exact if_neg hwin
      simp only [hF₀, Set.indicator_of_notMem (hnot _), mul_zero, sum_const_zero]
  have hintegral (ω : Measure ℝ) [IsFiniteMeasure ω] :
      (∫ u, F (U u) ∂ω) = ∑ t : T, coeff t * ∫ u in cell t, G u ∂ω := by
    simp_rw [hdecomp]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, integral_indicator (hcell _)]
    · intro t _
      apply Integrable.const_mul _ _
      rw [integrable_indicator_iff (hcell t)]
      apply Measure.integrableOn_of_bounded (M := C) (measure_ne_top _ _) hG.aestronglyMeasurable
      exact (ae_restrict_iff' (hcell t)).mpr (.of_forall fun u hu => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hGcap t u hu).1]
        exact (hGcap t u hu).2)
  rw [hintegral μ, hintegral ν, ← sum_sub_distrib]
  have ht (t : T) :
      |coeff t * (∫ u in cell t, G u ∂μ) - coeff t * ∫ u in cell t, G u ∂ν| ≤ B * C * ε := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul (hc_cap t)
      (monotone_interval_replacement hdis (hcell t) (hord t) hG (hGm t) hC (hGcap t))
      (abs_nonneg _) hB).trans_eq (by ring)
  calc
    _ ≤ ∑ t : T, |coeff t * (∫ u in cell t, G u ∂μ) - coeff t * ∫ u in cell t, G u ∂ν| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : T, B * C * ε := sum_le_sum fun t _ => ht t
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

end

end Goldbach.DS6
