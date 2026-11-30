import Mathlib
import Conjectures.Cuts.Task683c4164bdae18eeca65d66e
import Conjectures.Goldbach.PacketExponentialMoment


section

open Polynomial Set Function

namespace GoldbachResonantMajorArc

open Conjectures.Goldbach.PacketExponentialMoment_aux

private noncomputable def doublePolynomial : ℝ[X] := C 2 * X ^ 2 - 1

private noncomputable def packetPolynomial : ℕ → ℝ[X]
  | 0 => 0
  | k + 1 => X + (packetPolynomial k).comp doublePolynomial

private theorem doublePolynomial_degree : doublePolynomial.natDegree ≤ 2 := by
  unfold doublePolynomial
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_mul_le).trans (by simp [natDegree_pow])
  · simp

private theorem packetPolynomial_degree (k : ℕ) :
    (packetPolynomial k).natDegree ≤ 2 ^ k := by
  induction k with
  | zero => simp [packetPolynomial]
  | succ k ih =>
    rw [packetPolynomial, pow_succ]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp only [natDegree_X]
      exact Nat.le_trans (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ) ^ k))
        (by omega)
    · exact natDegree_comp_le.trans
        (Nat.mul_le_mul ih doublePolynomial_degree)

private theorem eval_doublePolynomial_cos (t : ℝ) :
    doublePolynomial.eval (g0 t) = g0 (2 * t) := by
  unfold doublePolynomial g0
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  rw [show 2 * Real.pi * (2 * t) = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul]

private theorem eval_packetPolynomial_cos (k : ℕ) (t : ℝ) :
    (packetPolynomial k).eval (g0 t) = orb g0 k t := by
  induction k generalizing t with
  | zero => simp [packetPolynomial, orb]
  | succ k ih =>
    rw [packetPolynomial, eval_add, eval_X, eval_comp, eval_doublePolynomial_cos, ih, orb]

private theorem orb_cos_zero (k : ℕ) : orb g0 k 0 = k := by
  induction k with
  | zero => simp [orb]
  | succ k ih => simp [orb, g0, ih, add_comm]

private noncomputable def packetBoundaryPolynomial (k : ℕ) : ℝ[X] :=
  (packetPolynomial k).comp doublePolynomial - C ((k : ℝ) / 2)

private theorem packetBoundaryPolynomial_eval (k : ℕ) (t : ℝ) :
    (packetBoundaryPolynomial k).eval (g0 t) = orb g0 k (2 * t) - (k : ℝ) / 2 := by
  unfold packetBoundaryPolynomial
  rw [eval_sub, eval_C, eval_comp, eval_doublePolynomial_cos, eval_packetPolynomial_cos]

private theorem packetBoundaryPolynomial_ne_zero {k : ℕ} (hk : 0 < k) :
    packetBoundaryPolynomial k ≠ 0 := by
  intro h
  have he := packetBoundaryPolynomial_eval k 0
  rw [h, eval_zero, mul_zero, orb_cos_zero] at he
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  linarith

private theorem packetBoundaryPolynomial_degree (k : ℕ) :
    (packetBoundaryPolynomial k).natDegree ≤ 2 ^ (k + 1) := by
  unfold packetBoundaryPolynomial
  rw [pow_succ]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_comp_le.trans
      (Nat.mul_le_mul (packetPolynomial_degree k) doublePolynomial_degree)
  · simp

private theorem g0_injOn_half : InjOn g0 (Icc (0 : ℝ) (1 / 2)) := by
  intro s hs t ht h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
      2 * Real.pi * u ∈ Icc (0 : ℝ) Real.pi := by
    constructor
    · exact mul_nonneg (by positivity) hu.1
    · calc
        _ ≤ 2 * Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hu.2 (by positivity)
        _ = _ := by ring
  have he := Real.injOn_cos (hmem s hs) (hmem t ht) h
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) he

private theorem g0_reflect (t : ℝ) : g0 (1 - t) = g0 t := by
  rw [show 1 - t = -t + 1 by ring, g0_period]
  unfold g0
  rw [mul_neg, Real.cos_neg]

/-- On one period at most twice the largest frequency can lie on the
resonance boundary. This controls the grid cells crossing that boundary. -/
theorem ncard_resonance_boundary_le {k : ℕ} (hk : 0 < k) :
    let D := {t : ℝ | t ∈ Icc 0 1 ∧ orb g0 k (2 * t) = (k : ℝ) / 2}
    D.Finite ∧ D.ncard ≤ 2 * 2 ^ (k + 1) := by
  let A : Set ℝ := {t | t ∈ Icc (0 : ℝ) (1 / 2) ∧ orb g0 k (2 * t) = (k : ℝ) / 2}
  let B : Set ℝ := {t | t ∈ Icc (1 / 2 : ℝ) 1 ∧ orb g0 k (2 * t) = (k : ℝ) / 2}
  let P := packetBoundaryPolynomial k
  have hP : P ≠ 0 := packetBoundaryPolynomial_ne_zero hk
  have hR : (P.rootSet ℝ).Finite := P.rootSet_finite ℝ
  have hroot (t : ℝ) (ht : orb g0 k (2 * t) = (k : ℝ) / 2) :
      g0 t ∈ P.rootSet ℝ := by
    rw [Polynomial.mem_rootSet_of_ne hP]
    change (packetBoundaryPolynomial k).eval (g0 t) = 0
    rw [packetBoundaryPolynomial_eval, ht, sub_self]
  have hAi : InjOn g0 A := g0_injOn_half.mono (fun _ ht => ht.1)
  have hAm : MapsTo g0 A (P.rootSet ℝ) := fun t ht => hroot t ht.2
  have hBi : InjOn (fun t => g0 (1 - t)) B := by
    intro s hs t ht he
    have hmem (v : ℝ) (hv : v ∈ B) : 1 - v ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith [hv.1.2], by linarith [hv.1.1]⟩
    linarith [g0_injOn_half (hmem s hs) (hmem t ht) he]
  have hBm : MapsTo (fun t => g0 (1 - t)) B (P.rootSet ℝ) := by
    intro t ht
    change g0 (1 - t) ∈ P.rootSet ℝ
    rw [g0_reflect]
    exact hroot t ht.2
  have hA := ncard_le_ncard_of_injOn g0 hAm hAi hR
  have hB := ncard_le_ncard_of_injOn (fun t => g0 (1 - t)) hBm hBi hR
  have hAB : {t : ℝ | t ∈ Icc 0 1 ∧ orb g0 k (2 * t) = (k : ℝ) / 2} = A ∪ B := by
    ext t
    constructor
    · intro ht
      rcases le_total t (1 / 2) with hl | hu
      · exact Or.inl ⟨⟨ht.1.1, hl⟩, ht.2⟩
      · exact Or.inr ⟨⟨hu, ht.1.2⟩, ht.2⟩
    · rintro (ht | ht)
      · exact ⟨⟨ht.1.1, ht.1.2.trans (by norm_num)⟩, ht.2⟩
      · exact ⟨⟨(show (0 : ℝ) ≤ 1 / 2 by norm_num).trans ht.1.1, ht.1.2⟩, ht.2⟩
  dsimp only
  rw [hAB]
  have hd := (Polynomial.ncard_rootSet_le P ℝ).trans (packetBoundaryPolynomial_degree k)
  exact ⟨(Finite.of_injOn hAm hAi hR).union (Finite.of_injOn hBm hBi hR),
    (ncard_union_le A B).trans (by omega)⟩

end GoldbachResonantMajorArc

end

section

open Set
open scoped BigOperators

namespace GoldbachResonantMajorArc

open Conjectures.Goldbach.PacketExponentialMoment_aux

private noncomputable def cellCenter (q a : ℕ) : ℝ := (a : ℝ) / (q : ℝ)

private noncomputable def cellWidth (n U q : ℕ) : ℝ :=
  (U : ℝ) / ((q : ℝ) * (n : ℝ))

noncomputable def meshArcs (n U : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ a.Coprime q ∧
    |t - cellCenter q a| ≤ cellWidth n U q}

noncomputable def meshArcEndpoints (n U : ℕ) : Finset ℝ := by
  classical
  exact ((Finset.Icc 1 U).product (Finset.range (U+1))).biUnion
    (fun p => {cellCenter p.1 p.2 - cellWidth n U p.1,
      cellCenter p.1 p.2 + cellWidth n U p.1})

theorem card_meshArcEndpoints_le (n U : ℕ) :
    (meshArcEndpoints n U).card ≤ 2 * U * (U + 1) := by
  classical
  unfold meshArcEndpoints
  calc
    _ ≤ ∑ p ∈ (Finset.Icc 1 U).product (Finset.range (U+1)),
        ({cellCenter p.1 p.2 - cellWidth n U p.1,
          cellCenter p.1 p.2 + cellWidth n U p.1} : Finset ℝ).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ (Finset.Icc 1 U).product (Finset.range (U+1)), (2 : ℕ) :=
      Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change ((Finset.Icc 1 U).product (Finset.range (U + 1))).card * 2 =
        2 * U * (U + 1)
      have hcard : ((Finset.Icc 1 U).product (Finset.range (U + 1))).card =
          (Finset.Icc 1 U).card * (Finset.range (U + 1)).card :=
        Finset.card_product (Finset.Icc 1 U) (Finset.range (U + 1))
      rw [hcard, Finset.card_range, Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      ring

theorem meshArc_membership_stable {n U : ℕ} {c δ s t : ℝ}
    (hs : |s - c| ≤ δ) (ht : |t - c| ≤ δ)
    (havoid : ∀ z ∈ meshArcEndpoints n U, δ < |z - c|) :
    s ∈ meshArcs n U ↔ t ∈ meshArcs n U := by
  classical
  have hOne (x y : ℝ) (hx : |x - c| ≤ δ) (hy : |y - c| ≤ δ)
      (hm : x ∈ meshArcs n U) : y ∈ meshArcs n U := by
    obtain ⟨q, a, hq, hU, ha, hh, hw⟩ := hm
    let l := cellCenter q a - cellWidth n U q
    let r := cellCenter q a + cellWidth n U q
    have hp : (q, a) ∈ (Finset.Icc 1 U).product (Finset.range (U+1)) :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq, hU⟩, Finset.mem_range.mpr (by omega)⟩
    have hLeft : l ∈ meshArcEndpoints n U :=
      Finset.mem_biUnion.mpr ⟨(q,a), hp, by simp [l]⟩
    have hRight : r ∈ meshArcEndpoints n U :=
      Finset.mem_biUnion.mpr ⟨(q,a), hp, by simp [r]⟩
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    have hw' := abs_le.mp hw
    have hl : l ≤ y := by
      by_contra! h
      have hbad : |l-c| ≤ δ := abs_le.mpr ⟨by linarith, by dsimp [l]; linarith⟩
      exact not_lt_of_ge hbad (havoid l hLeft)
    have hr : y ≤ r := by
      by_contra! h
      have hbad : |r-c| ≤ δ := abs_le.mpr ⟨by dsimp [r]; linarith, by linarith⟩
      exact not_lt_of_ge hbad (havoid r hRight)
    exact ⟨q, a, hq, hU, ha, hh, abs_le.mpr ⟨by dsimp [l] at hl; linarith,
      by dsimp [r] at hr; linarith⟩⟩
  exact ⟨hOne s t hs ht, hOne t s ht hs⟩

noncomputable def resonanceEndpoints (k : ℕ) : Finset ℝ :=
  if hk : 0 < k then
    (ncard_resonance_boundary_le hk).1.toFinset
  else ∅

theorem card_resonanceEndpoints_le (k : ℕ) :
    (resonanceEndpoints k).card ≤ 2 * 2 ^ (k + 1) := by
  unfold resonanceEndpoints
  split
  · rename_i hk
    have h := ncard_resonance_boundary_le hk
    rw [← Set.ncard_eq_toFinset_card _ h.1]
    exact h.2
  · simp

theorem packetLevel_stable {k : ℕ} (hk : 0 < k) {c δ s t : ℝ}
    (hs_unit : s ∈ Icc 0 1) (ht_unit : t ∈ Icc 0 1)
    (hs : |s - c| ≤ δ) (ht : |t - c| ≤ δ)
    (havoid : ∀ z ∈ resonanceEndpoints k, δ < |z - c|)
    (hlevel : (k : ℝ) / 2 < orb g0 k (2 * s)) :
    (k : ℝ) / 2 < orb g0 k (2 * t) := by
  by_contra! hn
  let f : ℝ → ℝ := fun x => orb g0 k (2 * x)
  have hf : Continuous f := (orb_cont (by unfold g0; fun_prop) k).comp (by fun_prop)
  have hlim : (k : ℝ) / 2 ∈ uIcc (f s) (f t) :=
    mem_uIcc_of_ge hn hlevel.le
  obtain ⟨z, hz, hze⟩ := intermediate_value_uIcc hf.continuousOn hlim
  have hsubset (a b : ℝ) {u v : ℝ} (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) :
      uIcc a b ⊆ Icc u v := by
    change Icc (min a b) (max a b) ⊆ Icc u v
    exact Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
  have hunit : z ∈ Icc (0 : ℝ) 1 := hsubset s t hs_unit ht_unit hz
  have hmesh (v : ℝ) (hv : |v-c| ≤ δ) : v ∈ Icc (c-δ) (c+δ) :=
    ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
  have hzmesh := hsubset s t (hmesh s hs) (hmesh t ht) hz
  have hzR : z ∈ resonanceEndpoints k := by
    unfold resonanceEndpoints
    rw [dite_eq_left hk]
    exact (Set.Finite.mem_toFinset _).mpr ⟨hunit, hze⟩
  exact (not_lt_of_ge (abs_le.mpr ⟨by linarith [hzmesh.1], by linarith [hzmesh.2]⟩))
    (havoid z hzR)

def lateLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def lateArcCap (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

noncomputable def lateMask (n : ℕ) : Set ℝ :=
  {t | (lateLength n : ℝ) / 2 < orb g0 (lateLength n) (2 * t)} \
    (meshArcs n (lateArcCap n) ∪ meshArcs n ((lateArcCap n)^2))

noncomputable def lateMaskEndpoints (n : ℕ) : Finset ℝ := by
  classical
  exact {0, 1} ∪ (resonanceEndpoints (lateLength n) ∪
    (meshArcEndpoints n (lateArcCap n) ∪ meshArcEndpoints n ((lateArcCap n)^2)))

theorem card_lateMaskEndpoints_le (n : ℕ) :
    (lateMaskEndpoints n).card ≤ 2 + 2 * 2 ^ (lateLength n + 1) +
      2 * lateArcCap n * (lateArcCap n + 1) +
      2 * (lateArcCap n)^2 * ((lateArcCap n)^2 + 1) := by
  classical
  unfold lateMaskEndpoints
  have h0 : ({0,1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  have hR := card_resonanceEndpoints_le (lateLength n)
  have ha := card_meshArcEndpoints_le n (lateArcCap n)
  have hb := card_meshArcEndpoints_le n ((lateArcCap n)^2)
  have h := (Finset.card_union_le _ _).trans
    (Nat.add_le_add h0 ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hR ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)))))
  omega

theorem measurable_meshArcs (n U : ℕ) : MeasurableSet (meshArcs n U) := by
  have h : meshArcs n U = ⋃ q : ℕ, ⋃ a : ℕ,
      if 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ a.Coprime q then
        {t : ℝ | |t - cellCenter q a| ≤ cellWidth n U q} else ∅ := by
    ext t
    simp only [meshArcs, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨q, a, hq, hU, ha, hcop, ht⟩
      exact ⟨q, a, by rw [ite_eq_left ⟨hq,hU,ha,hcop⟩]; exact ht⟩
    · rintro ⟨q,a,hm⟩
      split at hm
      · rename_i hq
        exact ⟨q, a, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, hm⟩
      · exact False.elim hm
  rw [h]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  split
  · exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
  · exact MeasurableSet.empty

theorem measurable_lateMask (n : ℕ) : MeasurableSet (lateMask n) := by
  have hf : Continuous (fun t : ℝ => orb g0 (lateLength n) (2 * t)) :=
    (orb_cont (by unfold g0; fun_prop) _).comp (by fun_prop)
  exact (isOpen_lt continuous_const hf).measurableSet.diff
    ((measurable_meshArcs n _).union (measurable_meshArcs n _))

theorem lateMask_stable {n : ℕ} {c δ s t : ℝ}
    (hc : c ∈ Icc 0 1) (hs : |s - c| ≤ δ) (ht : |t - c| ≤ δ)
    (havoid : ∀ z ∈ lateMaskEndpoints n, δ < |z - c|)
    (hlevel : s ∈ lateMask n) : t ∈ lateMask n := by
  classical
  have hAvoid0 := havoid 0 (by simp [lateMaskEndpoints])
  have hAvoid1 := havoid 1 (by simp [lateMaskEndpoints])
  have hunit (v : ℝ) (h : |v - c| ≤ δ) : v ∈ Icc 0 1 := by
    have hc₀ := hc.1
    have hc₁ := hc.2
    rw [zero_sub, abs_neg, abs_of_nonneg hc₀] at hAvoid0
    rw [abs_of_nonneg (sub_nonneg.mpr hc₁)] at hAvoid1
    have hh := abs_le.mp h
    exact ⟨by linarith, by linarith⟩
  have hlen : 0 < lateLength n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine ⟨packetLevel_stable hlen (hunit s hs) (hunit t ht) hs ht ?_ hlevel.1, ?_⟩
  · intro z hz
    exact havoid z (by simp [lateMaskEndpoints, hz])
  · rintro (h | h)
    · have hmove := (meshArc_membership_stable hs ht
        (fun z hz => havoid z (by simp [lateMaskEndpoints, hz]))).mpr h
      exact hlevel.2 (Or.inl hmove)
    · have hmove := (meshArc_membership_stable hs ht
        (fun z hz => havoid z (by simp [lateMaskEndpoints, hz]))).mpr h
      exact hlevel.2 (Or.inr hmove)

end GoldbachResonantMajorArc

end

section

open MeasureTheory Set Function
open scoped BigOperators

namespace GoldbachResonantMajorArc

private theorem mesh_near_card_le {M : ℕ} (hM : 0 < M) (z : ℝ) :
    ((Finset.range M).filter (fun b : ℕ => |z - (b : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ))).card ≤ 3 := by
  let a : ℤ := ⌊z * (M : ℝ)⌋
  let D := (Finset.range M).filter (fun b : ℕ => |z - (b : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ))
  let T := Finset.Icc (a - 1) (a + 1)
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmap : ∀ b ∈ D, (b : ℤ) ∈ T := by
    intro b hb
    have h := (Finset.mem_filter.mp hb).2
    have he : |z * (M : ℝ) - b| ≤ 1 := by
      calc
        _ = |(z - b / (M : ℝ)) * (M : ℝ)| := by
          rw [sub_mul, div_mul_cancel₀ _ hm.ne']
        _ = |z - b / (M : ℝ)| * (M : ℝ) := by rw [abs_mul, abs_of_pos hm]
        _ ≤ 1 := (le_div_iff₀ hm).mp h
    have hlo := (abs_le.mp he).1
    have hhi := (abs_le.mp he).2
    have h₁ : a ≤ (b : ℤ) + 1 := by
      have hh : (a : ℝ) ≤ (b : ℝ) + 1 := by linarith [Int.floor_le (z * (M : ℝ))]
      exact_mod_cast hh
    have h₂ : (b : ℤ) < a + 2 := by
      have hf := Int.lt_floor_add_one (z * (M : ℝ))
      exact_mod_cast (show (b : ℝ) < (a : ℝ) + 2 by dsimp [a]; linarith)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h := Finset.card_le_card_of_injOn (fun b : ℕ => (b : ℤ)) hmap
    (fun _ _ _ _ he => Int.ofNat_inj.mp he)
  refine h.trans ?_
  simp [T, Int.card_Icc]
  omega

/-- A single endpoint spoils at most three mesh cells. The remaining
nodes count with one full cell wherever the prescribed integral is large. -/
theorem reverse_mesh_bound {M : ℕ} (hM : 0 < M)
    (F : Finset ℕ) (hF : F ⊆ Finset.range M) (S : Finset ℝ)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc (0 : ℝ) 1))
    (hfn : ∀ t, 0 ≤ f t) {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ b ∈ F, (∀ z ∈ S, 1 / (M : ℝ) < |z - b / (M : ℝ)|) →
      ∀ t ∈ Ioc ((b : ℝ) / M) ((b + 1 : ℕ) / (M : ℝ)), c ≤ f t) :
    c * ((F.card : ℝ) / (M : ℝ)) ≤ (∫ t in (0 : ℝ)..1, f t) +
      c * ((3 * (S.card : ℝ)) / (M : ℝ)) := by
  classical
  let x (b : ℕ) : ℝ := b / (M : ℝ)
  let I (b : ℕ) := Ioc (x b) (x (b + 1))
  let W := Ioc (0 : ℝ) 1
  let bad := S.biUnion (fun z => (Finset.range M).filter
    (fun b => |z - x b| ≤ 1 / (M : ℝ)))
  let good := F \ bad
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbad : bad.card ≤ 3 * S.card := by
    calc
      _ ≤ ∑ z ∈ S, ((Finset.range M).filter
          (fun b => |z - x b| ≤ 1 / (M : ℝ))).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, 3 := Finset.sum_le_sum (fun z _ => mesh_near_card_le hM z)
      _ = _ := by simp [Nat.mul_comm]
  have hgoodF : good ⊆ F := Finset.sdiff_subset
  have hcard : F.card ≤ good.card + bad.card := by
    have hv : F = good ∪ (F ∩ bad) := by
      ext b
      simp only [good, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    calc
      _ = (good ∪ (F ∩ bad)).card := congrArg Finset.card hv
      _ ≤ _ := (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _)
  have hsub (b : ℕ) (hb : b ∈ good) : I b ⊆ W := by
    intro t ht
    have hbr := Finset.mem_range.mp (hF (hgoodF hb))
    have hu : (b + 1 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hbr
    exact ⟨lt_of_le_of_lt (by dsimp [x]; positivity) ht.1,
      ht.2.trans ((div_le_one hm).mpr (by simpa using hu))⟩
  have hdisj : (↑good : Set ℕ).Pairwise (Disjoint on I) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro t ht hu
    rcases lt_or_gt_of_ne hij with h | h
    · have hh : x (i + 1) ≤ x j := div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt h) hm.le
      exact (not_lt_of_ge (ht.2.trans hh)) hu.1
    · have hh : x (j + 1) ≤ x i := div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt h) hm.le
      exact (not_lt_of_ge (hu.2.trans hh)) ht.1
  have hpoint (b : ℕ) (hb : b ∈ good) : c / (M : ℝ) ≤ ∫ t in I b, f t := by
    have hnot : b ∉ bad := (Finset.mem_sdiff.mp hb).2
    have hsep (z : ℝ) (hz : z ∈ S) : 1 / (M : ℝ) < |z - x b| := by
      by_contra! hn
      exact hnot (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hF (hgoodF hb), hn⟩⟩)
    have hineq := setIntegral_mono_on
      (continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self :
        IntegrableOn (fun _ : ℝ => c) (I b))
      (hf.mono_set (hsub b hb)) measurableSet_Ioc (hgood b (hgoodF hb) hsep)
    have hdiff : x (b + 1) - x b = 1 / (M : ℝ) := by
      dsimp only [x]
      rw [← sub_div]
      push_cast
      ring
    have hEnd : x b ≤ x (b + 1) := by
      apply sub_nonneg.mp
      rw [hdiff]
      positivity
    simpa [I, setIntegral_const, Real.volume_real_Ioc_of_le hEnd, hdiff, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hineq
  have htotal : c * ((good.card : ℝ) / (M : ℝ)) ≤ ∫ t in (0 : ℝ)..1, f t := by
    calc
      _ = ∑ b ∈ good, c / (M : ℝ) := by simp [nsmul_eq_mul]; ring
      _ ≤ ∑ b ∈ good, ∫ t in I b, f t := Finset.sum_le_sum hpoint
      _ = ∫ t in ⋃ b ∈ good, I b, f t :=
        (integral_biUnion_finset good (fun _ _ => measurableSet_Ioc) hdisj
          (fun b hb => hf.mono_set (hsub b hb))).symm
      _ ≤ _ := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_set hf (Filter.Eventually.of_forall hfn)
          (Filter.Eventually.of_forall (show (⋃ b ∈ good, I b) ⊆ W from by
            simp only [iUnion_subset_iff]
            exact hsub))
  have htotCard : (F.card : ℝ) ≤ (good.card : ℝ) + 3 * (S.card : ℝ) := by
    exact_mod_cast hcard.trans (Nat.add_le_add_left hbad _)
  calc
    _ ≤ c * (((good.card : ℝ) + 3 * (S.card : ℝ)) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htotCard hm.le) hc
    _ = c * ((good.card : ℝ) / M) + c * ((3 * (S.card : ℝ)) / M) := by ring
    _ ≤ _ := add_le_add_left htotal _

end GoldbachResonantMajorArc

end

section

/- The prime-spectrum mesh bound is adapted from the verified Goldbach module
Conjectures.Cuts.Taskf16657ba8cc07cb0808b5c37. -/


open Finset MeasureTheory
open scoped Topology

namespace GoldbachResonantMajorArc.LateSpectrum

noncomputable section

private def weight (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0
private def high (n k : ℕ) : ℝ := weight k - (if k^3 ≤ n then weight k else 0)
def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
def value (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (high n k : ℂ)*phase (2*Real.pi*((k : ℝ)*t))

private theorem weight_pos (k : ℕ) : 0 ≤ weight k := by
  unfold weight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

private theorem high_le_weight (n k : ℕ) : 0 ≤ high n k ∧ high n k ≤ weight k := by
  unfold high
  split_ifs <;> simp [weight_pos]

private theorem weight_sum_eq_theta (n : ℕ) :
    (∑ k ∈ range (n+1), weight k) = Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_Icc]; simp only [Nat.floor_natCast]
  rw [Finset.sum_filter, ←Nat.range_succ_eq_Icc_zero]; rfl

private theorem theta_le_twice (n : ℕ) : Chebyshev.theta n ≤ 2 * (n : ℝ) := by
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
    (mul_le_mul_of_nonneg_right hlog (by positivity))

theorem value_norm_le_twice (n : ℕ) (t : ℝ) : ‖value n t‖ ≤ 2 * (n : ℝ) := by
  unfold value
  calc
    _ ≤ ∑ k ∈ range (n+1), ‖(high n k : ℂ) * phase (2 * Real.pi * ((k : ℝ) * t))‖ :=
      norm_sum_le ..
    _ ≤ ∑ k ∈ range (n+1), weight k := by
      apply sum_le_sum
      intro k _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (high_le_weight n k).1]
      have h : ‖phase (2 * Real.pi * ((k : ℝ) * t))‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      rw [h, mul_one]
      exact (high_le_weight n k).2
    _ = Chebyshev.theta n := weight_sum_eq_theta n
    _ ≤ _ := theta_le_twice n

private theorem phase_distance (x z : ℝ) : ‖phase x - phase z‖ ≤ |x-z| := by
  have h : phase x - phase z = (phase (x-z)-1)*phase z := by
    rw [sub_mul, one_mul]
    unfold phase
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
  rw [h, norm_mul, show ‖phase z‖ = 1 from Complex.norm_exp_ofReal_mul_I z, mul_one]
  simpa only [phase, mul_comm, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-z)

theorem nearby {n : ℕ} {x z : ℝ}
    (h : |x-z| ≤ 1/(((n+1)^2 : ℕ) : ℝ)) : ‖value n x - value n z‖ ≤ 16 := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have small : ((n : ℝ)+1)^2 * |x-z| ≤ 1 := by
    push_cast at h
    have hh := (le_div_iff₀ (sq_pos_of_pos hn)).mp h
    linarith
  have wt := weight_sum_eq_theta n
  have hw := theta_le_twice n
  unfold value
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range (n+1), ‖(high n k : ℂ)*phase (2*Real.pi*((k:ℝ)*x)) -
        (high n k : ℂ)*phase (2*Real.pi*((k:ℝ)*z))‖ := norm_sum_le .. 
    _ ≤ ∑ k ∈ range (n+1), weight k * (2*Real.pi*(n:ℝ)*|x-z|) := by
      apply sum_le_sum
      intro k hk
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (high_le_weight n k).1]
      apply mul_le_mul (high_le_weight n k).2 _ (norm_nonneg _) (weight_pos k)
      apply (phase_distance _ _).trans
      rw [show 2*Real.pi*((k:ℝ)*x) - 2*Real.pi*((k:ℝ)*z) = (2*Real.pi*(k:ℝ))*(x-z) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(k:ℝ))]
      gcongr
      exact_mod_cast (show k ≤ n from Nat.le_of_lt_succ (mem_range.mp hk))
    _ = Chebyshev.theta n * (2*Real.pi*(n:ℝ)*|x-z|) := by rw [← sum_mul, wt]
    _ ≤ (2*(n:ℝ)) * (2*4*(n:ℝ)*|x-z|) := by gcongr; exact Real.pi_le_four
    _ ≤ 16 := by
      have hsq : (n:ℝ)^2 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      nlinarith only [(mul_le_mul_of_nonneg_right hsq (abs_nonneg (x-z))).trans small]

end

end GoldbachResonantMajorArc.LateSpectrum

end

section

open Set MeasureTheory
open scoped BigOperators

namespace GoldbachResonantMajorArc

open LateSpectrum

def lateMeshSize (n : ℕ) : ℕ := (n + 1) ^ 2

noncomputable def lateMeshPoint (n i : ℕ) : ℝ := (i : ℝ) / (lateMeshSize n : ℝ)

noncomputable def lateMeshNodes (n : ℕ) (τ : ℝ) : Set ℕ :=
  {i | i < lateMeshSize n ∧
    (∃ t ∈ lateMask n, |t - lateMeshPoint n i| ≤ 1 / (lateMeshSize n : ℝ)) ∧
    τ / 4 < ‖value n (lateMeshPoint n i)‖ ^ 2 ∧
    ‖value n (lateMeshPoint n i)‖ ^ 2 ≤ 4 * τ}

private theorem broad_of_nearby {a b τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 1048576 ≤ τ)
    (hab : |a - b| ≤ 16) (hl : τ / 4 < a ^ 2) (hu : a ^ 2 ≤ 4 * τ) :
    τ / 5 < b ^ 2 ∧ b ^ 2 ≤ 5 * τ := by
  let s := Real.sqrt τ
  have hs : 1024 ≤ s := by
    dsimp only [s]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  have hss : s ^ 2 = τ := Real.sq_sqrt (by linarith)
  have h₁ : s / 2 < a := by
    apply (sq_lt_sq₀ (by linarith) ha).mp
    rw [div_pow, hss]
    norm_num
    exact hl
  have h₂ : a ≤ 2 * s := by
    apply (sq_le_sq₀ ha (by linarith)).mp
    rw [mul_pow, hss]
    norm_num
    exact hu
  obtain ⟨hleft, hright⟩ := abs_le.mp hab
  have h₃ : (9 / 20 : ℝ) * s ≤ b := by linarith
  have h₄ : b ≤ (41 / 20 : ℝ) * s := by linarith
  have hLow := pow_le_pow_left₀ (by positivity : 0 ≤ (9 / 20 : ℝ) * s) h₃ 2
  have hUpper := pow_le_pow_left₀ hb h₄ 2
  rw [mul_pow, hss] at hLow hUpper
  constructor <;> nlinarith only [hLow, hUpper, hτ]

private theorem tight_of_nearby {a b τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 16777216 ≤ τ)
    (hab : |a - b| ≤ 16) (hl : τ / 4 < a ^ 2) (hu : a ^ 2 ≤ 4 * τ) :
    (99 / 200 : ℝ)^2 * τ < b ^ 2 ∧ b ^ 2 ≤ (401 / 200 : ℝ)^2 * τ := by
  let s := Real.sqrt τ
  have hs : 4096 ≤ s := by
    dsimp only [s]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  have hss : s ^ 2 = τ := Real.sq_sqrt (by linarith)
  have h₁ : s / 2 < a := by
    apply (sq_lt_sq₀ (by linarith) ha).mp
    rw [div_pow, hss]
    norm_num
    exact hl
  have h₂ : a ≤ 2 * s := by
    apply (sq_le_sq₀ ha (by linarith)).mp
    rw [mul_pow, hss]
    norm_num
    exact hu
  obtain ⟨hleft, hright⟩ := abs_le.mp hab
  have h₃ : (99 / 200 : ℝ) * s < b := by linarith
  have h₄ : b ≤ (401 / 200 : ℝ) * s := by linarith
  have hLow := pow_lt_pow_left₀ h₃ (by positivity : 0 ≤ (99 / 200 : ℝ) * s)
    (by norm_num : 2 ≠ 0)
  have hUpper := pow_le_pow_left₀ hb h₄ 2
  rw [mul_pow, hss] at hLow hUpper
  exact ⟨hLow, hUpper⟩

private theorem value_continuous (n : ℕ) : Continuous (value n) := by
  unfold value LateSpectrum.phase
  fun_prop

private theorem late_grid_reverse_integral_of_window (n : ℕ) {τ lo hi : ℝ} (hτ : 0 ≤ τ)
    (hwindow : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a - b| ≤ 16 →
      τ / 4 < a^2 → a^2 ≤ 4 * τ → lo < b^2 ∧ b^2 ≤ hi)
    (f : ℝ → ℝ) (hif : IntegrableOn f (Ioc (0 : ℝ) 1)) (hfn : ∀ t, 0 ≤ f t)
    (hf : ∀ t ∈ lateMask n, t ∈ Icc 0 1 →
      lo < ‖value n t‖^2 → ‖value n t‖^2 ≤ hi → τ ≤ f t) :
    τ * (((lateMeshNodes n τ).ncard : ℝ) / (lateMeshSize n : ℝ)) ≤
      (∫ t in (0 : ℝ)..1, f t) +
      τ * ((3 * ((lateMaskEndpoints n).card : ℝ)) / (lateMeshSize n : ℝ)) := by
  classical
  let M := lateMeshSize n
  let E := lateMeshNodes n τ
  have hM : 0 < M := by dsimp [M, lateMeshSize]; positivity
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hFin : E.Finite :=
    (Finset.range M).finite_toSet.subset fun b hb => Finset.mem_range.mpr hb.1
  have hF : hFin.toFinset ⊆ Finset.range M :=
    fun b hb => Finset.mem_range.mpr (hFin.mem_toFinset.mp hb).1
  have hgood (b : ℕ) (hb : b ∈ hFin.toFinset)
      (havoid : ∀ z ∈ lateMaskEndpoints n, 1 / (M : ℝ) < |z - (b : ℝ) / M|)
      (t : ℝ) (ht : t ∈ Ioc ((b : ℝ) / M) ((b + 1 : ℕ) / (M : ℝ))) : τ ≤ f t := by
    have hb' := hFin.mem_toFinset.mp hb
    obtain ⟨hbm, ⟨s, hs, hs_dist⟩, hs_low, hs_up⟩ := hb'
    let c := lateMeshPoint n b
    have hc : c ∈ Icc (0 : ℝ) 1 := by
      have hle : (b : ℝ) ≤ M := by exact_mod_cast (le_of_lt hbm)
      exact ⟨by dsimp [c, lateMeshPoint]; positivity, (div_le_one hMr).mpr hle⟩
    have ht_dist : |t - c| ≤ 1 / (M : ℝ) := by
      change (b : ℝ) / M < t ∧ t ≤ ((b + 1 : ℕ) : ℝ) / M at ht
      have h₀ : c ≤ t := ht.1.le
      rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
      calc
        _ ≤ ((b + 1 : ℕ) : ℝ) / M - c := sub_le_sub_right ht.2 _
        _ = _ := by dsimp [c, lateMeshPoint, M]; push_cast; ring
    have htMask := lateMask_stable hc hs_dist ht_dist havoid hs
    have htc : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨hc.1.trans ht.1.le, ht.2.trans ?_⟩
      exact (div_le_one hMr).mpr (by exact_mod_cast Nat.succ_le_of_lt hbm)
    have hSpectral : |‖value n c‖ - ‖value n t‖| ≤ 16 := by
      refine (abs_norm_sub_norm_le _ _).trans (nearby ?_)
      simpa only [abs_sub_comm, M, lateMeshSize] using ht_dist
    have hband := hwindow _ _ (norm_nonneg _) (norm_nonneg _) hSpectral hs_low hs_up
    exact hf t htMask htc hband.1 hband.2
  have h := reverse_mesh_bound hM hFin.toFinset hF (lateMaskEndpoints n) f hif hfn
    hτ hgood
  rw [← Set.ncard_eq_toFinset_card E hFin] at h
  exact h

/-- Counts for the original enlarged mesh bin can be charged to any
nonnegative integrable majorant on the corresponding continuous band. -/
theorem late_grid_reverse_integral (n : ℕ) {τ : ℝ} (hτ : 1048576 ≤ τ)
    (f : ℝ → ℝ) (hif : IntegrableOn f (Ioc (0 : ℝ) 1)) (hfn : ∀ t, 0 ≤ f t)
    (hf : ∀ t ∈ lateMask n, t ∈ Icc 0 1 →
      τ / 5 < ‖value n t‖^2 → ‖value n t‖^2 ≤ 5 * τ → τ ≤ f t) :
    τ * (((lateMeshNodes n τ).ncard : ℝ) / (lateMeshSize n : ℝ)) ≤
      (∫ t in (0 : ℝ)..1, f t) +
      τ * ((3 * ((lateMaskEndpoints n).card : ℝ)) / (lateMeshSize n : ℝ)) :=
  late_grid_reverse_integral_of_window n (by linarith)
    (fun _ _ ha hb => broad_of_nearby ha hb hτ) f hif hfn hf

/-- A tighter continuous band for large sampled heights. -/
theorem late_grid_tight_reverse_integral (n : ℕ) {τ : ℝ} (hτ : 16777216 ≤ τ)
    (f : ℝ → ℝ) (hif : IntegrableOn f (Ioc (0 : ℝ) 1)) (hfn : ∀ t, 0 ≤ f t)
    (hf : ∀ t ∈ lateMask n, t ∈ Icc 0 1 →
      (99 / 200 : ℝ)^2 * τ < ‖value n t‖^2 →
      ‖value n t‖^2 ≤ (401 / 200 : ℝ)^2 * τ → τ ≤ f t) :
    τ * (((lateMeshNodes n τ).ncard : ℝ) / (lateMeshSize n : ℝ)) ≤
      (∫ t in (0 : ℝ)..1, f t) +
      τ * ((3 * ((lateMaskEndpoints n).card : ℝ)) / (lateMeshSize n : ℝ)) :=
  late_grid_reverse_integral_of_window n (by linarith)
    (fun _ _ ha hb => tight_of_nearby ha hb hτ) f hif hfn hf

end GoldbachResonantMajorArc

end

section

open Filter
open scoped Topology

namespace GoldbachResonantMajorArc

private theorem log_two_nat_bound {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n : ℝ) + 2 :=
    by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 (n + 2)) hpow
  rw [Real.log_pow] at hlog
  have hi : Real.log ((n : ℝ) + 2) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne'] at hi
  have hd : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hhalf : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hprod := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2)))
  linarith

private theorem two_pow_lateLength_le_sqrt {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ^ lateLength n ≤ Real.sqrt (n : ℝ) := by
  have hm : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num; omega)
  have hk : 2 * lateLength n ≤ Nat.log 2 n := by
    unfold lateLength
    omega
  apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : lateLength n * 2 ≤ Nat.log 2 n)).trans
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))

private theorem log_pow_eventually_le_rpow (k : ℕ) {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ k ≤ C * (n : ℝ) ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).bound hC
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually h] with n h
  change ‖(Real.log (n : ℝ)) ^ (k : ℝ)‖ ≤ C * ‖(n : ℝ) ^ a‖ at h
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
  exact h

theorem late_boundary_card_eventually :
    ∀ᶠ n : ℕ in atTop, ((lateMaskEndpoints n).card : ℝ) ≤
      (6 + 8 * (4 : ℝ)^8) * Real.sqrt (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 4, log_pow_eventually_le_rpow 8
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1)] with n hn hlog
  rw [one_mul, ← Real.sqrt_eq_rpow] at hlog
  let m := Nat.log 2 (n + 2)
  let q := lateArcCap n
  have hmN : 1 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num)
  have hqM : (q : ℝ) = (m : ℝ) ^ 2 := by simp [q,lateArcCap,m]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmN
  have hq1 : (1 : ℝ) ≤ q := by
    rw [hqM]
    exact one_le_pow₀ hm1
  have hqpow : (q : ℝ)^2 ≤ (q : ℝ)^4 := pow_le_pow_right₀ hq1 (by norm_num)
  have hL : (m : ℝ) ^ 8 ≤ (4 : ℝ)^8 * Real.sqrt (n : ℝ) := by
    calc
      _ ≤ (4 * Real.log (n : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (log_two_nat_bound (by omega)) _
      _ ≤ _ := by rw [mul_pow]; gcongr
  have hsmall : (q : ℝ)^4 ≤ (4 : ℝ)^8 * Real.sqrt (n : ℝ) := by
    rw [hqM, ← pow_mul]
    exact hL
  have hh := two_pow_lateLength_le_sqrt hn
  have hs : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt zero_le_one (Nat.cast_nonneg n)).mpr
    norm_num
    exact_mod_cast (show 1 ≤ n by omega)
  have ht : ((lateMaskEndpoints n).card : ℝ) ≤
      2 + 2 * (2 : ℝ) ^ (lateLength n + 1) +
        2 * (q : ℝ) * ((q : ℝ) + 1) + 2 * (q : ℝ)^2 * ((q : ℝ)^2 + 1) :=
    by exact_mod_cast card_lateMaskEndpoints_le n
  rw [pow_succ] at ht
  nlinarith only [ht, hh, hs, hq1, hqpow, hsmall,
    mul_nonneg (show 0 ≤ (q : ℝ) by positivity) (sub_nonneg.mpr hq1),
    mul_nonneg (sq_nonneg (q : ℝ)) (sub_nonneg.mpr (one_le_pow₀ hq1 : 1 ≤ (q : ℝ)^2))]

/-- The boundary contribution is negligible at every potentially occupied
height when the node mesh is ((n+1)^{-2}). -/
theorem late_grid_boundary_eventually {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, 0 ≤ τ → τ ≤ C * (n : ℝ)^2 →
      τ * ((3 * ((lateMaskEndpoints n).card : ℝ)) / (lateMeshSize n : ℝ)) ≤
        ε * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  let K : ℝ := 6 + 8 * (4 : ℝ)^8
  have hK : 0 < K := by dsimp [K]; positivity
  have hslog := log_pow_eventually_le_rpow 2 (by norm_num : (0 : ℝ) < 1/2)
    (show 0 < ε / (12 * C * K) by positivity)
  filter_upwards [eventually_ge_atTop 4, late_boundary_card_eventually, hslog]
    with n hn hb hsmall
  intro τ hτ hτ'
  change ((lateMaskEndpoints n).card : ℝ) ≤ K * Real.sqrt (n : ℝ) at hb
  rw [← Real.sqrt_eq_rpow] at hsmall
  let l := Real.log (n : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl1 : 1 ≤ l := by
    have h : Real.log (4 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    norm_num at h
    dsimp [l]
    linarith [Real.log_two_gt_d9]
  have hl : (1+l)^2 ≤ 4 * l^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (show 0 ≤ l by linarith)]
  have hM : 0 < (lateMeshSize n : ℝ) := by simp [lateMeshSize]; positivity
  have hNM : (n : ℝ)^2 ≤ lateMeshSize n := by
    simp only [lateMeshSize, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hτM : τ / (lateMeshSize n : ℝ) ≤ C :=
    (div_le_iff₀ hM).mpr (hτ'.trans (mul_le_mul_of_nonneg_left hNM hC.le))
  have hbd : τ * ((3 * ((lateMaskEndpoints n).card : ℝ)) / (lateMeshSize n : ℝ)) ≤
      3 * C * K * Real.sqrt (n : ℝ) := by
    calc
      _ = (τ / (lateMeshSize n : ℝ)) * (3 * ((lateMaskEndpoints n).card : ℝ)) := by ring
      _ ≤ C * (3 * (K * Real.sqrt (n : ℝ))) := by gcongr
      _ = _ := by ring
  change _ ≤ ε * (n : ℝ) / (1+l)^2
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (3 * C * K * Real.sqrt (n : ℝ)) * (4 * l^2) :=
      mul_le_mul hbd hl (by positivity) (by positivity)
    _ = (12 * C * K) * Real.sqrt (n : ℝ) * l^2 := by ring
    _ ≤ (12 * C * K) * Real.sqrt (n : ℝ) *
        (ε / (12 * C * K) * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = ε * (n : ℝ) := by
      have hpos : (12 * C * K : ℝ) ≠ 0 := by positivity
      calc
        _ = ε * (Real.sqrt (n : ℝ))^2 := by field_simp
        _ = _ := by rw [Real.sq_sqrt hn0.le]

end GoldbachResonantMajorArc

end

section

open Conjectures.Goldbach.PacketExponentialMoment_aux
open scoped BigOperators

namespace GoldbachResonantMajorArc

theorem orb_eq_cos_range (k : ℕ) (x : ℝ) :
    orb g0 k (2 * x) =
      ∑ j ∈ Finset.range k, Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * x) := by
  have h (m : ℕ) (t : ℝ) :
      orb g0 m t = ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * (2 : ℝ) ^ j * t) := by
    induction m generalizing t with
    | zero => simp [orb]
    | succ m ih =>
      simp only [orb]
      rw [ih, Finset.sum_range_succ']
      simp only [g0, pow_zero, mul_one, add_comm (Real.cos (2 * Real.pi * t))]
      apply congrArg (fun z : ℝ => z + Real.cos (2 * Real.pi * t))
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      congr 1
      ring
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_succ]
  congr 1
  ring

end GoldbachResonantMajorArc

end

section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open LateSpectrum Conjectures.Goldbach.PacketExponentialMoment_aux

noncomputable def lateHeight (n j : ℕ) : ℝ :=
  (2 : ℝ)^j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)

noncomputable def lateTarget (n : ℕ) : ℝ :=
  (n : ℝ) / (100000 * (1 + Real.log (n : ℝ)) ^ 2)

end GoldbachResonantMajorArc

end

section

open Set MeasureTheory
open scoped BigOperators

/-!
A three-harmonic rational certificate for the half-height dyadic tail.
The moment recurrence and two-harmonic predecessor are from
`Conjectures.Cuts.Task837d6daa53e790fa481fc089` (Apache-2.0),
commit bbf5927718e766db44f802b4b154b3b9e27d5a1e, which adapts Li2O0577's
verified quarter-tail proof `Taskc47543a5f4a9f338db5e8f4e`.
-/

namespace GoldbachResonantMajorArc.LatePressure
noncomputable section
open Real Finset
private theorem pairHalves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..(1/2), f t + f (t+1/2) := by
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hs.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right]
  norm_num only [zero_add, show (1/2:ℝ)+1/2 = 1 by norm_num]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)).symm

private theorem scaleHalf (g : ℝ → ℝ) :
    (∫ t in (0:ℝ)..(1/2), g (2*t)) = (1/2) * ∫ t in (0:ℝ)..1, g t := by
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

private theorem doublePeriod (g : ℝ → ℝ) (hc : Continuous g) (hp : Function.Periodic g 1) :
    (∫ t in (0:ℝ)..1, g (2*t)) = ∫ t in (0:ℝ)..1, g t := by
  have hd : Continuous (fun t : ℝ => g (2*t)) := hc.comp (continuous_const.mul continuous_id)
  rw [pairHalves _ hd]
  simp only [show ∀ t : ℝ, 2*(t+1/2) = 2*t+1 by intro t; ring, show ∀ y : ℝ, g (y+1) = g y from hp]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable ..) (hd.intervalIntegrable ..), scaleHalf]
  ring

private def series (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^j*t)
private def packet (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)

private theorem periodSeries (m : ℕ) : Function.Periodic (series m) 1 := by
  intro t
  unfold series
  apply Finset.sum_congr rfl
  intro j _
  have heq : 2*Real.pi*(2:ℝ)^j*(t+1) = 2*Real.pi*(2:ℝ)^j*t + ((2^j:ℕ):ℝ)*(2*Real.pi) := by
    push_cast
    ring
  rw [heq, Real.cos_add_nat_mul_two_pi]

private theorem seriesSucc (m : ℕ) (t : ℝ) :
    series (m+1) t = Real.cos (2*Real.pi*t) + series m (2*t) := by
  unfold series
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  rw [add_comm (∑ j ∈ Finset.range m, _) _]
  apply congrArg (fun u : ℝ => Real.cos (2*Real.pi*t) + u)
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [pow_succ]
  ring

private def wave (t : ℝ) := cos (2*Real.pi*t)
private def parameter : ℝ := 13 / 20
private def d : ℝ := 13770184 / 100000000
private def c : ℝ := 160322 / 100000000
private def f : ℝ := 7245 / 1000000000
private def rate : ℝ := 1155697 / 1000000
private def ratio : ℝ := 1 / 90
private def coefficient (k : ℕ) : ℝ := parameter ^ k / (k.factorial : ℝ)

private theorem coefficient_nonneg (k : ℕ) : 0 ≤ coefficient k := by
  unfold coefficient parameter
  positivity

private theorem coefficient_step (k : ℕ) (hk : 5 ≤ k) :
    coefficient (k + 2) ≤ coefficient k * ratio := by
  let f : ℝ := ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
  have hf : 0 < f := by dsimp [f]; positivity
  have hfac : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := by
    show (k + 1 + 1).factorial = (k + 2) * ((k + 1) * k.factorial)
    rw [Nat.factorial_succ (k+1), Nat.factorial_succ k]
  have heq : coefficient (k + 2) = coefficient k * (parameter ^ 2 / f) := by
    unfold coefficient
    rw [hfac, Nat.cast_mul, Nat.cast_mul, pow_add]
    have hkpos : 0 < (k.factorial : ℝ) := by positivity
    have h1 : 0 < ((k+1 : ℕ):ℝ) := by positivity
    have h2 : 0 < ((k+2 : ℕ):ℝ) := by positivity
    dsimp only [f]
    field_simp [hkpos.ne', h1.ne', h2.ne']
  have h1 : (6 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ k + 1 by omega)
  have h2 : (7 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ k + 2 by omega)
  have hf42 : (42 : ℝ) ≤ f := by
    change (42 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
    calc
      (42 : ℝ) = 7 * 6 := by norm_num
      _ ≤ _ := mul_le_mul h2 h1 (by norm_num) (by positivity)
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg k)
  apply (div_le_iff₀ hf).2
  calc
    parameter ^ 2 ≤ ratio * 42 := by norm_num [parameter, ratio]
    _ ≤ ratio * f := mul_le_mul_of_nonneg_left hf42 (by norm_num [ratio])

private theorem coefficient_geometric (k : ℕ) (hk : 5 ≤ k) (n : ℕ) :
    coefficient (k + 2*n) ≤ coefficient k * ratio^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show k+2*(n+1) = (k+2*n)+2 by omega, pow_succ, ← mul_assoc]
    exact (coefficient_step (k+2*n) (by omega)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num [ratio]))

private theorem tail_geometric (k j : ℕ) (hk : 5 ≤ k) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hs : Summable (fun n : ℕ => coefficient (k+2*n) * u^(j+n))) :
    (∑' n : ℕ, coefficient (k+2*n) * u^(j+n)) ≤
      u^j * (coefficient k * (1-ratio)⁻¹) := by
  have hsum : HasSum (fun n : ℕ => (u^j * coefficient k) * ratio^n)
      ((u^j * coefficient k) * (1-ratio)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num [ratio]) (by norm_num [ratio])).mul_left _
  have hbound (n : ℕ) : coefficient (k+2*n) * u^(j+n) ≤ (u^j*coefficient k)*ratio^n := by
    have hup : u^(j+n) ≤ u^j := by
      rw [pow_add]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (pow_nonneg hu0 j)
    calc
      _ ≤ (coefficient k*ratio^n)*u^j :=
        mul_le_mul (coefficient_geometric k hk n) hup (pow_nonneg hu0 _) (by
          exact mul_nonneg (coefficient_nonneg k) (pow_nonneg (by norm_num [ratio]) _))
      _ = _ := by ring
  rw [← mul_assoc]
  exact (hs.tsum_le_tsum hbound hsum.summable).trans_eq hsum.tsum_eq

private theorem squared_nonneg_le_one {z : ℝ} (hz : |z| ≤ 1) : z^2 ≤ 1 := by
  rw [← sq_abs]
  simpa only [one_pow] using (pow_le_pow_left₀ (abs_nonneg z) hz 2)

private theorem cosh_poly {z : ℝ} (hz : |z| ≤ 1) :
    Real.cosh (parameter*z) ≤
      1 + parameter^2/2*z^2 + parameter^4/24*(z^2)^2 + parameter^6/720*(z^2)^3 + (z^2)^4/1250000 := by
  let u := z^2
  let f (n : ℕ) := coefficient (2*n) * u^n
  have hf (n : ℕ) : (parameter*z)^(2*n) / ((2*n).factorial:ℝ) = f n := by
    dsimp only [f, coefficient, u]
    rw [mul_pow, pow_mul]
    ring
  have hsum : HasSum f (Real.cosh (parameter*z)) := by
    simpa only [hf] using Real.hasSum_cosh (parameter*z)
  have heq (n : ℕ) : f (n+4) = coefficient (8+2*n)*u^(4+n) := by
    dsimp only [f]
    rw [show 2*(n+4)=8+2*n by omega, add_comm n 4]
  have ha : Summable (fun n : ℕ => coefficient (8+2*n)*u^(4+n)) := by
    simpa only [heq] using (summable_nat_add_iff 4).mpr hsum.summable
  have htail := tail_geometric 8 4 (by decide) (sq_nonneg z) (squared_nonneg_le_one hz) ha
  have hcoef : coefficient 8 * (1-ratio)⁻¹ ≤ 1/1250000 := by
    norm_num [coefficient, parameter, ratio, Nat.factorial]
  have hsum' := (hsum.summable.sum_add_tsum_nat_add 4).trans hsum.tsum_eq
  have hinit : (∑ n ∈ Finset.range 4, f n) =
      1 + parameter^2/2*u + parameter^4/24*u^2 + parameter^6/720*u^3 := by
    norm_num [f, coefficient, Finset.sum_range_succ, Nat.factorial]
  rw [hinit] at hsum'
  simp only [heq] at hsum'
  rw [← hsum']
  change _ ≤ 1 + parameter^2/2*u + parameter^4/24*u^2 + parameter^6/720*u^3 + u^4/1250000
  have hfin := htail.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
  linarith only [hfin]

private theorem z_sinh_poly {z : ℝ} (hz : |z| ≤ 1) :
    z*Real.sinh (parameter*z) ≤ parameter*z^2 +
      parameter^3/6*(z^2)^2 + parameter^5/120*(z^2)^3 + (z^2)^4/100000 := by
  let u := z^2
  let f (n : ℕ) := coefficient (2*n+1)*u^(n+1)
  have hf (n : ℕ) : z*((parameter*z)^(2*n+1) / ((2*n+1).factorial:ℝ)) = f n := by
    have hzpower : z^(2*n+1)*z = (z^2)^(n+1) := by
      rw [← pow_succ, ← pow_mul]
      congr 1
    dsimp only [f, coefficient, u]
    rw [mul_pow, ← hzpower]
    ring
  have hsum : HasSum f (z*Real.sinh (parameter*z)) := by
    have h := (Real.hasSum_sinh (parameter*z)).mul_left z
    change HasSum (fun n : ℕ => z*((parameter*z)^(2*n+1) / ((2*n+1).factorial:ℝ))) _ at h
    simpa only [hf] using h
  have heq (n : ℕ) : f (n+3) = coefficient (7+2*n)*u^(4+n) := by
    dsimp only [f]
    rw [show 2*(n+3)+1=7+2*n by omega, show n+3+1=4+n by omega]
  have ha : Summable (fun n : ℕ => coefficient (7+2*n)*u^(4+n)) := by
    simpa only [heq] using (summable_nat_add_iff 3).mpr hsum.summable
  have htail := tail_geometric 7 4 (by decide) (sq_nonneg z) (squared_nonneg_le_one hz) ha
  have hcoef : coefficient 7 * (1-ratio)⁻¹ ≤ 1/100000 := by
    norm_num [coefficient, parameter, ratio, Nat.factorial]
  have hsum' := (hsum.summable.sum_add_tsum_nat_add 3).trans hsum.tsum_eq
  have hinit : (∑ n ∈ Finset.range 3, f n) = parameter*u + parameter^3/6*u^2 + parameter^5/120*u^3 := by
    norm_num [f, coefficient, Finset.sum_range_succ, Nat.factorial]
  rw [hinit] at hsum'
  simp only [heq] at hsum'
  rw [← hsum']
  change _ ≤ parameter*u + parameter^3/6*u^2 + parameter^5/120*u^3 + u^4/100000
  have hfin := htail.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
  linarith only [hfin]

private def evenWeight (u : ℝ) : ℝ := 1 + c*(2*u-1)
private def oddWeight (u : ℝ) : ℝ := d + f*(4*u-3)
private def doubledWeight (u : ℝ) : ℝ :=
  1+d*(2*u-1)+c*(8*u^2-8*u+1)+f*(4*(2*u-1)^3-3*(2*u-1))

private theorem polynomial_comparison {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    evenWeight u * (1 + parameter^2/2*u + parameter^4/24*u^2 + parameter^6/720*u^3 + u^4/1250000)
      + oddWeight u * (parameter*u + parameter^3/6*u^2 + parameter^5/120*u^3 + u^4/100000)
      ≤ rate * doubledWeight u := by
  have hu1' : 0 ≤ 1-u := sub_nonneg.mpr hu1
  let bernstein : ℝ := (616027419/200000000000000:ℝ)*(1-u)^5
    + (3360303297/200000000000000:ℝ)*u*(1-u)^4
    + (160441062277/4800000000000000:ℝ)*u^2*(1-u)^3
    + (81388616230619/2304000000000000000:ℝ)*u^3*(1-u)^2
    + (11312725177571/576000000000000000:ℝ)*u^4*(1-u)
    + (3084452816219/768000000000000000:ℝ)*u^5
  have hpos : 0 ≤ bernstein := by dsimp [bernstein]; positivity
  have hid :
      rate * doubledWeight u
      - (evenWeight u * (1 + parameter^2/2*u + parameter^4/24*u^2 + parameter^6/720*u^3 + u^4/1250000)
        + oddWeight u * (parameter*u + parameter^3/6*u^2 + parameter^5/120*u^3 + u^4/100000))
      = bernstein := by
    unfold bernstein evenWeight oddWeight doubledWeight rate d c f parameter
    ring
  linarith only [hid, hpos]

private theorem hyperbolic_comparison {z : ℝ} (hz : |z|≤1) :
    evenWeight (z^2)*Real.cosh (parameter*z)+oddWeight (z^2)*(z*Real.sinh (parameter*z))
      ≤ rate*doubledWeight (z^2) := by
  have hEven : 0 ≤ evenWeight (z^2) := by
    unfold evenWeight c
    nlinarith only [sq_nonneg z]
  have hOdd : 0 ≤ oddWeight (z^2) := by
    unfold oddWeight d f
    nlinarith only [sq_nonneg z]
  exact (add_le_add (mul_le_mul_of_nonneg_left (cosh_poly hz) hEven)
    (mul_le_mul_of_nonneg_left (z_sinh_poly hz) hOdd)).trans
      (polynomial_comparison (sq_nonneg z) (squared_nonneg_le_one hz))

private def balance (t : ℝ) : ℝ := 1+d*wave t+c*wave (2*t)+f*wave (3*t)

private theorem wave_double (t : ℝ) : wave (2*t) = 2*(wave t)^2-1 := by
  unfold wave
  rw [show 2*Real.pi*(2*t)=2*(2*Real.pi*t) by ring, Real.cos_two_mul]

private theorem wave_half_shift (t : ℝ) : wave (t+1/2) = -wave t := by
  unfold wave
  rw [show 2*Real.pi*(t+1/2)=2*Real.pi*t+Real.pi by ring,Real.cos_add_pi]

private theorem wave_triple (t : ℝ) : wave (3*t) = 4*(wave t)^3-3*wave t := by
  unfold wave
  let x := 2 * Real.pi * t
  have hsin : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq x]
  rw [show 2*Real.pi*(3*t) = 2*x+x by dsimp [x]; ring]
  change Real.cos (2*x+x) = 4*(Real.cos x)^3-3*Real.cos x
  rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  calc
    _ = (2 * Real.cos x ^ 2 - 1) * Real.cos x - 2 * Real.cos x * Real.sin x ^ 2 := by ring
    _ = _ := by rw [hsin]; ring

private theorem balance_bound (t : ℝ) : 3/4 ≤ balance t ∧ balance t ≤ 3/2 := by
  have h1 : -1 ≤ wave t := Real.neg_one_le_cos _
  have h2 : wave t ≤ 1 := Real.cos_le_one _
  have h3 : -1 ≤ wave (2*t) := Real.neg_one_le_cos _
  have h4 : wave (2*t) ≤ 1 := Real.cos_le_one _
  have h5 : -1 ≤ wave (3*t) := Real.neg_one_le_cos _
  have h6 : wave (3*t) ≤ 1 := Real.cos_le_one _
  dsimp [balance, d, c, f]
  constructor <;> linarith only [h1, h2, h3, h4, h5, h6]

private theorem transfer (g : ℝ → ℝ) (hg : Continuous g) (hp : Function.Periodic g 1)
    (hn : ∀ t, 0 ≤ g t) :
    (∫ t in (0:ℝ)..1, exp (parameter*wave t)*balance t*g (2*t)) ≤
      rate*(∫ t in (0:ℝ)..1, balance t*g t) := by
  let f := fun t : ℝ => exp (parameter*wave t)*balance t*g (2*t)
  have hf : Continuous f := by dsimp [f, balance, wave]; fun_prop
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  have hb : Continuous balance := by unfold balance wave; fun_prop
  have hr : Continuous (fun t : ℝ => 2*rate*(balance (2*t)*g (2*t))) := by fun_prop
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  rw [pairHalves f hf]
  calc
    _ ≤ ∫ t in (0:ℝ)..(1/2), 2*rate*(balance (2*t)*g (2*t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hf.add hs).intervalIntegrable ..)
        (hr.intervalIntegrable ..)
      intro t _
      have hkernel : exp (parameter*wave t)*balance t +
          exp (parameter*wave (t+1/2))*balance (t+1/2)
          ≤ 2*(rate*balance (2*t)) := by
        have hw : |wave t| ≤ 1 := Real.abs_cos_le_one _
        have hbal : balance (2*t) = doubledWeight ((wave t)^2) := by
          unfold balance doubledWeight
          rw [wave_triple (2*t), wave_double (2*t), wave_double t]
          ring
        have hleft : exp (parameter*wave t)*balance t +
            exp (parameter*wave (t+1/2))*balance (t+1/2) =
              2*(evenWeight ((wave t)^2)*Real.cosh (parameter*wave t)
                +oddWeight ((wave t)^2)*(wave t*Real.sinh (parameter*wave t))) := by
          unfold balance evenWeight oddWeight
          rw [wave_double t, wave_triple t, wave_double (t+1/2), wave_triple (t+1/2),
            wave_half_shift t, Real.cosh_eq, Real.sinh_eq, mul_neg]
          ring
        rw [hleft, hbal]
        exact mul_le_mul_of_nonneg_left (hyperbolic_comparison hw) (by norm_num)
      change exp (parameter*wave t)*balance t*g (2*t) +
          exp (parameter*wave (t+1/2))*balance (t+1/2)*g (2*(t+1/2)) ≤ _
      rw [show 2*(t+1/2)=2*t+1 by ring, hp (2*t), ←add_mul]
      exact (mul_le_mul_of_nonneg_right hkernel (hn _)).trans_eq (by ring)
    _ = _ := by rw [intervalIntegral.integral_const_mul, scaleHalf (fun t => balance t*g t)]; ring

private theorem moment (m : ℕ) :
    (∫ t in (0:ℝ)..1, exp (parameter*packet m t)) ≤ 2*rate^m := by
  have hc (k : ℕ) : Continuous (fun t => exp (parameter*series k t)) := by unfold series; fun_prop
  have hb : Continuous balance := by unfold balance wave; fun_prop
  have hp (k : ℕ) : Function.Periodic (fun t => exp (parameter*series k t)) 1 :=
    fun t => congrArg (fun u : ℝ => exp (parameter*u)) (periodSeries k t)
  have h (k : ℕ) :
      (∫ t in (0:ℝ)..1, balance t * exp (parameter*series k t)) ≤ rate^k*(3/2:ℝ) := by
    induction k with
    | zero =>
      simp only [series,Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,mul_one,pow_zero,one_mul]
      calc
        _ ≤ ∫ _t in (0:ℝ)..1, (3/2:ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (hb.intervalIntegrable ..) intervalIntegrable_const (fun t _ => (balance_bound t).2)
        _ = _ := by simp
    | succ k ih =>
      simp only [seriesSucc,mul_add,Real.exp_add]
      have z := transfer _ (hc k) (hp k) (fun t => (Real.exp_pos _).le)
      change (∫ t in (0:ℝ)..1, exp (parameter*Real.cos (2*Real.pi*t))*balance t*
        exp (parameter*series k (2*t))) ≤ _ at z
      simp_rw [show ∀ x y z : ℝ, x*(y*z)=y*x*z by intros; ring]
      exact z.trans ((mul_le_mul_of_nonneg_left ih (by norm_num [rate])).trans_eq (by rw [pow_succ]; ring))
  have sh (t : ℝ) : packet m t = series m (2*t) := by
    unfold packet series
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_succ]
    ring
  simp only [sh]
  rw [doublePeriod _ (hc m) (hp m)]
  have hl (t : ℝ) : 1 ≤ (4/3:ℝ)*balance t := by
    linarith only [(balance_bound t).1]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (4/3:ℝ)*(balance t*exp (parameter*series m t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hc m).intervalIntegrable ..)
        ((continuous_const.mul (hb.mul (hc m))).intervalIntegrable ..)
      intro t _
      change exp (parameter*series m t) ≤ (4/3:ℝ)*(balance t*exp (parameter*series m t))
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hl t) (Real.exp_pos _).le
    _ ≤ (4/3:ℝ)*(rate^m*(3/2:ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h m) (by norm_num)
    _ = _ := by ring

private theorem rate_with_tilt : exp (-parameter/2)*rate ≤ (835023/1000000:ℝ) := by
  have hex : (rate / (835023/1000000:ℝ)) ≤ exp (parameter/2) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num [parameter] : 0 ≤ parameter/2) 9)
    norm_num [Finset.sum_range_succ, Nat.factorial, parameter, rate]
  rw [show -parameter/2 = -(parameter/2) by ring, Real.exp_neg, ← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).2
    (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<835023/1000000)).mp hex)

private theorem tail (m : ℕ) :
    (∫ t in (0:ℝ)..1, if (m:ℝ)/2 < packet m t then (1:ℝ) else 0) ≤ 2*(835023/1000000:ℝ)^m := by
  let A := {t : ℝ | (m:ℝ)/2 < packet m t}
  have hc : Continuous (packet m) := by unfold packet; fun_prop
  have hA : MeasurableSet A := (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (m:ℝ)/2)) hc).measurableSet
  have hi : IntervalIntegrable (A.indicator (fun _ => (1:ℝ))) MeasureTheory.volume (0:ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hA,intervalIntegrable_const.2.indicator hA⟩
  have hp : 0 < parameter := by norm_num [parameter]
  have he : Continuous (fun t => exp (-parameter*(m:ℝ)/2) * exp (parameter*packet m t)) := by fun_prop
  change (∫ t in (0:ℝ)..1, A.indicator (fun _ => (1:ℝ)) t) ≤ _
  calc
    _ ≤ ∫ t in (0:ℝ)..1, exp (-parameter*(m:ℝ)/2) * exp (parameter*packet m t) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hi (he.intervalIntegrable ..)
      intro t _
      by_cases h : t ∈ A
      · rw [Set.indicator_of_mem h,←Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        change (m:ℝ)/2 < packet m t at h
        nlinarith only [mul_pos hp (sub_pos.mpr h)]
      · rw [Set.indicator_of_notMem h]
        positivity
    _ ≤ exp (-parameter*(m:ℝ)/2) * (2*rate^m) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (moment m) (Real.exp_pos _).le
    _ = 2*(exp (-parameter/2)*rate)^m := by
      rw [mul_pow, ← Real.exp_nat_mul, show (m:ℝ)*(-parameter/2) = -parameter*(m:ℝ)/2 by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold rate; positivity) rate_with_tilt m) (by norm_num)

theorem half_tail (m : ℕ) :
    (∫ t in (0:ℝ)..1,
      if (m:ℝ)/2 < ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)
      then (1:ℝ) else 0) ≤ 2*(835023/1000000:ℝ)^m :=
  tail m


private def length (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)
private def decay : ℝ := 999993/1000000

private theorem scaled_decay (m j : ℕ) (hj : 396*j ≤ 103*m) :
    (2:ℝ)^j * (835023/1000000:ℝ)^m ≤ decay^m := by
  apply le_of_pow_le_pow_left₀ (n := 396) (by decide) (by unfold decay; positivity)
  have hcert : (2:ℝ)^103 * (835023/1000000:ℝ)^396 ≤ decay^396 := by
    have hInteger : (2:ℕ)^103 * 835023^396 ≤ 999993^396 := by decide
    have hNumerator : (2:ℝ)^103 * 835023^396 ≤ 999993^396 := by exact_mod_cast hInteger
    rw [decay, div_pow, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hNumerator (by positivity)
  have hj' : j*396 ≤ 103*m := by omega
  calc
    _ = (2:ℝ)^(j*396) * (835023/1000000:ℝ)^(m*396) := by rw [mul_pow, ←pow_mul, ←pow_mul]
    _ ≤ (2:ℝ)^(103*m) * (835023/1000000:ℝ)^(m*396) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj'
    _ = ((2:ℝ)^103 * (835023/1000000:ℝ)^396)^m := by
      rw [mul_pow, ←pow_mul, ←pow_mul, Nat.mul_comm 396 m]
    _ ≤ (decay^396)^m := pow_le_pow_left₀ (by positivity) hcert _
    _ = _ := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]

private theorem window_integ {D : Set ℝ} (hD : MeasurableSet D) :
    IntervalIntegrable (D.indicator (fun _ => (1:ℝ))) MeasureTheory.volume (0:ℝ) 1 :=
  ⟨intervalIntegrable_const.1.indicator hD, intervalIntegrable_const.2.indicator hD⟩

theorem strip_for_subset {K : ℝ} (hK : 0 < K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 10000*j ≤ 2601*length n + 20000 →
      ∀ D : Set ℝ, MeasurableSet D →
      (∀ t ∈ D, (length n:ℝ)/2 < packet (length n) t) →
      ((2:ℝ)^j*((n:ℝ)*(1+Real.log (n:ℝ))^4)) *
        (∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t) ≤
          (n:ℝ)/(K*(1+Real.log (n:ℝ))^2) := by
  let a := -Real.log decay
  have hd0 : 0 < decay := by norm_num [decay]
  have hd1 : decay < 1 := by norm_num [decay]
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hd0 hd1)
  have ht : Filter.Tendsto (fun x : ℝ => x^(6:ℕ)*Real.exp (-a*x))
      Filter.atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((6:ℕ):ℝ) a ha
  have he : (0:ℝ) < 1/(2*K*5^6) := by positivity
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const he)
  obtain ⟨M₀,hM₀⟩ := exists_nat_ge R
  let M := max M₀ 1980000
  have hM : R ≤ (M : ℝ) := hM₀.trans (by exact_mod_cast (le_max_left M₀ 1980000))
  refine ⟨max 1 (2^(2*M)), ?_⟩
  intro n hn j hj D hD hsub
  have hn1 : 1 ≤ n := by omega
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^(2*M) ≤ n by omega)
  have hl1 : 1 ≤ length n := le_max_left _ _
  have hlM : M ≤ length n := by unfold length; omega
  have hJShift : 396*j ≤ 103*length n := by
    have hBig : 1980000 ≤ length n := (le_max_right M₀ 1980000).trans hlM
    omega
  have htM := hR (length n:ℝ) (hM.trans (by exact_mod_cast hlM))
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : (n:ℝ) < (2:ℝ)^((Nat.log 2 n)+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have hln := Real.log_le_log hn0 hx.le
  rw [Real.log_pow] at hln
  have hceil : Nat.log 2 n + 1 ≤ 2*length n+2 := by unfold length; omega
  have hrceil : ((Nat.log 2 n + 1:ℕ):ℝ) ≤ 2*(length n:ℝ)+2 := by exact_mod_cast hceil
  have ht2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let logFactor : ℝ := 1+Real.log (n:ℝ)
  have hpoly : logFactor ≤ 5*(length n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n + 1))
    have hl : (1:ℝ) ≤ length n := by exact_mod_cast hl1
    dsimp [logFactor]
    linarith
  have hfactorPos : 0 < logFactor := by
    have hz := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
    dsimp [logFactor]
    linarith
  have hdecayEq : decay^(length n) = Real.exp (-a*(length n:ℝ)) := by
    rw [show -a*(length n:ℝ) = (length n:ℝ)*Real.log decay by dsimp [a]; ring,
      Real.exp_nat_mul, Real.exp_log hd0]
  have hlittle : 2*logFactor^6*decay^(length n) ≤ 1/K := by
    calc
      _ ≤ 2*(5*(length n:ℝ))^6*decay^(length n) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfactorPos.le hpoly 6) (by norm_num))
          (pow_nonneg hd0.le _)
      _ ≤ _ := by
        rw [mul_pow, hdecayEq]
        have h := mul_le_mul_of_nonneg_left htM.le (by norm_num : (0:ℝ) ≤ 2*5^6)
        convert h using 1
        · ring
        · field_simp [hK.ne']
  let A := {t : ℝ | (length n:ℝ)/2 < packet (length n) t}
  have hc : Continuous (packet (length n)) := by unfold packet; fun_prop
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (length n:ℝ)/2)) hc).measurableSet
  have harea : (∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t) ≤
      2*(835023/1000000:ℝ)^(length n) := by
    apply le_trans _ (tail (length n))
    change _ ≤ ∫ t in (0:ℝ)..1, A.indicator (fun _ => (1:ℝ)) t
    apply intervalIntegral.integral_mono_on (by norm_num) (window_integ hD) (window_integ hA)
    intro t _
    by_cases h : t ∈ D
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show t ∈ A from hsub t h)]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  let I : ℝ := ∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t
  change ((2:ℝ)^j*((n:ℝ)*logFactor^4))*I ≤
    (n:ℝ)/(K*logFactor^2)
  have hscaled : (2:ℝ)^j*I ≤ 2*decay^(length n) := by
    calc
      _ ≤ (2:ℝ)^j*(2*(835023/1000000:ℝ)^(length n)) :=
        mul_le_mul_of_nonneg_left harea (by positivity)
      _ = 2*((2:ℝ)^j*(835023/1000000:ℝ)^(length n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_decay (length n) j hJShift) (by norm_num)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (n:ℝ)*(K*logFactor^6*((2:ℝ)^j*I)) := by ring
    _ ≤ (n:ℝ)*(K*logFactor^6*(2*decay^(length n))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hscaled (by positivity)) (by positivity)
    _ = (n:ℝ)*(K*(2*logFactor^6*decay^(length n))) := by ring
    _ ≤ _ := by
      have hfin := mul_le_mul_of_nonneg_left hlittle hK.le
      have hCancel : K * (1 / K) = 1 := by field_simp [hK.ne']
      rw [hCancel] at hfin
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfin (by positivity : 0 ≤ (n:ℝ))

end
end GoldbachResonantMajorArc.LatePressure

end

section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open LateSpectrum Conjectures.Goldbach.PacketExponentialMoment_aux

/-- The low-height pressure estimate also covers the two-bin lower transition
for the shifted Type II windows. -/
theorem late_grid_of_pressure_lower_transition :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 10000 * j ≤ 2601 * lateLength n + 20000 →
      lateHeight n j * (((lateMeshNodes n (lateHeight n j)).ncard : ℝ) /
        (lateMeshSize n : ℝ)) ≤ lateTarget n := by
  obtain ⟨NP, hP⟩ := LatePressure.strip_for_subset (K := 200000) (by norm_num)
  obtain ⟨NE, hE⟩ := eventually_atTop.mp
    (late_grid_boundary_eventually (C := 16) (ε := 1 / 200000) (by norm_num) (by norm_num))
  refine ⟨max 1048576 (max NP NE), ?_⟩
  intro n hn j hj
  let τ := lateHeight n j
  let E := lateMeshNodes n τ
  have hnLarge : 1048576 ≤ n := by omega
  have hℓ : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
  have hτ : (n : ℝ) ≤ τ := by
    dsimp only [τ, lateHeight]
    have h₂ : (1 : ℝ) ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    have h₃ : (1 : ℝ) ≤ (1 + Real.log (n : ℝ))^4 := one_le_pow₀ hℓ
    calc
      _ ≤ (1 : ℝ) * (n : ℝ) * 1 := by simp
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have hNr : (1048576 : ℝ) ≤ n := by exact_mod_cast hnLarge
  have hτLarge : (1048576 : ℝ) ≤ τ := hNr.trans hτ
  by_cases hCeil : τ < 16 * (n : ℝ)^2
  · let D := lateMask n
    let f := D.indicator (fun _ : ℝ => τ)
    have hD : MeasurableSet D := measurable_lateMask n
    have hf₀ : ∀ t, 0 ≤ f t := fun t =>
      Set.indicator_nonneg (fun _ _ => by linarith) t
    have hf : IntegrableOn f (Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_const (a := (0 : ℝ)) (b := 1) (c := τ)).1.indicator hD
    have hMesh := late_grid_reverse_integral n hτLarge f hf hf₀ (fun t ht _ _ _ =>
      le_of_eq (Set.indicator_of_mem ht (fun _ : ℝ => τ)).symm)
    have hShape (t : ℝ) (ht : t ∈ D) :
        (lateLength n : ℝ) / 2 <
          ∑ i ∈ Finset.range (lateLength n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (i + 1) * t) := by
      rw [← orb_eq_cos_range]
      exact ht.1
    have hPB := hP n (by omega) j hj D hD hShape
    have hBD := hE n (by omega) τ (by linarith) hCeil.le
    have hfEq : f = fun t => τ * D.indicator (fun _ : ℝ => (1 : ℝ)) t := by
      funext t
      by_cases ht : t ∈ D <;> simp [f, ht]
    rw [hfEq, intervalIntegral.integral_const_mul] at hMesh
    apply hMesh.trans
    calc
      _ ≤ (n : ℝ) / (200000 * (1 + Real.log (n : ℝ)) ^ 2) +
          (1 / 200000 : ℝ) * n / (1 + Real.log (n : ℝ)) ^ 2 := add_le_add hPB hBD
      _ = lateTarget n := by unfold lateTarget; field_simp <;> ring
  · have hEmpty : E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hAbove : τ / 4 < ‖value n (lateMeshPoint n b)‖^2 := hb.2.2.1
      have hSq := pow_le_pow_left₀ (norm_nonneg _) (value_norm_le_twice n (lateMeshPoint n b)) 2
      nlinarith only [hAbove, hSq, le_of_not_gt hCeil]
    change τ * ((E.ncard : ℝ) / (lateMeshSize n : ℝ)) ≤ lateTarget n
    simp [hEmpty, lateTarget]
    positivity

end GoldbachResonantMajorArc

end

section

/- The exterior pointwise estimate is adapted from the verified Goldbach module
Conjectures.Cuts.Task837d6daa53e790fa481fc089. -/

open Filter Finset Set
open scoped Topology

namespace GoldbachResonantMajorArc.LateExterior

noncomputable section

def powerCap (n : ℕ) (σ : ℝ) : ℕ := ⌊(n : ℝ) ^ σ⌋₊

def cap (n : ℕ) : ℕ := powerCap n (2 / 7)

def highSeries (n : ℕ) (t : ℝ) : ℂ :=
  Binary13.q5.series n
    (fun k => Binary13.q5.primeLog k -
      if k ^ 3 ≤ n then Binary13.q5.primeLog k else 0) t

private theorem highSeries_eq_sub (n : ℕ) (t : ℝ) :
    highSeries n t =
      Binary13.q5.series n Binary13.q5.primeLog t -
        Binary13.q5.series (Nat.nthRoot 3 n) Binary13.q5.primeLog t := by
  let m := Nat.nthRoot 3 n
  have hroot (k : ℕ) : k ≤ m ↔ k ^ 3 ≤ n :=
    Nat.le_nthRoot_iff (by decide : (3 : ℕ) ≠ 0)
  have hm_cube : m ^ 3 ≤ n := (hroot m).mp le_rfl
  have hm : m ≤ n := by
    by_cases hz : m = 0
    · simp [hz]
    have hm_one : 1 ≤ m := by omega
    have hpow := pow_le_pow_right₀ hm_one (by decide : (1 : ℕ) ≤ 3)
    exact (by simpa only [pow_one] using hpow : m ≤ m ^ 3).trans hm_cube
  change highSeries n t =
    Binary13.q5.series n Binary13.q5.primeLog t -
      Binary13.q5.series m Binary13.q5.primeLog t
  unfold highSeries Binary13.q5.series
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  have hsub : range (m + 1) ⊆ range (n + 1) := range_mono (by omega)
  calc
    _ = ∑ k ∈ range (m + 1),
        (↑(if k ^ 3 ≤ n then Binary13.q5.primeLog k else (0 : ℝ)) : ℂ) *
          Binary13.q5.wave ((k : ℝ) * t) := by
      symm
      apply sum_subset hsub
      intro k _ hk
      have hlarge : ¬ k ^ 3 ≤ n := by
        intro hp
        exact hk (mem_range.mpr (Nat.lt_succ_of_le ((hroot k).mpr hp)))
      simp [hlarge]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      have hsmall : k ^ 3 ≤ n := (hroot k).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
      simp [hsmall]

private theorem powerCap_bounds {n : ℕ} {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hn : 1 ≤ n) : 1 ≤ powerCap n σ ∧ powerCap n σ ≤ n := by
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_zero : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr : (1 : ℝ) ≤ (n : ℝ) ^ σ :=
    Real.one_le_rpow hn_real hσ₀
  have hcap : (powerCap n σ : ℝ) ≤ (n : ℝ) := calc
    _ ≤ (n : ℝ) ^ σ := Nat.floor_le (Real.rpow_nonneg hn_zero _)
    _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_real hσ₁
    _ = _ := Real.rpow_one _
  exact ⟨Nat.le_floor hr, by exact_mod_cast hcap⟩

private theorem scale_powerCap_bound {n : ℕ} {σ α : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hExp : 1 ≤ α + σ / 2) (hMinor : 4 / 5 ≤ α) (hn : 1 ≤ n) :
    Binary13.q5.scale n (powerCap n σ) ≤ 3 * (n : ℝ) ^ α := by
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn_real
  let P := powerCap n σ
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast (powerCap_bounds hσ₀ hσ₁ hn).1
  have hp_pos : 0 < (P : ℝ) := zero_lt_one.trans_le hP
  have hfloor : (n : ℝ) ^ σ < (P : ℝ) + 1 := by
    exact Nat.lt_floor_add_one _
  have htwice : (n : ℝ) ^ σ ≤ 2 * (P : ℝ) := by linarith only [hfloor, hP]
  have hroot : (n : ℝ) ^ (σ / 2) ≤ 2 * Real.sqrt (P : ℝ) := calc
    _ = Real.sqrt ((n : ℝ) ^ σ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      congr 1
      ring
    _ ≤ Real.sqrt (2 * (P : ℝ)) := Real.sqrt_le_sqrt htwice
    _ = Real.sqrt 2 * Real.sqrt (P : ℝ) := Real.sqrt_mul (by norm_num) _
    _ ≤ 2 * Real.sqrt (P : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_iff).mpr (by norm_num)
  have hfactor : (n : ℝ) ≤ (n : ℝ) ^ α * (n : ℝ) ^ (σ / 2) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (α + σ / 2) := Real.rpow_le_rpow_of_exponent_le hn_real hExp
      _ = _ := Real.rpow_add hn_pos _ _
  have hdiv : (n : ℝ) / Real.sqrt (P : ℝ) ≤ 2 * (n : ℝ) ^ α := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hp_pos)).mpr
    calc
      _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ (σ / 2) := hfactor
      _ ≤ (n : ℝ) ^ α * (2 * Real.sqrt (P : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hn_pos.le _)
      _ = _ := by ring
  have hminor : (n : ℝ) ^ (4 / 5 : ℝ) ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hn_real hMinor
  change (n : ℝ) / Real.sqrt (P : ℝ) + (n : ℝ) ^ (4 / 5 : ℝ) ≤ _
  linarith only [hdiv, hminor]

theorem eventually_exterior_power_of_cap {σ α δ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hExp : 1 ≤ α + σ / 2) (hMinor : 4 / 5 ≤ α) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ Binary13.q5.arcs n (powerCap n σ) →
        ‖highSeries n t‖ ^ 2 ≤ (n : ℝ) ^ (2 * α + δ) := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLittle := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (half_pos hδ)).bound
    (show (0 : ℝ) < 1 / 300000 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), Binary13.q5.aXR, hT.eventually hLittle]
    with n hn hv hLog
  intro t ht hOutside
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : (Real.log (n : ℝ)) ^ 4 ≤ (1 / 300000 : ℝ) * (n : ℝ) ^ (δ / 2) := by
    change ‖(Real.log (n : ℝ)) ^ (4 : ℝ)‖ ≤
      (1 / 300000 : ℝ) * ‖(n : ℝ) ^ (δ / 2)‖ at hLog
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) 4),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hLog
  have hvolume (Y : ℕ) (hY : Y ≤ n) :
      ‖Binary13.q5.series Y Binary13.q5.primeLog t‖ ≤
        50000 * (Real.log (n : ℝ)) ^ 4 * Binary13.q5.scale n (powerCap n σ) :=
    hv (powerCap n σ) (powerCap_bounds hσ₀ hσ₁ hn).1 (powerCap_bounds hσ₀ hσ₁ hn).2 t ht hOutside Y hY
  have hm : Nat.nthRoot 3 n ≤ n := by
    let m := Nat.nthRoot 3 n
    change m ≤ n
    have hc : m ^ 3 ≤ n := (Nat.le_nthRoot_iff (by decide : (3 : ℕ) ≠ 0)).mp le_rfl
    by_cases hz : m = 0
    · simp [hz]
    · have hm_one : 1 ≤ m := by omega
      have hpow := pow_le_pow_right₀ hm_one (by decide : (1 : ℕ) ≤ 3)
      exact (by simpa only [pow_one] using hpow : m ≤ m ^ 3).trans hc
  have hnorm : ‖highSeries n t‖ ≤ (n : ℝ) ^ (α + δ / 2) := calc
    _ ≤ ‖Binary13.q5.series n Binary13.q5.primeLog t‖ +
        ‖Binary13.q5.series (Nat.nthRoot 3 n) Binary13.q5.primeLog t‖ := by
      rw [highSeries_eq_sub]
      exact norm_sub_le _ _
    _ ≤ 50000 * (Real.log (n : ℝ)) ^ 4 * Binary13.q5.scale n (powerCap n σ) +
        50000 * (Real.log (n : ℝ)) ^ 4 * Binary13.q5.scale n (powerCap n σ) := by
      exact add_le_add (hvolume n le_rfl) (hvolume _ hm)
    _ = 100000 * (Real.log (n : ℝ)) ^ 4 * Binary13.q5.scale n (powerCap n σ) := by ring
    _ ≤ 100000 * (Real.log (n : ℝ)) ^ 4 * (3 * (n : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left (scale_powerCap_bound hσ₀ hσ₁ hExp hMinor hn) (by positivity)
    _ = 300000 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ α := by ring
    _ ≤ 300000 * ((1 / 300000 : ℝ) * (n : ℝ) ^ (δ / 2)) * (n : ℝ) ^ α := by
      gcongr
    _ = _ := by rw [Real.rpow_add hn_pos]; ring
  calc
    _ ≤ ((n : ℝ) ^ (α + δ / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = _ := by
      rw [← Real.rpow_mul_natCast hn_pos.le]
      congr 1
      ring

theorem eventually_exterior_power {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ Binary13.q5.arcs n (cap n) →
        ‖highSeries n t‖ ^ 2 ≤ (n : ℝ) ^ (12 / 7 + δ) := by
  simpa only [cap, show (2 * (6 / 7) : ℝ) = 12 / 7 by norm_num] using
    eventually_exterior_power_of_cap
      (σ := 2 / 7) (α := 6 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ

/-- Near the upper Type II transition, large original spectral values already
lie in the first of the exterior arc families. -/
theorem upper_transition_broad_band_mem_first :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, (n : ℝ) ^ (1601 / 1000 : ℝ) / 2 ≤ τ →
      ∀ t ∈ Icc (0 : ℝ) 1, τ / 5 < ‖LateSpectrum.value n t‖ ^ 2 →
        t ∈ meshArcs n (powerCap n (2 / 5)) := by
  have hPower : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_exterior_power_of_cap (σ := 2 / 5) (α := 4 / 5) (δ := 1 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hPower.eventually_ge_atTop 10, eventually_ge_atTop 1] with n hOff hSize hn
  intro τ hτ t ht hnrm
  by_contra hOutside
  have hv : ‖LateSpectrum.value n t‖^2 ≤ (n : ℝ) ^ (2 * (4 / 5) + 1 / 2000 : ℝ) :=
    hOff t ht hOutside
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbound : 10 * (n : ℝ) ^ (2 * (4 / 5) + 1 / 2000 : ℝ) ≤
      (n : ℝ) ^ (1601 / 1000 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 2000 : ℝ) * (n : ℝ) ^ (2 * (4 / 5) + 1 / 2000 : ℝ) :=
        mul_le_mul_of_nonneg_right hSize (Real.rpow_nonneg hnPos.le _)
      _ = _ := by rw [← Real.rpow_add hnPos]; norm_num
  linarith only [hv, hbound, hnrm, hτ]

theorem top_broad_band_mem_narrow :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, (n : ℝ) ^ (97 / 56 : ℝ) ≤ τ →
      ∀ t ∈ Icc (0 : ℝ) 1, τ / 5 < ‖LateSpectrum.value n t‖ ^ 2 →
        t ∈ meshArcs n (cap n) := by
  have hPower : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 112 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 112)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_exterior_power (by norm_num : (0 : ℝ) < 1 / 112),
    hPower.eventually_ge_atTop 5, eventually_ge_atTop 1] with n hOff hsize hn
  intro τ hτ t ht hnrm
  by_contra hOutside
  have hAway : t ∉ Binary13.q5.arcs n (cap n) := hOutside
  have hv := hOff t ht hAway
  have hv' : ‖LateSpectrum.value n t‖^2 ≤ (n : ℝ) ^ (12 / 7 + 1 / 112 : ℝ) := hv
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbound : 5 * (n : ℝ) ^ (12 / 7 + 1 / 112 : ℝ) ≤ τ := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 112 : ℝ) * (n : ℝ) ^ (12 / 7 + 1 / 112 : ℝ) :=
        mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hnPos.le _)
      _ = (n : ℝ) ^ (97 / 56 : ℝ) := by rw [← Real.rpow_add hnPos]; norm_num
      _ ≤ _ := hτ
  linarith only [hv', hbound, hnrm]

end

end GoldbachResonantMajorArc.LateExterior

end

section

open Set MeasureTheory
open scoped BigOperators

namespace GoldbachResonantMajorArc

noncomputable def lateLongPrimeWeight (n m : ℕ) : ℝ :=
  let u := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
  ∑ d ∈ m.divisors with u < d ∧ u < m / d,
    (∑ a ∈ d.divisors with u < a, (ArithmeticFunction.moebius a : ℝ)) *
      if (m / d).Prime ∧ n.sqrt < m / d then Real.log (m / d : ℕ) else 0

noncomputable def lateWeightedValue (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (f k : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((k : ℝ) * t)) : ℂ) * Complex.I)

noncomputable def lateLongPrimeValue (n : ℕ) : ℝ → ℂ :=
  lateWeightedValue n (lateLongPrimeWeight n)

noncomputable def lateExteriorMask (n : ℕ) : Set ℝ :=
  lateMask n \ meshArcs n (LateExterior.cap n)

noncomputable def lateFirstExterior (n : ℕ) : Set ℝ :=
  meshArcs n (LateExterior.powerCap n (2 / 5))

noncomputable def lateMixedArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ ∧
    a ≤ q ∧ a.Coprime q ∧ |t - (a : ℝ) / q| ≤
      (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ))
        ((n : ℝ) ^ (829 / 1000 : ℝ) / q)⌋₊ : ℕ) / ((q : ℝ) * n)}

theorem continuous_lateWeightedValue (n : ℕ) (f : ℕ → ℝ) :
    Continuous (lateWeightedValue n f) := by
  unfold lateWeightedValue
  fun_prop

theorem measurable_lateMixedArcs (n : ℕ) : MeasurableSet (lateMixedArcs n) := by
  let I := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ ∧
    p.2 ≤ p.1 ∧ p.2.Coprime p.1}
  let A (p : I) : Set ℝ := {t | |t - (p.val.2 : ℝ) / p.val.1| ≤
    (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ))
      ((n : ℝ) ^ (829 / 1000 : ℝ) / p.val.1)⌋₊ : ℕ) / ((p.val.1 : ℝ) * n)}
  have hEq : lateMixedArcs n = ⋃ p : I, A p := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hQ, ha, hcop, hDist⟩
      exact mem_iUnion.mpr ⟨⟨(q, a), hq, hQ, ha, hcop⟩, hDist⟩
    · intro h
      obtain ⟨⟨⟨q, a⟩, hq, hQ, ha, hcop⟩, hDist⟩ := mem_iUnion.mp h
      exact ⟨q, a, hq, hQ, ha, hcop, hDist⟩
  rw [hEq]
  apply MeasurableSet.iUnion
  intro p
  exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet

noncomputable def lateTypeIIBand (B : ℝ → ℂ) (D : Set ℝ) (y : ℝ) : Set ℝ :=
  D ∩ {t | y / 2 < ‖B t‖ ^ 2 ∧ ‖B t‖ ^ 2 ≤ 4 * y}

noncomputable def lateWideTypeIIBand (B : ℝ → ℂ) (D : Set ℝ) (τ : ℝ) : Set ℝ :=
  D ∩ {t | τ / 8 < ‖B t‖ ^ 2 ∧ ‖B t‖ ^ 2 ≤ 8 * τ}

private theorem intervalIntegrable_indicatorOne {D : Set ℝ} (hD : MeasurableSet D) :
    IntervalIntegrable (D.indicator (fun _ : ℝ => (1 : ℝ))) volume 0 1 :=
  ⟨intervalIntegrable_const.1.indicator hD, intervalIntegrable_const.2.indicator hD⟩

theorem measurable_lateTypeIIBand {B : ℝ → ℂ} {D : Set ℝ}
    (hB : Continuous B) (hD : MeasurableSet D) (y : ℝ) :
    MeasurableSet (lateTypeIIBand B D y) :=
  hD.inter ((isOpen_lt continuous_const (hB.norm.pow 2)).measurableSet.inter
    (isClosed_le (hB.norm.pow 2) continuous_const).measurableSet)

theorem wide_typeII_eq_union {B : ℝ → ℂ} {D : Set ℝ} {τ : ℝ} (_hτ : 0 ≤ τ) :
    lateWideTypeIIBand B D τ =
      lateTypeIIBand B D (τ / 4) ∪ lateTypeIIBand B D (2 * τ) := by
  ext t
  change (t ∈ D ∧ τ / 8 < ‖B t‖ ^ 2 ∧ ‖B t‖ ^ 2 ≤ 8 * τ) ↔
    (t ∈ D ∧ (τ / 4) / 2 < ‖B t‖ ^ 2 ∧ ‖B t‖ ^ 2 ≤ 4 * (τ / 4)) ∨
      (t ∈ D ∧ (2 * τ) / 2 < ‖B t‖ ^ 2 ∧ ‖B t‖ ^ 2 ≤ 4 * (2 * τ))
  constructor
  · rintro ⟨ht, hlo, hhi⟩
    by_cases hmid : ‖B t‖ ^ 2 ≤ τ
    · exact Or.inl ⟨ht, by linarith, by linarith⟩
    · exact Or.inr ⟨ht, by linarith [lt_of_not_ge hmid], by linarith⟩
  · rintro (⟨ht, hlo, hhi⟩ | ⟨ht, hlo, hhi⟩) <;>
      exact ⟨ht, by linarith, by linarith⟩

theorem weighted_wide_typeII_of_two_windows {B : ℝ → ℂ} {D : Set ℝ}
    (hB : Continuous B) (hD : MeasurableSet D) {τ b₀ b₁ : ℝ} (hτ : 0 ≤ τ)
    (h₀ : (τ / 4) * (∫ t in (0 : ℝ)..1,
      (lateTypeIIBand B D (τ / 4)).indicator (fun _ => (1 : ℝ)) t) ≤ b₀)
    (h₁ : (2 * τ) * (∫ t in (0 : ℝ)..1,
      (lateTypeIIBand B D (2 * τ)).indicator (fun _ => (1 : ℝ)) t) ≤ b₁) :
    τ * (∫ t in (0 : ℝ)..1, (lateWideTypeIIBand B D τ).indicator (fun _ => (1 : ℝ)) t)
      ≤ 4 * b₀ + b₁ / 2 := by
  let A₀ := lateTypeIIBand B D (τ / 4)
  let A₁ := lateTypeIIBand B D (2 * τ)
  have hA₀ := measurable_lateTypeIIBand hB hD (τ / 4)
  have hA₁ := measurable_lateTypeIIBand hB hD (2 * τ)
  rw [wide_typeII_eq_union hτ]
  change τ * (∫ t in (0 : ℝ)..1, (A₀ ∪ A₁).indicator (fun _ => (1 : ℝ)) t) ≤ _
  have hI₀ := intervalIntegrable_indicatorOne hA₀
  have hI₁ := intervalIntegrable_indicatorOne hA₁
  have hLe := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_indicatorOne (hA₀.union hA₁)) (hI₀.add hI₁)
    (fun t _ => by
      change (A₀ ∪ A₁).indicator (fun _ => (1 : ℝ)) t ≤
        A₀.indicator (fun _ => (1 : ℝ)) t + A₁.indicator (fun _ => (1 : ℝ)) t
      by_cases ht₀ : t ∈ A₀ <;> by_cases ht₁ : t ∈ A₁ <;>
        simp [ht₀, ht₁, Set.mem_union])
  rw [intervalIntegral.integral_add hI₀ hI₁] at hLe
  let I₀ := ∫ t in (0 : ℝ)..1, A₀.indicator (fun _ => (1 : ℝ)) t
  let I₁ := ∫ t in (0 : ℝ)..1, A₁.indicator (fun _ => (1 : ℝ)) t
  change (τ / 4) * I₀ ≤ b₀ at h₀
  change (2 * τ) * I₁ ≤ b₁ at h₁
  calc
    _ ≤ τ * (I₀ + I₁) := mul_le_mul_of_nonneg_left hLe hτ
    _ = 4 * ((τ / 4) * I₀) + ((2 * τ) * I₁) / 2 := by ring
    _ ≤ _ := by linarith only [h₀, h₁]

theorem weighted_typeII_of_three_regions {B : ℝ → ℂ} {D A C : Set ℝ}
    (hB : Continuous B) (hD : MeasurableSet D) (hA : MeasurableSet A) (hC : MeasurableSet C)
    {y b₀ b₁ b₂ : ℝ}
    (h₀ : y * (∫ t in (0 : ℝ)..1,
      (lateTypeIIBand B (D ∩ A) y).indicator (fun _ => (1 : ℝ)) t) ≤ b₀)
    (h₁ : y * (∫ t in (0 : ℝ)..1,
      (lateTypeIIBand B ((D \ A) ∩ C) y).indicator (fun _ => (1 : ℝ)) t) ≤ b₁)
    (h₂ : y * (∫ t in (0 : ℝ)..1,
      (lateTypeIIBand B ((D \ A) \ C) y).indicator (fun _ => (1 : ℝ)) t) ≤ b₂) :
    y * (∫ t in (0 : ℝ)..1, (lateTypeIIBand B D y).indicator (fun _ => (1 : ℝ)) t)
      ≤ b₀ + b₁ + b₂ := by
  let f (D : Set ℝ) := (lateTypeIIBand B D y).indicator (fun _ => (1 : ℝ))
  let A₀ := D ∩ A
  let A₁ := (D \ A) ∩ C
  let A₂ := (D \ A) \ C
  have hSplit : f D = fun t => f A₀ t + f A₁ t + f A₂ t := by
    funext t
    by_cases htD : t ∈ D <;> by_cases htA : t ∈ A <;> by_cases htC : t ∈ C <;>
      by_cases hBand : y / 2 < ‖B t‖^2 ∧ ‖B t‖^2 ≤ 4 * y <;>
      simp [f, A₀, A₁, A₂, lateTypeIIBand, htD, htA, htC, hBand]
  have hI₀ := intervalIntegrable_indicatorOne (measurable_lateTypeIIBand hB (hD.inter hA) y)
  have hI₁ := intervalIntegrable_indicatorOne (measurable_lateTypeIIBand hB ((hD.diff hA).inter hC) y)
  have hI₂ := intervalIntegrable_indicatorOne (measurable_lateTypeIIBand hB ((hD.diff hA).diff hC) y)
  change y * (∫ t in (0 : ℝ)..1, f D t) ≤ _
  rw [hSplit, intervalIntegral.integral_add (hI₀.add hI₁) hI₂,
    intervalIntegral.integral_add hI₀ hI₁, mul_add, mul_add]
  exact add_le_add (add_le_add h₀ h₁) h₂

end GoldbachResonantMajorArc

end

section

open Set Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open PacketWidePrincipal Conjectures.Goldbach.PacketExponentialMoment_aux

noncomputable def lateBudgetUnit (n : ℕ) : ℝ :=
  (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ))^2)

noncomputable def lateMangoldt (n : ℕ) : ℝ → ℂ :=
  lateWeightedValue n (fun k => ArithmeticFunction.vonMangoldt k)

noncomputable def lateRationalModel (n q a : ℕ) (t : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
    poleGeomSum (n + 1) (t - (a : ℝ) / q)

noncomputable def lateArcResidual (n U : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 U,
    ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (poleOwnedArc n U q a ∩ polePacketBand (lateLength n)).indicator
        (fun t => ‖lateMangoldt n t - lateRationalModel n q a t‖^2) t

noncomputable def lateArcPole (n U : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 U,
    ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (poleMask n U ((poleLog n)^4) (lateLength n) q a).indicator
        (poleFunction n q a) t

theorem lateArcResidual_nonneg (n U : ℕ) (t : ℝ) : 0 ≤ lateArcResidual n U t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem lateArcPole_nonneg (n U : ℕ) (t : ℝ) : 0 ≤ lateArcPole n U t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem lateArcResidual_integrable (n U : ℕ) :
    IntervalIntegrable (lateArcResidual n U) volume 0 1 := by
  have isSet (q a : ℕ) : MeasurableSet
      (poleOwnedArc n U q a ∩ polePacketBand (lateLength n)) := by
    apply MeasurableSet.inter
    · exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
    · have hc : Continuous (fun t => cosinePacket (lateLength n) t / (lateLength n : ℝ)) := by
        unfold cosinePacket cosineWave
        fun_prop
      exact (isOpen_lt continuous_const hc).measurableSet
  have isCont (q a : ℕ) : Continuous
      (fun t => ‖lateMangoldt n t - lateRationalModel n q a t‖^2) := by
    have hv : Continuous (lateMangoldt n) := continuous_lateWeightedValue _ _
    have hmodel : Continuous (lateRationalModel n q a) := by
      unfold lateRationalModel poleGeomSum polePhase
      fun_prop
    exact (hv.sub hmodel).norm.pow 2
  have term (q a : ℕ) : IntervalIntegrable
      ((poleOwnedArc n U q a ∩ polePacketBand (lateLength n)).indicator
        (fun t => ‖lateMangoldt n t - lateRationalModel n q a t‖^2)) volume 0 1 :=
    ⟨((isCont q a).intervalIntegrable ..).1.indicator (isSet q a),
      ((isCont q a).intervalIntegrable ..).2.indicator (isSet q a)⟩
  let P := U
  let termFn (q a : ℕ) :=
    (poleOwnedArc n P q a ∩ polePacketBand (lateLength n)).indicator
      (fun t => ‖lateMangoldt n t - lateRationalModel n q a t‖^2)
  have H (q : ℕ) : IntervalIntegrable
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), termFn q a) volume 0 1 :=
    IntervalIntegrable.sum _ (fun a _ => term q a)
  unfold lateArcResidual
  simpa only [termFn, P, Finset.sum_fn] using
    (IntervalIntegrable.sum (Finset.Icc 1 P) (fun q _ => H q))

theorem lateArcPole_integrable (n U : ℕ) :
    IntervalIntegrable (lateArcPole n U) volume 0 1 := by
  let P := U
  let termFn (q a : ℕ) := (poleMask n P ((poleLog n)^4) (lateLength n) q a).indicator
      (poleFunction n q a)
  have H (q : ℕ) : IntervalIntegrable
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), termFn q a) volume 0 1 :=
    IntervalIntegrable.sum _ (fun a _ => poleTerm_integrable ..)
  unfold lateArcPole
  simpa only [termFn, P, Finset.sum_fn] using
    (IntervalIntegrable.sum (Finset.Icc 1 P) (fun q _ => H q))

theorem late_arc_energies_pointwise (n U : ℕ) {t : ℝ} (ht : t ∈ lateMask n)
    (hArc : t ∈ meshArcs n U) :
    ∃ P : ℂ, ‖lateMangoldt n t - P‖^2 ≤ lateArcResidual n U t ∧
      ‖P‖^2 ≤ lateArcPole n U t := by
  obtain ⟨q, a, hq, hQ, ha, hcop, harc⟩ := hArc
  have hRq : q ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨hq, hQ⟩
  have hRa : a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩
  have hband : t ∈ polePacketBand (lateLength n) := by
    have hlo : (lateLength n : ℝ) / 2 < orb g0 (lateLength n) (2 * t) := ht.1
    change (1 / 2 : ℝ) < cosinePacket (lateLength n) t / (lateLength n : ℝ)
    rw [lt_div_iff₀ (show (0 : ℝ) < lateLength n from Nat.cast_pos.mpr
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)))]
    rw [orb_eq_cos_range] at hlo
    change (lateLength n : ℝ) / 2 < cosinePacket (lateLength n) t at hlo
    linarith only [hlo]
  have hAway : t ∉ poleMajorArcs n ((poleLog n)^4) := by
    have hPow : (poleLog n)^4 = (lateArcCap n)^2 := by
      unfold poleLog lateArcCap
      ring
    rw [hPow]
    intro h
    exact ht.2 (Or.inr h)
  let M := lateRationalModel n q a t
  refine ⟨M, ?_, ?_⟩
  · let summand (q a : ℕ) :=
      (poleOwnedArc n U q a ∩ polePacketBand (lateLength n)).indicator
        (fun x => ‖lateMangoldt n x - lateRationalModel n q a x‖^2) t
    have hMem : t ∈ poleOwnedArc n U q a ∩ polePacketBand (lateLength n) :=
      ⟨harc, hband⟩
    have h₀ : ∀ x a, 0 ≤ summand x a := fun _ _ =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    calc
      _ = summand q a := (Set.indicator_of_mem hMem _).symm
      _ ≤ ∑ b ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q), summand q b :=
        Finset.single_le_sum (fun b _ => h₀ q b) hRa
      _ ≤ ∑ x ∈ Finset.Icc 1 U,
          ∑ b ∈ (Finset.range (x+1)).filter (fun a => a.Coprime x), summand x b :=
        Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun b _ => h₀ x b)) hRq
      _ = _ := rfl
  · let summand (q a : ℕ) :=
      (poleMask n U ((poleLog n)^4) (lateLength n) q a).indicator
        (poleFunction n q a) t
    have hMem : t ∈ poleMask n U ((poleLog n)^4) (lateLength n) q a :=
      ⟨harc, hband, hAway⟩
    have h₀ : ∀ x a, 0 ≤ summand x a := fun _ _ =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    calc
      _ = summand q a := (Set.indicator_of_mem hMem _).symm
      _ ≤ ∑ b ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q), summand q b :=
        Finset.single_le_sum (fun b _ => h₀ q b) hRa
      _ ≤ ∑ x ∈ Finset.Icc 1 U,
          ∑ b ∈ (Finset.range (x+1)).filter (fun a => a.Coprime x), summand x b :=
        Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun b _ => h₀ x b)) hRq
      _ = _ := rfl

theorem late_uniform_mangoldt_tight :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, ∀ t : ℝ,
      ‖lateMangoldt n t - LateSpectrum.value n t‖ ≤ Real.sqrt (lateHeight n j) / 1000 := by
  have hLog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [eventually_ge_atTop 1, hLog.eventually_ge_atTop 4000] with n hn hnLog
  intro j t
  change 4000 ≤ Real.log (n : ℝ) at hnLog
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ Real.log (n : ℝ) := (by norm_num : (0 : ℝ) ≤ 4000).trans hnLog
  have hReplace : ‖lateMangoldt n t - LateSpectrum.value n t‖ ≤
      4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
    Conjectures.Goldbach.PacketMangoldtUniformSpectralError n hn t
  have hexp : 4000 * Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ))^2 := by
    nlinarith only [mul_nonneg hl (sub_nonneg.mpr hnLog), hl]
  have hone : (n : ℝ) * (1 + Real.log (n : ℝ))^4 ≤ lateHeight n j := by
    unfold lateHeight
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hSqrt : Real.sqrt ((n : ℝ) * (1 + Real.log (n : ℝ))^4) =
      Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ))^2 := by
    rw [Real.sqrt_mul h0, show (1 + Real.log (n : ℝ))^4 =
      ((1 + Real.log (n : ℝ))^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  refine hReplace.trans ?_
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  calc
    _ = Real.sqrt (n : ℝ) * (4000 * Real.log (n : ℝ)) := by ring
    _ ≤ Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ))^2 :=
      mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
    _ = _ := hSqrt.symm
    _ ≤ _ := Real.sqrt_le_sqrt hone

end GoldbachResonantMajorArc

end

section

/- The shell summation adapts the accepted Taskfeb5639a4748f27d35bcc832
   proof, commit 5a56815 (Apache-2.0), retaining its arbitrary margin. -/

namespace GoldbachResonantMajorArc.WidePoleMargin

open Finset MeasureTheory Filter PacketWidePrincipal
open scoped BigOperators Topology

private def polePairs (P : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 P) ×ˢ (Finset.range (P+1))).filter (fun p => p.2 ≤ p.1 ∧ p.2.Coprime p.1)

private theorem mem_polePairs {P : ℕ} {p : ℕ × ℕ} :
    p ∈ polePairs P ↔ 1 ≤ p.1 ∧ p.1 ≤ P ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1 := by
  simp only [polePairs, mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨h1,hP⟩,_⟩, ha,hc⟩
    exact ⟨h1,hP,ha,hc⟩
  · rintro ⟨h1,hP,ha,hc⟩
    exact ⟨⟨⟨h1,hP⟩,by omega⟩,ha,hc⟩

theorem integral_poleEnergy_eq_sum (n P U L : ℕ) :
    (∫ t in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (poleMask n P U L q a).indicator (poleFunction n q a) t) =
      ∑ p ∈ polePairs P, poleEnergyTerm n P U L p.1 p.2 := by
  have Hi (q : ℕ) : IntervalIntegrable
      (fun t => ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (poleMask n P U L q a).indicator (poleFunction n q a) t) volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum
      ((Finset.range (q+1)).filter (fun a => a.Coprime q))
      (fun a _ => poleTerm_integrable n P U L q a)
  rw [intervalIntegral.integral_finsetSum (fun q _ => Hi q)]
  simp_rw [intervalIntegral.integral_finsetSum (fun a _ => poleTerm_integrable n P U L _ a)]
  rw [polePairs, Finset.sum_filter (fun p : ℕ × ℕ => p.2 ≤ p.1 ∧ p.2.Coprime p.1),
    Finset.sum_product]
  apply sum_congr rfl
  intro q hq
  rw [← Finset.sum_filter]
  have hs : (Finset.range (q+1)).filter (fun a => a.Coprime q) =
      (Finset.range (P+1)).filter (fun a => a ≤ q ∧ a.Coprime q) := by
    ext a
    have hqP := (mem_Icc.mp hq).2
    simp only [mem_filter, mem_range]
    omega
  rw [hs]
  rfl

private theorem two_pow_log_pred_bounds {q : ℕ} (hq : 1 < q) :
    (2:ℕ)^(Nat.log 2 (q-1)) < q ∧ q ≤ 2 * (2:ℕ)^(Nat.log 2 (q-1)) := by
  have hl := Nat.pow_log_le_self 2 (show q-1 ≠ 0 by omega)
  have hr := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q-1)
  rw [pow_succ, mul_comm] at hr
  constructor <;> omega

private theorem squarefreeShell_disjoint (L i j : ℕ) (hij : i ≠ j) :
    Disjoint (squarefreeShell (2^i) L) (squarefreeShell (2^j) L) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hpi,hpi',_⟩ := mem_squarefreeShell.mp hp
  obtain ⟨hpj,hpj',_⟩ := mem_squarefreeShell.mp hq
  rcases lt_or_gt_of_ne hij with h | h
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ, mul_comm] at hle
    omega
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ, mul_comm] at hle
    omega

private theorem poleEnergy_cover (n P u L K b : ℕ) (hL : 0 < L)
    (hK : Nat.log 2 P < K) (hvar : ∀ q a : ℕ, 0 < q →
      ∀ t ∈ poleOwnedArc n P q a,
        |cosinePacket L ((a:ℝ)/q) - cosinePacket L t| ≤ 1/10000) :
    (∑ p ∈ polePairs P, poleEnergyTerm n P (u^4) L p.1 p.2) ≤
      (∑ p ∈ polePairs (2^b), poleEnergyTerm n P (u^4) L p.1 p.2) +
      ∑ h ∈ (Finset.range K).filter (fun h => b ≤ h),
        ∑ p ∈ squarefreeShell (2^h) L, poleEnergyTerm n P (u^4) L p.1 p.2 := by
  classical
  let S := (Finset.range K).filter (fun h => b ≤ h)
  let T := S.biUnion (fun h => squarefreeShell (2^h) L)
  let G := polePairs (2^b) ∪ T
  let E (p : ℕ × ℕ) := poleEnergyTerm n P (u^4) L p.1 p.2
  have hside : Disjoint (polePairs (2^b)) T := by
    apply Finset.disjoint_left.mpr
    intro p hp hpt
    obtain ⟨h,hh,hph⟩ := mem_biUnion.mp hpt
    have hsix : b ≤ h := (mem_filter.mp hh).2
    have hpow : (2:ℕ)^b ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) hsix
    exact (not_lt_of_ge ((mem_polePairs.mp hp).2.1.trans hpow)) (mem_squarefreeShell.mp hph).1
  have hdis : (↑S : Set ℕ).PairwiseDisjoint (fun h => squarefreeShell (2^h) L) :=
    fun i _ j _ hij => squarefreeShell_disjoint L i j hij
  have hzero (p : ℕ × ℕ) (hp : p ∈ polePairs P) (hpG : p ∉ G) : E p = 0 := by
    obtain ⟨hq,hqP,ha,hc⟩ := mem_polePairs.mp hp
    have hlarge : 2^b < p.1 := by
      by_contra! h
      exact hpG (mem_union_left _ (mem_polePairs.mpr ⟨hq,h,ha,hc⟩))
    by_cases hs : Squarefree p.1
    · by_cases hv : cosinePacket L ((p.2 : ℝ)/p.1) ≤ (4999/10000 : ℝ)*(L:ℝ)
      · exact poleEnergyTerm_eq_zero_of_center_small _ _ _ _ _ _ hL (hvar _ _ hq) hv
      · exfalso
        let h := Nat.log 2 (p.1-1)
        have hh1 : b ≤ h := Nat.le_log_of_pow_le (by decide) (by omega)
        have hh2 : h < K := (Nat.log_mono_right (b:=2) (show p.1-1 ≤ P by omega)).trans_lt hK
        have hB : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
        have hd := two_pow_log_pred_bounds (show 1 < p.1 by omega)
        have hal : p.2 < p.1 := by
          by_contra! hbad
          have he : p.2 = p.1 := by omega
          have hc' : p.1.Coprime p.1 := he ▸ hc
          have heq : p.1 = 1 := by simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] using hc'
          omega
        apply hpG
        apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨h, mem_filter.mpr ⟨mem_range.mpr hh2, hh1⟩, mem_squarefreeShell.mpr ?_⟩
        refine ⟨hd.1, hd.2, hal, hc, hs, ?_⟩
        rw [rationalCenter_coe (by omega : p.1 ≠ 0) hc]
        exact lt_of_not_ge hv
    · exact poleEnergyTerm_eq_zero_of_not_squarefree _ _ _ _ _ hs
  calc
    _ = ∑ p ∈ (polePairs P).filter (fun p => p ∈ G), E p := by
      rw [sum_filter]
      exact sum_congr rfl fun p hp => by
        by_cases hh : p ∈ G
        · rw [ite_eq_left hh]
        · rw [ite_eq_right hh]
          exact hzero p hp hh
    _ ≤ ∑ p ∈ G, E p :=
      sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
        (fun p _ _ => poleEnergyTerm_nonneg _ _ _ _ _ _)
    _ = _ := by
      dsimp only [G,T]
      rw [sum_union hside, sum_biUnion hdis]

private theorem poleEnergy_low (n P u L B : ℕ) (hn : 0 < n) (hu : 0 < u)
    (hoffset : ∀ q a : ℕ, 0 < q →
      ∀ t ∈ poleOwnedArc n P q a, |t-(a:ℝ)/q| ≤ 1/2) :
    (∑ p ∈ polePairs B, poleEnergyTerm n P (u^4) L p.1 p.2) ≤
      ((B:ℝ)*(B+1)*(16*Real.pi*B)) * (n:ℝ) * (1/(u:ℝ)^4) := by
  have hcard : (polePairs B).card ≤ B*(B+1) := by
    unfold polePairs
    apply (card_filter_le _ _).trans
    simp [card_product, Nat.card_Icc]
  have hsingle (p : ℕ × ℕ) (hp : p ∈ polePairs B) :
      poleEnergyTerm n P (u^4) L p.1 p.2 ≤ 16*Real.pi*B*(n:ℝ)/(u:ℝ)^4 := by
    obtain ⟨hp₁,hq,ha,hc⟩ := mem_polePairs.mp hp
    have ht := poleEnergyTerm_le (L := L) hn (pow_pos hu 4) hp₁ ha hc (hoffset _ _ hp₁)
    have hqR : (p.1:ℝ) ≤ B := by exact_mod_cast hq
    have hφ : (1:ℝ) ≤ p.1.totient := by exact_mod_cast Nat.totient_pos.mpr hp₁
    have hφSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hφ 2
    have hmin : min (1:ℝ) ((p.1:ℝ)/(↑(u^4):ℝ)) ≤ B/(u:ℝ)^4 := by
      rw [Nat.cast_pow]
      exact (min_le_right ..).trans (div_le_div_of_nonneg_right hqR (by positivity))
    have hminPos : 0 ≤ min (1:ℝ) ((p.1:ℝ)/(↑(u^4):ℝ)) :=
      le_min (by norm_num) (by positivity)
    calc
      _ ≤ 16*Real.pi*(n:ℝ) * min 1 ((p.1:ℝ)/(↑(u^4):ℝ)) / (p.1.totient:ℝ)^2 := ht
      _ ≤ 16*Real.pi*(n:ℝ) * min 1 ((p.1:ℝ)/(↑(u^4):ℝ)) :=
        div_le_self (mul_nonneg (by positivity) hminPos) (by simpa using hφSq)
      _ ≤ 16*Real.pi*(n:ℝ) * (B/(u:ℝ)^4) :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _p ∈ polePairs B, 16*Real.pi*B*(n:ℝ)/(u:ℝ)^4 := sum_le_sum hsingle
    _ = ((polePairs B).card : ℝ) * (16*Real.pi*B*(n:ℝ)/(u:ℝ)^4) := by simp [nsmul_eq_mul]
    _ ≤ ((B:ℝ)*(B+1)) * (16*Real.pi*B*(n:ℝ)/(u:ℝ)^4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

private noncomputable def highShellConstant : ℝ := 128000 * poleCountConstant * (16 * Real.pi)

private theorem poleEnergy_high_shell (n P u L h : ℕ) (hn : 0 < n) (hu : 0 < u)
    (hL : 10000 ≤ L) (hh : 6 ≤ h)
    (hoffset : ∀ q a : ℕ, 0 < q →
      ∀ t ∈ poleOwnedArc n P q a, |t-(a:ℝ)/q| ≤ 1/2)
    (hhalf : ∀ M : ℕ, volume.real (prefixSuperlevel (cosinePacket M) ((M:ℝ)/2)) ≤
      2*(21/25:ℝ)^M) :
    (∑ p ∈ squarefreeShell (2^h) L, poleEnergyTerm n P (u^4) L p.1 p.2) ≤
      highShellConstant * (n:ℝ) *
        (((h:ℝ)+2)^2 * poleCountBeta^(min (2*h-10) (L/10000)) * dyadicDamping u h) := by
  let D : ℕ := 2^h
  let m : ℕ := min (2*h-10) (L/10000)
  let S := squarefreeShell D L
  let V := 16*Real.pi*(n:ℝ) * (((h:ℝ)+2)^2/(D:ℝ)^2) * dyadicDamping u h
  have hm : 0 < m := lt_min (by omega) (by omega)
  have hDR : (0:ℝ) < D := by dsimp [D]; positivity
  have hV : 0 ≤ V := mul_nonneg (by positivity) (dyadicDamping_nonneg _ _)
  have hsingle (p : ℕ × ℕ) (hp : p ∈ S) :
      poleEnergyTerm n P (u^4) L p.1 p.2 ≤ V := by
    obtain ⟨hp₁,hq,ha,hc,_,_⟩ := mem_squarefreeShell.mp hp
    have hpos : 0 < p.1 := by omega
    have hφ : (0:ℝ) < p.1.totient := by exact_mod_cast Nat.totient_pos.mpr hpos
    have hpU : (p.1:ℝ) ≤ (2:ℝ)^(h+1) := by
      rw [pow_succ, mul_comm]
      dsimp [D] at hq
      exact_mod_cast hq
    have hlog : Nat.log 2 p.1 ≤ h+1 := by
      have hlog' := Nat.log_mono_right (b:=2) hq
      rw [mul_comm, ← pow_succ, Nat.log_pow (by decide)] at hlog'
      exact hlog'
    have hratio : 1/(p.1.totient:ℝ)^2 ≤ ((h:ℝ)+2)^2/(D:ℝ)^2 := by
      have htot := totientLogLower p.1 hpos
      have hDq : (D:ℝ) ≤ p.1 := by exact_mod_cast hp₁.le
      have hlogR : (Nat.log 2 p.1:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast hlog
      have hbound : (D:ℝ)/(p.1.totient:ℝ) ≤ (h:ℝ)+2 :=
        (div_le_div_of_nonneg_right hDq hφ.le).trans (htot.trans (by linarith only [hlogR]))
      have hInv : 1/(p.1.totient:ℝ) ≤ ((h:ℝ)+2)/(D:ℝ) := by
        apply (div_le_div_iff₀ hφ hDR).2
        simpa only [one_mul] using (div_le_iff₀ hφ).mp hbound
      simpa only [div_pow, one_pow] using pow_le_pow_left₀ (by positivity) hInv 2
    have hDamp : min (1:ℝ) ((p.1:ℝ)/(↑(u^4):ℝ)) ≤ dyadicDamping u h := by
      apply min_le_min le_rfl
      rw [Nat.cast_pow]
      exact div_le_div_of_nonneg_right hpU (by positivity)
    have hDampPos : 0 ≤ min (1:ℝ) ((p.1:ℝ)/(↑(u^4):ℝ)) :=
      le_min (by norm_num) (by positivity)
    apply (poleEnergyTerm_le hn (pow_pos hu _) hpos ha.le hc (hoffset _ _ hpos)).trans
    dsimp [V]
    rw [show (16*Real.pi*(n:ℝ) * min 1 ((p.1:ℝ)/(↑(u^4):ℝ)) / (p.1.totient:ℝ)^2) =
      (16*Real.pi*(n:ℝ)) * (1/(p.1.totient:ℝ)^2) * min 1 ((p.1:ℝ)/(↑(u^4):ℝ)) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hDamp hDampPos (by positivity)
  have hcard : (S.card:ℝ) ≤ (128000*poleCountConstant)*(D:ℝ)^2*poleCountBeta^m := by
    simpa only [D, S, Nat.cast_pow, Nat.cast_ofNat] using
      squarefreeShell_card_le h L m hh hm (min_le_right ..) (min_le_left ..) hhalf
  calc
    _ ≤ ∑ _p ∈ S, V := sum_le_sum hsingle
    _ = (S.card:ℝ) * V := by simp [nsmul_eq_mul]
    _ ≤ ((128000*poleCountConstant)*(D:ℝ)^2*poleCountBeta^m) * V :=
      mul_le_mul_of_nonneg_right hcard hV
    _ = _ := by
      dsimp only [V, m, highShellConstant]
      field_simp

noncomputable def poleGamma : ℝ := 70710/100000

theorem poleEnergy_eventually_margin {multiplier : ℝ} (hmultiplier : 0 < multiplier) (exponent : ℝ)
    (hExponent : exponent < 1 / 2)
    (hhalf : ∀ M : ℕ, volume.real (prefixSuperlevel (cosinePacket M) ((M:ℝ)/2)) ≤
      2*(21/25:ℝ)^M) :
    ∃ N : ℕ, ∀ n ≥ N,
    (∫ t in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 (poleCutoff exponent n),
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (poleMask n (poleCutoff exponent n) ((poleLog n)^4) (poleLength n) q a).indicator
          (poleFunction n q a) t) ≤
      (n:ℝ)/(multiplier*(1600000*(1+Real.log (n:ℝ))^2)) := by
  have hβ0 : 0 < poleCountBeta := by norm_num [poleCountBeta]
  have hβ1 : poleCountBeta < 1 := by norm_num [poleCountBeta]
  have hγ0 : 0 < poleGamma := by norm_num [poleGamma]
  have hγ1 : poleGamma < 1 := by norm_num [poleGamma]
  have hγ2 : 1 < 2*poleGamma := by norm_num [poleGamma]
  have hβγ : poleCountBeta^2 < poleGamma := by norm_num [poleCountBeta, poleGamma]
  have hγ4 : 4*poleGamma^4 < 1 := by norm_num [poleGamma]
  obtain ⟨C0,hC0,hweighted⟩ := dyadicWeightedRate hβ0 hβ1 hγ1 hγ2 hβγ
  let B : ℕ := 2^6
  let C1 : ℝ := (B:ℝ)*(B+1)*(16*Real.pi*B)
  let C2 : ℝ := highShellConstant*C0
  let C := max C1 C2
  have hCs : 0 < highShellConstant := by unfold highShellConstant poleCountConstant; positivity
  have hC1 : 0 < C1 := by dsimp [C1, B]; positivity
  have hC : 0 < C := hC1.trans_le (le_max_left ..)
  have hrate := poleRate_eventually poleCountBeta poleGamma (multiplier * C) hβ0 hβ1 hγ0 hγ4 (mul_pos hmultiplier hC)
  have hLbig := (tendsto_atTop.1 poleLength_tendsto) 10000
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1, hLbig, pole_ownedArc_targets exponent hExponent, hrate] with n hn hL htargets hrate'
  let P := poleCutoff exponent n
  let u := poleLog n
  let L := poleLength n
  let K := Nat.log 2 n+1
  have hlen0 : 0 < L := poleLength_pos n
  have hK : Nat.log 2 P < K := Nat.lt_succ_of_le (Nat.log_mono_right (poleCutoff_le exponent (by linarith only [hExponent]) n hn))
  have hK' : K ≤ 2*L+4 := by
    have hp : Nat.log 2 n / 2 ≤ L := le_max_right ..
    dsimp [K]
    omega
  have ho (q a : ℕ) (hq : 0 < q) (t : ℝ) (ht : t ∈ poleOwnedArc n P q a) :
      |t-(a:ℝ)/q| ≤ 1/2 := (htargets q a hq t ht).1
  have hv (q a : ℕ) (hq : 0 < q) (t : ℝ) (ht : t ∈ poleOwnedArc n P q a) :
      |cosinePacket L ((a:ℝ)/q)-cosinePacket L t| ≤ 1/10000 := (htargets q a hq t ht).2
  have hcover := poleEnergy_cover n P u L K 6 hlen0 hK hv
  have hlow := poleEnergy_low n P u L B hn (poleLog_pos n) ho
  let W : ℕ → ℝ := fun h =>
    ((h:ℝ)+2)^2 * poleCountBeta^(min (2*h-10) (L/10000)) * dyadicDamping u h
  have hW (h : ℕ) : 0 ≤ W h :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hβ0.le _)) (dyadicDamping_nonneg _ _)
  have hhigh : (∑ h ∈ (Finset.range K).filter (fun h => 6 ≤ h),
      ∑ p ∈ squarefreeShell (2^h) L, poleEnergyTerm n P (u^4) L p.1 p.2) ≤
        C2*(n:ℝ)*(poleGamma^(4 * Nat.log 2 u) + ((L:ℝ)+1)^3 * poleCountBeta^(L/10000)) := by
    calc
      _ ≤ ∑ h ∈ (Finset.range K).filter (fun h => 6 ≤ h), highShellConstant*(n:ℝ)*W h :=
        sum_le_sum fun h hh => poleEnergy_high_shell n P u L h hn (poleLog_pos n)
          hL (mem_filter.mp hh).2 ho hhalf
      _ = highShellConstant*(n:ℝ) *
          (∑ h ∈ (Finset.range K).filter (fun h => 6 ≤ h), W h) := (mul_sum ..).symm
      _ ≤ highShellConstant*(n:ℝ) * (∑ h ∈ Finset.range K, W h) :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun h _ _ => hW h)) (mul_nonneg hCs.le (Nat.cast_nonneg _))
      _ ≤ highShellConstant*(n:ℝ) *
          (C0*(poleGamma^(4 * Nat.log 2 u) + ((L:ℝ)+1)^3 * poleCountBeta^(L/10000))) :=
        mul_le_mul_of_nonneg_left (hweighted u L K (poleLog_pos n) hK')
          (mul_nonneg hCs.le (Nat.cast_nonneg _))
      _ = _ := by dsimp only [C2]; ring
  rw [integral_poleEnergy_eq_sum]
  apply hcover.trans
  apply (add_le_add hlow hhigh).trans
  calc
    _ ≤ C*(n:ℝ)*(1/(u:ℝ)^4) +
        C*(n:ℝ)*(poleGamma^(4 * Nat.log 2 u) + ((L:ℝ)+1)^3 * poleCountBeta^(L/10000)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (Nat.cast_nonneg _)) (by positivity))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (Nat.cast_nonneg _)) (by positivity))
    _ = (C * poleRate poleCountBeta poleGamma n) * (n:ℝ) := by dsimp only [poleRate, u, L]; ring
    _ ≤ _ := by
      have hLog : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
      have hDen : 0 < 1600000 * (1+Real.log (n:ℝ))^2 := by positivity
      apply (le_div_iff₀ (mul_pos hmultiplier hDen)).mpr
      have h := (le_div_iff₀ hDen).mp hrate'
      calc
        _ = (multiplier * C * poleRate poleCountBeta poleGamma n *
            (1600000 * (1 + Real.log (n:ℝ))^2)) * (n:ℝ) := by ring
        _ ≤ _ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)

end GoldbachResonantMajorArc.WidePoleMargin

end

section

open Set Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

noncomputable def lateWideCap (n : ℕ) : ℕ := LateExterior.powerCap n (2 / 5)

noncomputable def lateOutsideWide (n : ℕ) : Set ℝ := lateMask n \ lateFirstExterior n

theorem measurable_lateOutsideWide (n : ℕ) : MeasurableSet (lateOutsideWide n) :=
  (measurable_lateMask n).diff (measurable_meshArcs n _)

theorem lateOutsideWide_subset_exterior {n : ℕ} (hn : 1 ≤ n) :
    lateOutsideWide n ⊆ lateExteriorMask n := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCap : LateExterior.cap n ≤ lateWideCap n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnr (by norm_num))
  rintro t ⟨ht, hOutside⟩
  refine ⟨ht, ?_⟩
  rintro ⟨q, a, hq, hQ, ha, hCop, hDist⟩
  apply hOutside
  exact ⟨q, a, hq, hQ.trans hCap, ha, hCop,
    hDist.trans (div_le_div_of_nonneg_right (by exact_mod_cast hCap) (by positivity))⟩

open PacketWidePrincipal

/- The verified mixed residual covers every wide residual cell and has arbitrary budget. -/
theorem late_wide_residual_eventually :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, lateArcResidual n (lateWideCap n) t) ≤ lateBudgetUnit n / 2 := by
  classical
  obtain ⟨N, hN⟩ := PacketLongPrimeMixedClosure.mixed_residual_with_budget (1 / 3200000 : ℝ) (by norm_num)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  let C := PacketLongPrimeMixedClosure.mixedCap n
  let U := lateWideCap n
  let s (q : ℕ) := (Finset.range (q + 1)).filter (fun a => a.Coprime q)
  let g (q a : ℕ) := (PacketLongPrimeMixedClosure.residualCell n q a).indicator
    (fun t => ‖PacketLongPrimeMixedClosure.vonMangoldtSum n t - PacketLongPrimeMixedClosure.pole n q a t‖^2)
  let f (q a : ℕ) := (poleOwnedArc n U q a ∩ polePacketBand (lateLength n)).indicator
    (fun t => ‖lateMangoldt n t - lateRationalModel n q a t‖^2)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hUC : U ≤ C := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hSub : Finset.Icc 1 U ⊆ Finset.Icc 1 C := fun q hq =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2.trans hUC⟩
  have hV (q a : ℕ) :
      (fun t => ‖PacketLongPrimeMixedClosure.vonMangoldtSum n t -
        PacketLongPrimeMixedClosure.pole n q a t‖^2) =
      (fun t => ‖lateMangoldt n t - lateRationalModel n q a t‖^2) := by
    ext t
    simp only [PacketLongPrimeMixedClosure.pole, lateRationalModel, poleGeomSum, one_mul]
    rfl
  have hW q (hq : q ∈ Finset.Icc 1 U) :
      U ≤ PacketWideContour.enlargedRadiusParameter n q := by
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    have hqU : (q : ℝ) ≤ U := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hU : (U : ℝ) ≤ (n : ℝ)^(2 / 5 : ℝ) := Nat.floor_le (by positivity)
    apply Nat.le_floor
    refine le_min (hU.trans (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))) ?_
    apply (le_div_iff₀ hqR).mpr
    calc
      (U : ℝ) * q ≤ (n : ℝ)^(2 / 5 : ℝ) * (n : ℝ)^(2 / 5 : ℝ) :=
        mul_le_mul hU (hqU.trans hU) hqR.le (by positivity)
      _ = (n : ℝ)^(4 / 5 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      _ ≤ (n : ℝ)^(829 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hMask (q a : ℕ) (hq : q ∈ Finset.Icc 1 U) :
      poleOwnedArc n U q a ∩ polePacketBand (lateLength n) ⊆
        PacketLongPrimeMixedClosure.residualCell n q a := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have hDist : |t - (a : ℝ) / q| ≤ (U : ℝ) / ((q : ℝ) * n) := ht.1
      have hRad : (U : ℝ) ≤ (PacketWideContour.enlargedRadiusParameter n q : ℝ) := by
        exact_mod_cast hW q hq
      exact hDist.trans (div_le_div_of_nonneg_right hRad (by positivity))
    · exact ht.2
  have hg (q a : ℕ) : IntervalIntegrable (g q a) volume 0 1 := by
    have hArc : MeasurableSet (PacketLongPrimeMixedClosure.arcCell n q a) :=
      PacketWideContour.enlargedMixedArc_measurable n q a
    have hCos : MeasurableSet (PacketLongPrimeMixedClosure.cosineMask n) :=
      (isOpen_lt continuous_const ((cosinePacket_continuous (lateLength n)).div_const _)).measurableSet
    have hI : IntervalIntegrable (fun t => ‖lateMangoldt n t - lateRationalModel n q a t‖^2)
        volume 0 1 := by
      have hM : Continuous (lateMangoldt n) := continuous_lateWeightedValue _ _
      have hP : Continuous (lateRationalModel n q a) := by unfold lateRationalModel poleGeomSum polePhase; fun_prop
      exact ((hM.sub hP).norm.pow 2).intervalIntegrable ..
    unfold g
    rw [hV]
    exact ⟨hI.1.indicator (hArc.inter hCos), hI.2.indicator (hArc.inter hCos)⟩
  have hgSum : IntervalIntegrable (fun t => ∑ q ∈ Finset.Icc 1 C, ∑ a ∈ s q, g q a t) volume 0 1 := by
    have hq q : IntervalIntegrable (fun t => ∑ a ∈ s q, g q a t) volume 0 1 := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum (s q) (fun a _ => hg q a)
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.Icc 1 C) (fun q _ => hq q)
  have hPoint (t : ℝ) : lateArcResidual n U t ≤ ∑ q ∈ Finset.Icc 1 C, ∑ a ∈ s q, g q a t := by
    change (∑ q ∈ Finset.Icc 1 U, ∑ a ∈ s q, f q a t) ≤ _
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 U, ∑ a ∈ s q, g q a t := by
        refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a _ => ?_
        by_cases ht : t ∈ poleOwnedArc n U q a ∩ polePacketBand (lateLength n)
        · simp only [f, g, Set.indicator_of_mem ht, Set.indicator_of_mem (hMask q a hq ht)]
          exact congrFun (hV q a) t |>.ge
        · rw [show f q a t = 0 from Set.indicator_of_notMem ht _]
          exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub
        (fun q _ _ => Finset.sum_nonneg (fun a _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
  refine (intervalIntegral.integral_mono_on zero_le_one (lateArcResidual_integrable n U)
    hgSum (fun t _ => hPoint t)).trans ((hN n (by omega)).trans_eq ?_)
  unfold lateBudgetUnit
  have hl : 1 + Real.log (n : ℝ) ≠ 0 := by linarith [Real.log_natCast_nonneg n]
  field_simp [hl] <;> ring


theorem late_wide_pole_eventually :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, lateArcPole n (lateWideCap n) t) ≤ lateBudgetUnit n / 700 := by
  obtain ⟨N, hN⟩ := PacketWidePrincipal.poleEnergy_eventually_with_budget
    (2 / 5) (by norm_num) (1 / 1120000000) (by norm_num) PacketWidePrincipal.verifiedHalfTail
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (hN n hn).trans_eq ?_
  unfold lateBudgetUnit
  have hl : 1 + Real.log (n : ℝ) ≠ 0 := by linarith [Real.log_natCast_nonneg n]
  field_simp [hl] <;> ring

end GoldbachResonantMajorArc

end

section

open Set MeasureTheory
open scoped BigOperators

namespace GoldbachResonantMajorArc

open LateSpectrum

theorem tight_narrow_pointwise {τ : ℝ} (hτ : 0 < τ) {H V P : ℂ}
    (hLarge : (99 / 200 : ℝ)^2 * τ < ‖H‖^2)
    (hError : ‖V - H‖ ≤ Real.sqrt τ / 1000) :
    τ ≤ (22 / 5 : ℝ) * ‖V - P‖^2 + 70 * ‖P‖^2 := by
  let s := Real.sqrt τ
  have hs : 0 < s := Real.sqrt_pos.mpr hτ
  have hsq : s ^ 2 = τ := Real.sq_sqrt hτ.le
  have hH : (99 / 200 : ℝ) * s ≤ ‖H‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg H)).mp
    rw [mul_pow, hsq]
    exact hLarge.le
  have hV := norm_sub_le V (V - H)
  rw [sub_sub_cancel] at hV
  have hVP := norm_add_le (V - P) P
  rw [sub_add_cancel] at hVP
  have hsum : (247 / 500 : ℝ) * s ≤ ‖V - P‖ + ‖P‖ := by
    linarith only [hH, hV, hVP, hError]
  have hSumSq := pow_le_pow_left₀ (by positivity : 0 ≤ (247 / 500 : ℝ) * s) hsum 2
  rw [mul_pow, hsq] at hSumSq
  nlinarith only [hSumSq, sq_nonneg (‖V - P‖ - 16 * ‖P‖),
    sq_nonneg ‖V - P‖, sq_nonneg ‖P‖]

theorem tight_typeII_gate {τ : ℝ} (hτ : 0 < τ) {H V B : ℂ}
    (hLarge : (99 / 200 : ℝ)^2 * τ < ‖H‖^2)
    (hPoint : ‖H‖^2 ≤ (401 / 200 : ℝ)^2 * τ)
    (hMangoldt : ‖V - H‖ ≤ Real.sqrt τ / 1000)
    (hError : ‖V - B‖ ≤ (7 / 50 : ℝ) * Real.sqrt τ) :
    τ / 8 < ‖B‖^2 ∧ ‖B‖^2 ≤ 8 * τ := by
  let s := Real.sqrt τ
  have hs : 0 < s := Real.sqrt_pos.mpr hτ
  have hsq : s^2 = τ := Real.sq_sqrt hτ.le
  have hH : (99 / 200 : ℝ) * s < ‖H‖ := by
    apply (sq_lt_sq₀ (by positivity) (norm_nonneg H)).mp
    rwa [mul_pow, hsq]
  have hH' : ‖H‖ ≤ (401 / 200 : ℝ) * s := by
    apply (sq_le_sq₀ (norm_nonneg H) (by positivity)).mp
    rwa [mul_pow, hsq]
  have hV := norm_add_le (V - H) H
  rw [sub_add_cancel] at hV
  have hB := norm_sub_le V (V - B)
  rw [sub_sub_cancel] at hB
  have hVH := norm_sub_le V (V - H)
  rw [sub_sub_cancel] at hVH
  have hVB := norm_add_le (V - B) B
  rw [sub_add_cancel] at hVB
  have hlo : (177 / 500 : ℝ) * s ≤ ‖B‖ := by
    linarith only [hVH, hVB, hH, hMangoldt, hError]
  have hhi : ‖B‖ ≤ (11 / 5 : ℝ) * s := by
    linarith only [hV, hB, hH', hMangoldt, hError, hs]
  have hloSq := pow_le_pow_left₀ (by positivity : 0 ≤ (177 / 500 : ℝ) * s) hlo 2
  have hhiSq := pow_le_pow_left₀ (norm_nonneg _) hhi 2
  rw [mul_pow, hsq] at hloSq hhiSq
  constructor <;> nlinarith only [hloSq, hhiSq, hτ]

theorem exterior_error_cost {τ : ℝ} (hτ : 0 < τ) {V B : ℂ}
    (hout : (7 / 50 : ℝ) * Real.sqrt τ < ‖V - B‖) :
    τ ≤ (2500 / 49 : ℝ) * ‖V - B‖^2 := by
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (7 / 50 : ℝ) * Real.sqrt τ) hout.le 2
  rw [mul_pow, Real.sq_sqrt hτ.le] at hh
  nlinarith only [hh]

end GoldbachResonantMajorArc

end

section

open Set MeasureTheory
open scoped BigOperators

namespace GoldbachResonantMajorArc

open LateSpectrum

/-- Use the smaller wide-arc residual and the two fixed Type II budgets
on the regions outside the wider arc family. -/
theorem late_tight_wide_budget (n : ℕ) {τ b : ℝ} (hτ : 16777216 ≤ τ)
    (r p e g : ℝ → ℝ)
    (hri : IntervalIntegrable r volume 0 1) (hpi : IntervalIntegrable p volume 0 1)
    (hei : IntervalIntegrable e volume 0 1) (hgi : IntervalIntegrable g volume 0 1)
    (hr : ∀ t, 0 ≤ r t) (hp : ∀ t, 0 ≤ p t) (he : ∀ t, 0 ≤ e t) (hg : ∀ t, 0 ≤ g t)
    (hR : (∫ t in (0 : ℝ)..1, r t) ≤ b / 2)
    (hP : (∫ t in (0 : ℝ)..1, p t) ≤ b / 700)
    (hE : (∫ t in (0 : ℝ)..1, e t) ≤ b / 16)
    (hG : (∫ t in (0 : ℝ)..1, g t) ≤ 9 * b)
    (hBoundary : τ * ((3 * ((lateMaskEndpoints n).card : ℝ)) / (lateMeshSize n : ℝ)) ≤ b / 2)
    (V B : ℝ → ℂ) (away : Set ℝ)
    (hClose : ∀ t ∈ Icc (0 : ℝ) 1, ‖V t - value n t‖ ≤ Real.sqrt τ / 1000)
    (hNarrow : ∀ t ∈ lateMask n, t ∈ Icc (0 : ℝ) 1 → t ∉ away →
      ∃ P : ℂ, ‖V t - P‖^2 ≤ r t ∧ ‖P‖^2 ≤ p t)
    (hExterior : ∀ t ∈ lateMask n, t ∈ Icc (0 : ℝ) 1 → t ∈ away →
      ‖V t - B t‖^2 ≤ e t)
    (hCount : ∀ t ∈ lateMask n, t ∈ Icc (0 : ℝ) 1 → t ∈ away →
      τ / 8 < ‖B t‖^2 → ‖B t‖^2 ≤ 8 * τ → τ ≤ g t) :
    τ * (((lateMeshNodes n τ).ncard : ℝ) / (lateMeshSize n : ℝ)) ≤ 16 * b := by
  let f : ℝ → ℝ := fun t => (22 / 5 : ℝ) * r t + 70 * p t + (2500 / 49 : ℝ) * e t + g t
  have hf : IntervalIntegrable f volume 0 1 :=
    (((hri.const_mul (22 / 5)).add (hpi.const_mul 70)).add (hei.const_mul (2500 / 49))).add hgi
  have hf0 (t : ℝ) : 0 ≤ f t := by
    dsimp only [f]
    linarith [hr t, hp t, he t, hg t]
  have hτ₀ : 0 < τ := by linarith
  have hPoint (t : ℝ) (htD : t ∈ lateMask n) (ht : t ∈ Icc (0 : ℝ) 1)
      (hlo : (99 / 200 : ℝ)^2 * τ < ‖value n t‖^2)
      (hhi : ‖value n t‖^2 ≤ (401 / 200 : ℝ)^2 * τ) : τ ≤ f t := by
    by_cases htA : t ∈ away
    · by_cases hErr : ‖V t - B t‖ ≤ (7 / 50 : ℝ) * Real.sqrt τ
      · obtain ⟨hB₁, hB₂⟩ := tight_typeII_gate hτ₀ hlo hhi (hClose t ht) hErr
        have h := hCount t htD ht htA hB₁ hB₂
        dsimp only [f]
        linarith only [h, hr t, hp t, he t]
      · have h := exterior_error_cost hτ₀ (lt_of_not_ge hErr)
        have hExt := hExterior t htD ht htA
        dsimp only [f]
        linarith only [h, hExt, hr t, hp t, hg t]
    · obtain ⟨P, hRes, hPole⟩ := hNarrow t htD ht htA
      have h := tight_narrow_pointwise (P := P) hτ₀ hlo (hClose t ht)
      dsimp only [f]
      linarith only [h, hRes, hPole, he t, hg t]
  have hMesh := late_grid_tight_reverse_integral n hτ f hf.1 hf0 hPoint
  have hb₀ : 0 ≤ b := by
    have h := (intervalIntegral.integral_nonneg zero_le_one (fun t _ => hr t)).trans hR
    linarith only [h]
  have hIntegral : (∫ t in (0 : ℝ)..1, f t) ≤
      (22 / 5 : ℝ) * (b / 2) + 70 * (b / 700) + (2500 / 49 : ℝ) * (b / 16) + 9 * b := by
    dsimp only [f]
    rw [intervalIntegral.integral_add
      (((hri.const_mul (22 / 5)).add (hpi.const_mul 70)).add (hei.const_mul (2500 / 49))) hgi,
      intervalIntegral.integral_add ((hri.const_mul (22 / 5)).add (hpi.const_mul 70))
        (hei.const_mul (2500 / 49)),
      intervalIntegral.integral_add (hri.const_mul (22 / 5)) (hpi.const_mul 70)]
    simp only [intervalIntegral.integral_const_mul]
    linarith only [hR, hP, hE, hG]
  linarith only [hMesh, hBoundary, hIntegral, hb₀]

end GoldbachResonantMajorArc

end

section

open Set MeasureTheory
open scoped BigOperators

namespace GoldbachResonantMajorArc

open LateSpectrum

private theorem pointwise_narrow_mesh_energy {τ : ℝ} (hτ : 0 < τ) {H V P : ℂ}
    (hLarge : τ / 5 < ‖H‖ ^ 2) (hError : ‖V - H‖ ≤ Real.sqrt τ / 100) :
    τ ≤ 7 * ‖V - P‖ ^ 2 + 28 * ‖P‖ ^ 2 := by
  let s := Real.sqrt τ
  have hs : 0 < s := Real.sqrt_pos.mpr hτ
  have hsq : s ^ 2 = τ := Real.sq_sqrt hτ.le
  have hH : (11 / 25 : ℝ) * s ≤ ‖H‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg H)).mp
    rw [mul_pow, hsq]
    nlinarith only [hLarge, hτ]
  have hV := norm_sub_le V (V - H)
  rw [sub_sub_cancel] at hV
  have hVP := norm_add_le (V - P) P
  rw [sub_add_cancel] at hVP
  have hsum : (43 / 100 : ℝ) * s ≤ ‖V - P‖ + ‖P‖ := by
    linarith only [hH, hV, hVP, hError]
  have hSumSq := pow_le_pow_left₀ (by positivity : 0 ≤ (43 / 100 : ℝ) * s) hsum 2
  rw [mul_pow, hsq] at hSumSq
  nlinarith only [hSumSq, sq_nonneg (‖V - P‖ - 4 * ‖P‖),
    sq_nonneg ‖V - P‖, sq_nonneg ‖P‖]

/-- Separate energy bounds for the residual and pole pay for the widened
sampled band. The rational model has a smaller coefficient than the
residual budget, which leaves room for the finite mesh boundary. -/
theorem late_narrow_mesh_budget (n : ℕ) {τ b : ℝ} (hτ : 1048576 ≤ τ)
    (r p : ℝ → ℝ) (hrI : IntervalIntegrable r volume 0 1)
    (hpI : IntervalIntegrable p volume 0 1) (hr0 : ∀ t, 0 ≤ r t) (hp0 : ∀ t, 0 ≤ p t)
    (hrBound : (∫ t in (0 : ℝ)..1, r t) ≤ b)
    (hpBound : (∫ t in (0 : ℝ)..1, p t) ≤ b / 100)
    (hBoundary : τ * ((3 * ((lateMaskEndpoints n).card : ℝ)) / (lateMeshSize n : ℝ)) ≤ 8 * b)
    (hctl : ∀ t ∈ lateMask n, t ∈ Icc 0 1 →
      τ / 5 < ‖value n t‖^2 → ‖value n t‖^2 ≤ 5 * τ →
      ∃ V P : ℂ, ‖V - value n t‖ ≤ Real.sqrt τ / 100 ∧
        ‖V - P‖^2 ≤ r t ∧ ‖P‖^2 ≤ p t) :
    τ * (((lateMeshNodes n τ).ncard : ℝ) / (lateMeshSize n : ℝ)) ≤ 16 * b := by
  let f : ℝ → ℝ := fun t => 7 * r t + 28 * p t
  have hfi : IntervalIntegrable f volume 0 1 := (hrI.const_mul 7).add (hpI.const_mul 28)
  have hf0 : ∀ t, 0 ≤ f t := fun t => by
    exact add_nonneg (mul_nonneg (by norm_num) (hr0 t)) (mul_nonneg (by norm_num) (hp0 t))
  have hpoint (t : ℝ) (htD : t ∈ lateMask n) (ht : t ∈ Icc 0 1)
      (hl : τ / 5 < ‖value n t‖^2) (hu : ‖value n t‖^2 ≤ 5 * τ) : τ ≤ f t := by
    obtain ⟨V, P, hV, hr, hp⟩ := hctl t htD ht hl hu
    have h := pointwise_narrow_mesh_energy (P := P) (by linarith) hl hV
    dsimp only [f]
    linarith only [h, hr, hp]
  have hMesh := late_grid_reverse_integral n hτ f hfi.1 hf0 hpoint
  have hb0 : 0 ≤ b := (intervalIntegral.integral_nonneg zero_le_one (fun t _ => hr0 t)).trans hrBound
  have hEnergy : (∫ t in (0 : ℝ)..1, f t) ≤ 7 * b + 28 * (b / 100) := by
    dsimp only [f]
    rw [intervalIntegral.integral_add (hrI.const_mul 7) (hpI.const_mul 28)]
    simp only [intervalIntegral.integral_const_mul]
    linarith only [hrBound, hpBound]
  linarith only [hMesh, hBoundary, hEnergy, hb0]

end GoldbachResonantMajorArc

end

section

open Set MeasureTheory
open scoped BigOperators

namespace GoldbachResonantMajorArc

noncomputable def lateWideTypeIIError (n : ℕ) : ℝ → ℝ :=
  (lateOutsideWide n).indicator (fun t => ‖lateMangoldt n t - lateLongPrimeValue n t‖^2)

theorem late_wide_middle_mesh_of_exterior_budgets (n : ℕ) {τ : ℝ} (hτ : 16777216 ≤ τ)
    (hClose : ∀ t, ‖lateMangoldt n t - LateSpectrum.value n t‖ ≤ Real.sqrt τ / 1000)
    (hBoundary : τ * (3 * ((lateMaskEndpoints n).card : ℝ) / (lateMeshSize n : ℝ)) ≤
      lateBudgetUnit n / 2)
    (hR : (∫ t in (0 : ℝ)..1, lateArcResidual n (lateWideCap n) t) ≤ lateBudgetUnit n / 2)
    (hP : (∫ t in (0 : ℝ)..1, lateArcPole n (lateWideCap n) t) ≤ lateBudgetUnit n / 700)
    (hE : (∫ t in (0 : ℝ)..1, lateWideTypeIIError n t) ≤ lateBudgetUnit n / 16)
    (hG : τ * (∫ t in (0 : ℝ)..1,
      (lateWideTypeIIBand (lateLongPrimeValue n) (lateOutsideWide n) τ).indicator
        (fun _ => (1 : ℝ)) t) ≤ 9 * lateBudgetUnit n) :
    τ * (((lateMeshNodes n τ).ncard : ℝ) / (lateMeshSize n : ℝ)) ≤ lateTarget n := by
  let V := lateMangoldt n
  let B := lateLongPrimeValue n
  let E := lateOutsideWide n
  let D := lateWideTypeIIBand B E τ
  let g : ℝ → ℝ := fun t => τ * D.indicator (fun _ => (1 : ℝ)) t
  have hτ₀ : 0 ≤ τ := by linarith
  have hB : Continuous B := continuous_lateWeightedValue _ _
  have hV : Continuous V := continuous_lateWeightedValue _ _
  have hE₀ : MeasurableSet E := measurable_lateOutsideWide n
  have hD : MeasurableSet D := by
    change MeasurableSet (lateWideTypeIIBand B E τ)
    rw [wide_typeII_eq_union hτ₀]
    exact (measurable_lateTypeIIBand hB hE₀ _).union (measurable_lateTypeIIBand hB hE₀ _)
  have hG₀ : IntervalIntegrable g volume 0 1 := by
    have hConst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    exact (show IntervalIntegrable (D.indicator (fun _ => (1 : ℝ))) volume 0 1 from
      ⟨hConst.1.indicator hD, hConst.2.indicator hD⟩).const_mul τ
  have hEInt : IntervalIntegrable (lateWideTypeIIError n) volume 0 1 := by
    have hi : IntervalIntegrable (fun t => ‖V t - B t‖^2) volume 0 1 :=
      ((hV.sub hB).norm.pow 2).intervalIntegrable ..
    exact ⟨hi.1.indicator hE₀, hi.2.indicator hE₀⟩
  have hEPos (t : ℝ) : 0 ≤ lateWideTypeIIError n t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hgPos (t : ℝ) : 0 ≤ g t :=
    mul_nonneg hτ₀ (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hgBd : (∫ t in (0 : ℝ)..1, g t) ≤ 9 * lateBudgetUnit n := by
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul]
    exact hG
  have hMesh := late_tight_wide_budget n hτ
    (lateArcResidual n (lateWideCap n)) (lateArcPole n (lateWideCap n)) (lateWideTypeIIError n) g
    (lateArcResidual_integrable n (lateWideCap n)) (lateArcPole_integrable n (lateWideCap n)) hEInt hG₀
    (lateArcResidual_nonneg n (lateWideCap n)) (lateArcPole_nonneg n (lateWideCap n)) hEPos hgPos hR hP hE hgBd
    hBoundary V B E (fun t _ => hClose t)
    (fun t ht _ htE => late_arc_energies_pointwise n (lateWideCap n) ht (by
      by_contra htArc
      exact htE ⟨ht, htArc⟩))
    (fun t _ _ htE => by
      rw [lateWideTypeIIError, Set.indicator_of_mem htE])
    (fun t _ _ htE h₁ h₂ => by
      unfold g
      rw [Set.indicator_of_mem (show t ∈ D from ⟨htE, h₁, h₂⟩), mul_one])
  refine hMesh.trans_eq ?_
  unfold lateBudgetUnit lateTarget
  have hLog : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
  field_simp [hLog.ne'] <;> ring

end GoldbachResonantMajorArc

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace GoldbachResonantMajorArc

theorem late_grid_top_of_wide_arcs :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (n : ℝ) ^ (1601 / 1000 : ℝ) / 2 ≤ lateHeight n j →
      lateHeight n j * (((lateMeshNodes n (lateHeight n j)).ncard : ℝ) /
        (lateMeshSize n : ℝ)) ≤ lateTarget n := by
  have hBound := late_grid_boundary_eventually (C := 16) (ε := 1 / 3200000)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1048576, late_uniform_mangoldt_tight, hBound,
    late_wide_residual_eventually, late_wide_pole_eventually,
    LateExterior.upper_transition_broad_band_mem_first] with n hn hClose hEdge hR hP hTop
  intro j hj
  let τ := lateHeight n j
  have hnLarge : 1048576 ≤ n := by omega
  have hNr : (1048576 : ℝ) ≤ n := by exact_mod_cast hnLarge
  have hℓ : 1 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
  have hτ : (n : ℝ) ≤ τ := by
    dsimp only [τ, lateHeight]
    have h₂ : (1 : ℝ) ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    have h₃ : (1 : ℝ) ≤ (1 + Real.log (n : ℝ))^4 := one_le_pow₀ hℓ
    calc
      _ ≤ (1 : ℝ) * (n : ℝ) * 1 := by simp
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have hτLarge := hNr.trans hτ
  by_cases hCeil : τ < 16 * (n : ℝ)^2
  · have hUnit : 0 ≤ lateBudgetUnit n := by unfold lateBudgetUnit; positivity
    have hBoundary := hEdge τ (by linarith) hCeil.le
    have hBoundaryUnit : (1 / 3200000 : ℝ) * n / (1 + Real.log (n : ℝ))^2 =
        lateBudgetUnit n / 2 := by
      unfold lateBudgetUnit
      have hLog : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
      field_simp [hLog.ne'] <;> ring
    rw [hBoundaryUnit] at hBoundary
    have hBoundary' : τ *
        ((3 * ((lateMaskEndpoints n).card : ℝ)) / (lateMeshSize n : ℝ)) ≤ 8 * lateBudgetUnit n :=
      hBoundary.trans (by linarith)
    have hP' := hP.trans
      (show lateBudgetUnit n / 700 ≤ lateBudgetUnit n / 100 by linarith)
    have hMesh := late_narrow_mesh_budget n hτLarge
      (lateArcResidual n (lateWideCap n)) (lateArcPole n (lateWideCap n)) (lateArcResidual_integrable n (lateWideCap n))
      (lateArcPole_integrable n (lateWideCap n)) (lateArcResidual_nonneg n (lateWideCap n)) (lateArcPole_nonneg n (lateWideCap n))
      (hR.trans (by linarith)) hP' hBoundary' (fun t htD ht hlo _ => by
        obtain ⟨P, hRes, hPole⟩ := late_arc_energies_pointwise n (lateWideCap n) htD (hTop τ hj t ht hlo)
        exact ⟨lateMangoldt n t, P,
          (hClose j t).trans (by linarith [Real.sqrt_nonneg τ]), hRes, hPole⟩)
    refine hMesh.trans_eq ?_
    unfold lateBudgetUnit lateTarget
    have hLog : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
    field_simp [hLog.ne'] <;> ring
  · have hEmpty : lateMeshNodes n τ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hAbove : τ / 4 < ‖LateSpectrum.value n (lateMeshPoint n b)‖^2 := hb.2.2.1
      have hSq := pow_le_pow_left₀ (norm_nonneg _)
        (LateSpectrum.value_norm_le_twice n (lateMeshPoint n b)) 2
      nlinarith only [hAbove, hSq, le_of_not_gt hCeil]
    change τ * (((lateMeshNodes n τ).ncard : ℝ) / (lateMeshSize n : ℝ)) ≤ lateTarget n
    simp [hEmpty, lateTarget]
    positivity

end GoldbachResonantMajorArc

end

section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

noncomputable def lateOriginalTypeIIError (n : ℕ) : ℝ → ℝ :=
  (lateExteriorMask n).indicator (fun t => ‖lateMangoldt n t - lateLongPrimeValue n t‖^2)

noncomputable def lateTypeIIWindowCost (n : ℕ) (D : Set ℝ) (y : ℝ) : ℝ :=
  y * (∫ t in (0 : ℝ)..1, (lateTypeIIBand (lateLongPrimeValue n) D y).indicator
    (fun _ => (1 : ℝ)) t)

theorem lateOutsideWide_eq_original_diff {n : ℕ} (hn : 1 ≤ n) :
    lateOutsideWide n = lateExteriorMask n \ lateFirstExterior n := by
  ext t
  constructor
  · exact fun h => ⟨lateOutsideWide_subset_exterior hn h, h.2⟩
  · exact fun h => ⟨h.1.1, h.2⟩

private theorem lateWideTypeIIError_le_original {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, lateWideTypeIIError n t) ≤ (∫ t in (0 : ℝ)..1, lateOriginalTypeIIError n t) := by
  let f : ℝ → ℝ := fun t => ‖lateMangoldt n t - lateLongPrimeValue n t‖^2
  have hv : Continuous (lateMangoldt n) := continuous_lateWeightedValue _ _
  have hb : Continuous (lateLongPrimeValue n) := continuous_lateWeightedValue _ _
  have hf : IntervalIntegrable f volume 0 1 := ((hv.sub hb).norm.pow 2).intervalIntegrable ..
  have hWide := measurable_lateOutsideWide n
  have hNarrow : MeasurableSet (lateExteriorMask n) :=
    (measurable_lateMask n).diff (measurable_meshArcs n _)
  change (∫ t in (0 : ℝ)..1, (lateOutsideWide n).indicator f t) ≤
    (∫ t in (0 : ℝ)..1, (lateExteriorMask n).indicator f t)
  apply intervalIntegral.integral_mono_on zero_le_one
    ⟨hf.1.indicator hWide, hf.2.indicator hWide⟩
    ⟨hf.1.indicator hNarrow, hf.2.indicator hNarrow⟩
  intro t _
  by_cases ht : t ∈ lateOutsideWide n
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (lateOutsideWide_subset_exterior hn ht)]
  · rw [Set.indicator_of_notMem ht]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

private theorem lateWideWindow_of_mixed_far (n : ℕ) (y : ℝ)
    (hM : lateTypeIIWindowCost n (lateOutsideWide n ∩ lateMixedArcs n) y ≤ lateBudgetUnit n)
    (hF : lateTypeIIWindowCost n (lateOutsideWide n \ lateMixedArcs n) y ≤ lateBudgetUnit n) :
    lateTypeIIWindowCost n (lateOutsideWide n) y ≤ 2 * lateBudgetUnit n := by
  have hB : Continuous (lateLongPrimeValue n) := continuous_lateWeightedValue _ _
  have hM₀ : y * (∫ t in (0 : ℝ)..1,
      (lateTypeIIBand (lateLongPrimeValue n) (lateOutsideWide n ∩ ∅) y).indicator
        (fun _ => (1 : ℝ)) t) ≤ 0 := by simp [lateTypeIIBand]
  unfold lateTypeIIWindowCost at hM hF ⊢
  have h := weighted_typeII_of_three_regions hB (measurable_lateOutsideWide n)
    (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ)) (measurable_lateMixedArcs n)
    hM₀ (by simpa only [Set.diff_empty] using hM) (by simpa only [Set.diff_empty] using hF)
  simpa only [zero_add, two_mul] using h

private theorem lateHeight_sub_two (n j : ℕ) (hj : 2 ≤ j) :
    lateHeight n (j - 2) = lateHeight n j / 4 := by
  have hPow : (2 : ℝ)^(j - 2) * (2 : ℝ)^2 = 2^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  unfold lateHeight
  rw [← hPow]
  ring

private theorem lateHeight_add_one (n j : ℕ) :
    lateHeight n (j + 1) = 2 * lateHeight n j := by
  simp only [lateHeight, pow_succ]
  ring

/-- Outside the wider arcs only the mixed and far Type II regions are needed.
The shift by two crosses the lower boundary only where the pressure proof
already applies, and the upper boundary lies in the wide-arc range. -/
theorem late_grid_of_remaining_exterior_estimates
    (hErr : ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, lateOriginalTypeIIError n t) ≤ lateBudgetUnit n / 16)
    (hMixed : ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 2601 * lateLength n < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      lateTypeIIWindowCost n (lateOutsideWide n ∩ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n)
    (hFar : ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 2601 * lateLength n < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      lateTypeIIWindowCost n (lateOutsideWide n \ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ,
      lateHeight n j * (((lateMeshNodes n (lateHeight n j)).ncard : ℝ) /
        (lateMeshSize n : ℝ)) ≤ lateTarget n := by
  obtain ⟨NL, hL⟩ := late_grid_of_pressure_lower_transition
  have hEdgeEventual := late_grid_boundary_eventually (C := 16) (ε := 1 / 3200000)
    (by norm_num) (by norm_num)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (max 16777216 NL), late_grid_top_of_wide_arcs,
    late_uniform_mangoldt_tight, hEdgeEventual, late_wide_residual_eventually,
    late_wide_pole_eventually, hErr, hMixed, hFar] with n hn hU hClose hEdge hR hP hE hM hF
  intro he j
  let τ := lateHeight n j
  by_cases hl : 10000 * j ≤ 2601 * lateLength n + 20000
  · exact hL n (by omega) j hl
  by_cases hu : (n : ℝ) ^ (1601 / 1000 : ℝ) / 2 ≤ τ
  · exact hU j hu
  have hn₁ : 1 ≤ n := by omega
  have hnLarge : (16777216 : ℝ) ≤ n := by exact_mod_cast (show 16777216 ≤ n by omega)
  have hℓ : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
  have hτ₀ : (n : ℝ) ≤ τ := by
    dsimp only [τ, lateHeight]
    have h₂ : (1 : ℝ) ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    have h₃ : (1 : ℝ) ≤ (1 + Real.log (n : ℝ))^4 := one_le_pow₀ hℓ
    calc
      _ ≤ (1 : ℝ) * (n : ℝ) * 1 := by simp
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have hτ : 16777216 ≤ τ := hnLarge.trans hτ₀
  have hpow : (n : ℝ) ^ (1601 / 1000 : ℝ) ≤ (n : ℝ)^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁) (by norm_num)
  have hCeil : τ ≤ 16 * (n : ℝ)^2 := by
    linarith only [hpow, lt_of_not_ge hu, sq_nonneg (n : ℝ)]
  have hBoundary : τ * (3 * ((lateMaskEndpoints n).card : ℝ) / (lateMeshSize n : ℝ)) ≤
      lateBudgetUnit n / 2 := by
    refine (hEdge τ (by linarith) hCeil).trans_eq ?_
    unfold lateBudgetUnit
    have hLog : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
    field_simp [hLog.ne'] <;> ring
  have hj₂ : 2 ≤ j := by omega
  have h0 : lateHeight n (j - 2) = τ / 4 := lateHeight_sub_two n j hj₂
  have h1 : lateHeight n (j + 1) = 2 * τ := lateHeight_add_one n j
  have hLow0 : 2601 * lateLength n < 10000 * (j - 2) := by omega
  have hLow1 : 2601 * lateLength n < 10000 * (j + 1) := by omega
  have hUpper0 : lateHeight n (j - 2) < (n : ℝ) ^ (1601 / 1000 : ℝ) := by
    linarith only [h0, lt_of_not_ge hu, hτ]
  have hUpper1 : lateHeight n (j + 1) < (n : ℝ) ^ (1601 / 1000 : ℝ) := by
    linarith only [h1, lt_of_not_ge hu]
  have hBand0 := lateWideWindow_of_mixed_far n _ (hM he (j - 2) hLow0 hUpper0) (hF he _ hLow0 hUpper0)
  have hBand1 := lateWideWindow_of_mixed_far n _ (hM he (j + 1) hLow1 hUpper1) (hF he _ hLow1 hUpper1)
  rw [h0] at hBand0
  rw [h1] at hBand1
  have hWide := weighted_wide_typeII_of_two_windows
    (continuous_lateWeightedValue n (lateLongPrimeWeight n)) (measurable_lateOutsideWide n)
    (show 0 ≤ τ by linarith) hBand0 hBand1
  apply late_wide_middle_mesh_of_exterior_budgets n hτ (hClose j) hBoundary hR hP
    ((lateWideTypeIIError_le_original hn₁).trans hE)
  exact hWide.trans_eq (by ring)

end GoldbachResonantMajorArc

end

section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open LateSpectrum Conjectures.Goldbach.PacketExponentialMoment_aux

private theorem lateMask_eq_frozen_predicate (n : ℕ) :
    lateMask n = {t : ℝ | t ∉ meshArcs n (lateArcCap n) ∧
      (1 / 2 : ℝ) < (∑ j ∈ Finset.range (lateLength n),
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (lateLength n : ℝ) ∧
      t ∉ meshArcs n ((lateArcCap n)^2)} := by
  ext t
  change ((lateLength n : ℝ) / 2 < orb g0 (lateLength n) (2 * t) ∧
    ¬ (t ∈ meshArcs n (lateArcCap n) ∨ t ∈ meshArcs n ((lateArcCap n)^2))) ↔
    (t ∉ meshArcs n (lateArcCap n) ∧
      (1 / 2 : ℝ) < (∑ j ∈ Finset.range (lateLength n),
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (lateLength n : ℝ) ∧
      t ∉ meshArcs n ((lateArcCap n)^2))
  have hpos : (0 : ℝ) < lateLength n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  rw [orb_eq_cos_range, lt_div_iff₀ hpos, show (1 / 2 : ℝ) * lateLength n =
    (lateLength n : ℝ) / 2 by ring]
  tauto

theorem late_error_from_frozen
    (hPublished : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑x4 : ℝ) / ((↑x6 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℝ → Prop := fun (x4 : ℕ) (x5 : ℝ) => (1 / 2 : ℝ) < (∑ x6 ∈ Finset.range (x1 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / (↑(x1 x4) : ℝ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | x7 ∉ x3 x6 (x2 x6) ∧ x4 x6 x7 ∧ x7 ∉ x3 x6 (x2 x6 ^ (2 : ℕ))} \ x3 x6 (x5 x6); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) =>   have x9 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x10 ∈ x8.divisors with x9 < x10 ∧ x9 < x8 / x10, (∑ x11 ∈ x10.divisors with x9 < x11, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℝ)) * if Nat.Prime (x8 / x10) ∧ x7.sqrt < x8 / x10 then Real.log (↑(x8 / x10) : ℝ) else (0 : ℝ); have x8 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℕ → ℝ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x9 x11) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x11 : ℝ) * x10)) : ℂ) * Complex.I); ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x10).indicator (fun (x13 : ℝ) => ‖x8 x10 (⇑ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13 - x8 x10 (x7 x10) x13‖ ^ (2 : ℕ)) x12 ≤ (↑x10 : ℝ) / ((25600000 : ℝ) * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (2 : ℕ))) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, lateOriginalTypeIIError n t) ≤ lateBudgetUnit n / 16 := by
  obtain ⟨N, hN⟩ := hPublished
  filter_upwards [eventually_ge_atTop N] with n hn
  have hBound : (∫ t in (0 : ℝ)..1, lateOriginalTypeIIError n t) ≤
      (n : ℝ) / (25600000 * (1 + Real.log (n : ℝ))^2) := by
    rw [lateOriginalTypeIIError, lateExteriorMask, lateMask_eq_frozen_predicate]
    exact hN n hn
  refine hBound.trans_eq ?_
  unfold lateBudgetUnit
  rw [div_div]
  congr 1
  ring

theorem late_mixed_from_frozen
    (hPublished : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → (ℕ → ℕ) → Set ℝ := fun (x3 x4 : ℕ) (x5 : ℕ → ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x5 x7) : ℝ) / ((↑x7 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => x3 x4 x5 fun (x6 : ℕ) => x5; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x4 x5 (x2 x5) ∧ (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑(x1 x5) : ℝ) ∧ x6 ∉ x4 x5 (x2 x5 ^ (2 : ℕ))} \ x4 x5 ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>   have x8 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x9 ∈ x7.divisors with x8 < x9 ∧ x8 < x7 / x9, (∑ x10 ∈ x9.divisors with x8 < x10, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℝ)) * if Nat.Prime (x7 / x9) ∧ x6.sqrt < x7 / x9 then Real.log (↑(x7 / x9) : ℝ) else (0 : ℝ); have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x7 + (1 : ℕ)), (↑(x6 x7 x9) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * x8)) : ℂ) * Complex.I); ∃ (x8 : ℕ),   ∀ x9 ≥ x8,     Even x9 →       ∀ (x12 : ℕ),         (2601 : ℕ) * x1 x9 < (10000 : ℕ) * x12 →           have x14 : ℝ := (2 : ℝ) ^ x12 * ((↑x9 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (4 : ℕ));           x14 < (↑x9 : ℝ) ^ (1601 / 1000 : ℝ) → x14 * ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), ((x5 x9 ∩ {x17 : ℝ | x14 / (2 : ℝ) < ‖x7 x9 x17‖ ^ (2 : ℕ) ∧ ‖x7 x9 x17‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x14}) \ x4 x9 ⌊(↑x9 : ℝ) ^ (2 / 5 : ℝ)⌋₊ ∩ x3 x9 ⌊(↑x9 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x17 : ℕ) => ⌊Min.min ((↑x9 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x9 : ℝ) ^ (829 / 1000 : ℝ) / (↑x17 : ℝ))⌋₊).indicator (fun (x17 : ℝ) => (1 : ℝ)) x16 ≤ (↑x9 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (2 : ℕ))) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 2601 * lateLength n < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      lateTypeIIWindowCost n (lateOutsideWide n ∩ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n := by
  obtain ⟨N, hN⟩ := hPublished
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  intro he j hLo hHi
  let y := lateHeight n j
  let T : Set ℝ := {t | y / 2 < ‖lateLongPrimeValue n t‖^2 ∧ ‖lateLongPrimeValue n t‖^2 ≤ 4 * y}
  have hShape : lateTypeIIBand (lateLongPrimeValue n) (lateOutsideWide n ∩ lateMixedArcs n) y =
      ((lateExteriorMask n ∩ T) \ lateFirstExterior n) ∩ lateMixedArcs n := by
    rw [lateOutsideWide_eq_original_diff (show 1 ≤ n by omega)]
    ext t
    simp only [lateTypeIIBand, mem_inter_iff, mem_diff, T, mem_setOf_eq]
    tauto
  change y * (∫ t in (0 : ℝ)..1,
    (lateTypeIIBand (lateLongPrimeValue n) (lateOutsideWide n ∩ lateMixedArcs n) y).indicator
      (fun _ => (1 : ℝ)) t) ≤ lateBudgetUnit n
  rw [hShape, lateExteriorMask, lateMask_eq_frozen_predicate]
  exact hN n (by omega) he j hLo hHi

theorem late_far_from_frozen
    (hPublished : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → (ℕ → ℕ) → Set ℝ := fun (x3 x4 : ℕ) (x5 : ℕ → ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x5 x7) : ℝ) / ((↑x7 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => x3 x4 x5 fun (x6 : ℕ) => x5; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x4 x5 (x2 x5) ∧ (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑(x1 x5) : ℝ) ∧ x6 ∉ x4 x5 (x2 x5 ^ (2 : ℕ))} \ x4 x5 ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>   have x8 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x9 ∈ x7.divisors with x8 < x9 ∧ x8 < x7 / x9, (∑ x10 ∈ x9.divisors with x8 < x10, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℝ)) * if Nat.Prime (x7 / x9) ∧ x6.sqrt < x7 / x9 then Real.log (↑(x7 / x9) : ℝ) else (0 : ℝ); have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x7 + (1 : ℕ)), (↑(x6 x7 x9) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * x8)) : ℂ) * Complex.I); ∃ (x8 : ℕ),   ∀ x9 ≥ x8,     Even x9 →       ∀ (x12 : ℕ),         (2601 : ℕ) * x1 x9 < (10000 : ℕ) * x12 →           have x14 : ℝ := (2 : ℝ) ^ x12 * ((↑x9 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (4 : ℕ));           x14 < (↑x9 : ℝ) ^ (1601 / 1000 : ℝ) → x14 * ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (((x5 x9 ∩ {x17 : ℝ | x14 / (2 : ℝ) < ‖x7 x9 x17‖ ^ (2 : ℕ) ∧ ‖x7 x9 x17‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x14}) \ x4 x9 ⌊(↑x9 : ℝ) ^ (2 / 5 : ℝ)⌋₊) \ x3 x9 ⌊(↑x9 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x17 : ℕ) => ⌊Min.min ((↑x9 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x9 : ℝ) ^ (829 / 1000 : ℝ) / (↑x17 : ℝ))⌋₊).indicator (fun (x17 : ℝ) => (1 : ℝ)) x16 ≤ (↑x9 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (2 : ℕ))) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 2601 * lateLength n < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      lateTypeIIWindowCost n (lateOutsideWide n \ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n := by
  obtain ⟨N, hN⟩ := hPublished
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  intro he j hLo hHi
  let y := lateHeight n j
  let T : Set ℝ := {t | y / 2 < ‖lateLongPrimeValue n t‖^2 ∧ ‖lateLongPrimeValue n t‖^2 ≤ 4 * y}
  have hShape : lateTypeIIBand (lateLongPrimeValue n) (lateOutsideWide n \ lateMixedArcs n) y =
      ((lateExteriorMask n ∩ T) \ lateFirstExterior n) \ lateMixedArcs n := by
    rw [lateOutsideWide_eq_original_diff (show 1 ≤ n by omega)]
    ext t
    simp only [lateTypeIIBand, mem_inter_iff, mem_diff, T, mem_setOf_eq]
    tauto
  change y * (∫ t in (0 : ℝ)..1,
    (lateTypeIIBand (lateLongPrimeValue n) (lateOutsideWide n \ lateMixedArcs n) y).indicator
      (fun _ => (1 : ℝ)) t) ≤ lateBudgetUnit n
  rw [hShape, lateExteriorMask, lateMask_eq_frozen_predicate]
  exact hN n (by omega) he j hLo hHi

private theorem lateMask_eq_for_mesh (n : ℕ) :
    lateMask n =
      {t : ℝ | t ∉ meshArcs n (lateArcCap n) ∧
        (1 / 2 : ℝ) < (∑ j ∈ Finset.range (lateLength n),
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (lateLength n : ℝ)} \
        meshArcs n ((lateArcCap n)^2) := by
  rw [lateMask_eq_frozen_predicate]
  ext t
  simp only [mem_setOf_eq, mem_diff]
  tauto

theorem late_frozen_grid_from_frozen_children
    (hErr : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑x4 : ℝ) / ((↑x6 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℝ → Prop := fun (x4 : ℕ) (x5 : ℝ) => (1 / 2 : ℝ) < (∑ x6 ∈ Finset.range (x1 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / (↑(x1 x4) : ℝ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | x7 ∉ x3 x6 (x2 x6) ∧ x4 x6 x7 ∧ x7 ∉ x3 x6 (x2 x6 ^ (2 : ℕ))} \ x3 x6 (x5 x6); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) =>   have x9 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x10 ∈ x8.divisors with x9 < x10 ∧ x9 < x8 / x10, (∑ x11 ∈ x10.divisors with x9 < x11, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℝ)) * if Nat.Prime (x8 / x10) ∧ x7.sqrt < x8 / x10 then Real.log (↑(x8 / x10) : ℝ) else (0 : ℝ); have x8 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℕ → ℝ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x9 x11) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x11 : ℝ) * x10)) : ℂ) * Complex.I); ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x10).indicator (fun (x13 : ℝ) => ‖x8 x10 (⇑ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13 - x8 x10 (x7 x10) x13‖ ^ (2 : ℕ)) x12 ≤ (↑x10 : ℝ) / ((25600000 : ℝ) * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (2 : ℕ)))
    (hMixed : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → (ℕ → ℕ) → Set ℝ := fun (x3 x4 : ℕ) (x5 : ℕ → ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x5 x7) : ℝ) / ((↑x7 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => x3 x4 x5 fun (x6 : ℕ) => x5; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x4 x5 (x2 x5) ∧ (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑(x1 x5) : ℝ) ∧ x6 ∉ x4 x5 (x2 x5 ^ (2 : ℕ))} \ x4 x5 ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>   have x8 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x9 ∈ x7.divisors with x8 < x9 ∧ x8 < x7 / x9, (∑ x10 ∈ x9.divisors with x8 < x10, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℝ)) * if Nat.Prime (x7 / x9) ∧ x6.sqrt < x7 / x9 then Real.log (↑(x7 / x9) : ℝ) else (0 : ℝ); have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x7 + (1 : ℕ)), (↑(x6 x7 x9) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * x8)) : ℂ) * Complex.I); ∃ (x8 : ℕ),   ∀ x9 ≥ x8,     Even x9 →       ∀ (x12 : ℕ),         (2601 : ℕ) * x1 x9 < (10000 : ℕ) * x12 →           have x14 : ℝ := (2 : ℝ) ^ x12 * ((↑x9 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (4 : ℕ));           x14 < (↑x9 : ℝ) ^ (1601 / 1000 : ℝ) → x14 * ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), ((x5 x9 ∩ {x17 : ℝ | x14 / (2 : ℝ) < ‖x7 x9 x17‖ ^ (2 : ℕ) ∧ ‖x7 x9 x17‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x14}) \ x4 x9 ⌊(↑x9 : ℝ) ^ (2 / 5 : ℝ)⌋₊ ∩ x3 x9 ⌊(↑x9 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x17 : ℕ) => ⌊Min.min ((↑x9 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x9 : ℝ) ^ (829 / 1000 : ℝ) / (↑x17 : ℝ))⌋₊).indicator (fun (x17 : ℝ) => (1 : ℝ)) x16 ≤ (↑x9 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (2 : ℕ)))
    (hFar : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → (ℕ → ℕ) → Set ℝ := fun (x3 x4 : ℕ) (x5 : ℕ → ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x5 x7) : ℝ) / ((↑x7 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => x3 x4 x5 fun (x6 : ℕ) => x5; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x4 x5 (x2 x5) ∧ (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑(x1 x5) : ℝ) ∧ x6 ∉ x4 x5 (x2 x5 ^ (2 : ℕ))} \ x4 x5 ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>   have x8 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x9 ∈ x7.divisors with x8 < x9 ∧ x8 < x7 / x9, (∑ x10 ∈ x9.divisors with x8 < x10, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℝ)) * if Nat.Prime (x7 / x9) ∧ x6.sqrt < x7 / x9 then Real.log (↑(x7 / x9) : ℝ) else (0 : ℝ); have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x7 + (1 : ℕ)), (↑(x6 x7 x9) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * x8)) : ℂ) * Complex.I); ∃ (x8 : ℕ),   ∀ x9 ≥ x8,     Even x9 →       ∀ (x12 : ℕ),         (2601 : ℕ) * x1 x9 < (10000 : ℕ) * x12 →           have x14 : ℝ := (2 : ℝ) ^ x12 * ((↑x9 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (4 : ℕ));           x14 < (↑x9 : ℝ) ^ (1601 / 1000 : ℝ) → x14 * ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (((x5 x9 ∩ {x17 : ℝ | x14 / (2 : ℝ) < ‖x7 x9 x17‖ ^ (2 : ℕ) ∧ ‖x7 x9 x17‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x14}) \ x4 x9 ⌊(↑x9 : ℝ) ^ (2 / 5 : ℝ)⌋₊) \ x3 x9 ⌊(↑x9 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x17 : ℕ) => ⌊Min.min ((↑x9 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x9 : ℝ) ^ (829 / 1000 : ℝ) / (↑x17 : ℝ))⌋₊).indicator (fun (x17 : ℝ) => (1 : ℝ)) x16 ≤ (↑x9 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (2 : ℕ))) :
    ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : Set ℝ := {x8 : ℝ | x8 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x9 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑x5} \ x7 (x6 ^ (2 : ℕ));       ∀ (x9 : ℕ),         x5 / (16 : ℕ) ≤ x9 →           x9 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             have x12 : ℝ := (2 : ℝ) ^ x9 * (↑x2 * ((1 : ℝ) + Real.log ↑x2) ^ (4 : ℕ));             have x13 : ℕ → ℝ := fun (x13 : ℕ) => if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ);             have x14 : ℝ → ℝ := fun (x14 : ℝ) => ‖∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x13 x15 - if x15 ^ (3 : ℕ) ≤ x2 then x13 x15 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x15 * x14)) * Complex.I)‖ ^ (2 : ℕ);             have x15 : ℕ := (x2 + (1 : ℕ)) ^ (2 : ℕ);             have x16 : ℕ → ℝ := fun (x16 : ℕ) => ↑x16 / ↑x15;             have x17 : Set ℕ := {x17 : ℕ | x17 < x15 ∧ (∃ x18 ∈ x8, |x18 - x16 x17| ≤ (1 : ℝ) / ↑x15) ∧ x12 / (4 : ℝ) < x14 (x16 x17) ∧ x14 (x16 x17) ≤ (4 : ℝ) * x12};             x12 * (↑x17.ncard / ↑x15) ≤ ↑x2 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x2) ^ (2 : ℕ)) := by
  obtain ⟨N, hN⟩ := late_grid_of_remaining_exterior_estimates
    (late_error_from_frozen hErr) (late_mixed_from_frozen hMixed) (late_far_from_frozen hFar)
  refine ⟨N, ?_⟩
  intro n hn he
  dsimp only
  intro j _ _
  have h := hN n hn he j
  unfold lateHeight lateTarget lateMeshNodes lateMeshPoint lateMeshSize at h
  rw [lateMask_eq_for_mesh] at h
  exact h

end GoldbachResonantMajorArc

end

section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open Conjectures.Goldbach.PacketExponentialMoment_aux

theorem late_frozen_grid_from_far
    (hFar : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → (ℕ → ℕ) → Set ℝ := fun (x3 x4 : ℕ) (x5 : ℕ → ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x5 x7) : ℝ) / ((↑x7 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => x3 x4 x5 fun (x6 : ℕ) => x5; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x4 x5 (x2 x5) ∧ (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑(x1 x5) : ℝ) ∧ x6 ∉ x4 x5 (x2 x5 ^ (2 : ℕ))} \ x4 x5 ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>   have x8 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x9 ∈ x7.divisors with x8 < x9 ∧ x8 < x7 / x9, (∑ x10 ∈ x9.divisors with x8 < x10, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℝ)) * if Nat.Prime (x7 / x9) ∧ x6.sqrt < x7 / x9 then Real.log (↑(x7 / x9) : ℝ) else (0 : ℝ); have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x7 + (1 : ℕ)), (↑(x6 x7 x9) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * x8)) : ℂ) * Complex.I); ∃ (x8 : ℕ),   ∀ x9 ≥ x8,     Even x9 →       ∀ (x12 : ℕ),         (2601 : ℕ) * x1 x9 < (10000 : ℕ) * x12 →           have x14 : ℝ := (2 : ℝ) ^ x12 * ((↑x9 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (4 : ℕ));           x14 < (↑x9 : ℝ) ^ (1601 / 1000 : ℝ) → x14 * ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (((x5 x9 ∩ {x17 : ℝ | x14 / (2 : ℝ) < ‖x7 x9 x17‖ ^ (2 : ℕ) ∧ ‖x7 x9 x17‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x14}) \ x4 x9 ⌊(↑x9 : ℝ) ^ (2 / 5 : ℝ)⌋₊) \ x3 x9 ⌊(↑x9 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x17 : ℕ) => ⌊Min.min ((↑x9 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x9 : ℝ) ^ (829 / 1000 : ℝ) / (↑x17 : ℝ))⌋₊).indicator (fun (x17 : ℝ) => (1 : ℝ)) x16 ≤ (↑x9 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (2 : ℕ))) :
    ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : Set ℝ := {x8 : ℝ | x8 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x9 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑x5} \ x7 (x6 ^ (2 : ℕ));       ∀ (x9 : ℕ),         x5 / (16 : ℕ) ≤ x9 →           x9 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             have x12 : ℝ := (2 : ℝ) ^ x9 * (↑x2 * ((1 : ℝ) + Real.log ↑x2) ^ (4 : ℕ));             have x13 : ℕ → ℝ := fun (x13 : ℕ) => if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ);             have x14 : ℝ → ℝ := fun (x14 : ℝ) => ‖∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x13 x15 - if x15 ^ (3 : ℕ) ≤ x2 then x13 x15 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x15 * x14)) * Complex.I)‖ ^ (2 : ℕ);             have x15 : ℕ := (x2 + (1 : ℕ)) ^ (2 : ℕ);             have x16 : ℕ → ℝ := fun (x16 : ℕ) => ↑x16 / ↑x15;             have x17 : Set ℕ := {x17 : ℕ | x17 < x15 ∧ (∃ x18 ∈ x8, |x18 - x16 x17| ≤ (1 : ℝ) / ↑x15) ∧ x12 / (4 : ℝ) < x14 (x16 x17) ∧ x14 (x16 x17) ≤ (4 : ℝ) * x12};             x12 * (↑x17.ncard / ↑x15) ≤ ↑x2 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x2) ^ (2 : ℕ)) := by
  exact late_frozen_grid_from_frozen_children
    PacketLongPrimeRemainderProof.Conjectures.Cuts.Task9d7ebeec1c1fcebc900d68f7
    Conjectures.Cuts.Task683c4164bdae18eeca65d66e hFar

end GoldbachResonantMajorArc

end


section

open PacketLongPrimeRemainderProof

open Filter Finset Set MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open PacketExteriorGrid PacketShortPrimeProgressions
open Conjectures.Goldbach.PacketExponentialMoment_aux

noncomputable def lateLongCutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊

def lateLongPrimesAtStep (n u s : ℕ) : Finset ℕ :=
  s.divisors.filter fun p => p.Prime ∧ u < p ∧ n.sqrt < p ∧ p ≤ n ∧ s / p ≤ u

/-- The complementary short Möbius divisors, restricted by the product of
the divisor and the long prime. -/
noncomputable def lateLongPrimeShortStride (n D : ℕ) (t : ℝ) : ℂ :=
  ∑ s ∈ Finset.Icc 1 D, ∑ p ∈ lateLongPrimesAtStep n (lateLongCutoff n) s,
    coefficient s p * PacketDyadicKernel.progression s
      (firstIndex (lateLongCutoff n) s p) (length n (lateLongCutoff n) s p) t

private theorem long_step_coefficient_budget {n u s : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    (∑ p ∈ lateLongPrimesAtStep n u s, ‖coefficient s p‖) ≤ Real.log (n : ℝ) := by
  have hTerm (p : ℕ) (hp : p ∈ lateLongPrimesAtStep n u s) :
      ‖coefficient s p‖ ≤ ArithmeticFunction.vonMangoldt p := by
    have hpPrime : p.Prime := (mem_filter.mp hp).2.1
    have hpLog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hMu : |(ArithmeticFunction.moebius (s / p) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s / p)
    rw [coefficient, norm_mul, norm_neg, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hpLog, ArithmeticFunction.vonMangoldt_apply_prime hpPrime]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hMu hpLog
  calc
    _ ≤ ∑ p ∈ lateLongPrimesAtStep n u s, ArithmeticFunction.vonMangoldt p :=
      Finset.sum_le_sum hTerm
    _ ≤ ∑ p ∈ s.divisors, ArithmeticFunction.vonMangoldt p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log (s : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ _ := Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hsn)

/-- A power saving for the short-stride part of the complementary
Möbius-divisor expansion of the long-prime polynomial. -/
theorem late_exterior_long_short_stride_power :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (n : ℝ) ^ (9 / 16 : ℝ) → 2 * D ≤ n →
      (∫ t in (0 : ℝ)..1, (lateExteriorMask n).indicator
        (fun t => ‖lateLongPrimeShortStride n D t‖^2) t)
        ≤ K * (Real.log (n : ℝ))^2 * (1 + Real.log (n : ℝ))^5 *
          (n : ℝ) ^ (1 - PacketExteriorScalarProfile.saving) := by
  obtain ⟨K, hK, hN⟩ := PacketExteriorProfileApplication.eventually_masked_progression_energy_le
    (ι := ℕ) (show (0 : ℝ) ≤ 2 * Real.exp (4 * Real.pi * (13 / 20 : ℝ)) by positivity)
    PacketMediumLowerPressure.resonantGrid_early_tail PacketMediumLowerPressure.resonantGrid_late_tail
  refine ⟨K, hK, ?_⟩
  filter_upwards [hN] with n hn
  intro D hD h2D
  have measurableExterior : MeasurableSet (lateExteriorMask n) :=
    (measurable_lateMask n).diff (measurable_meshArcs n _)
  have hResonant (t : ℝ) (ht : t ∈ lateExteriorMask n) :
      (packetLength n : ℝ) / 2 < dyadicCosineSum (packetLength n) t := by
    have h : (lateLength n : ℝ) / 2 < orb g0 (lateLength n) (2 * t) := ht.1.1
    rw [orb_eq_cos_range] at h
    exact h
  exact hn D (LateExterior.cap n)
    (lateLongPrimesAtStep n (lateLongCutoff n))
    (firstIndex (lateLongCutoff n)) (length n (lateLongCutoff n))
    coefficient (Real.log (n : ℝ)) (lateExteriorMask n) hD h2D rfl
    (Real.log_natCast_nonneg n) measurableExterior (fun _ ht => ht.2) hResonant
    (fun s _ p _ => length_le n _ s p)
    (fun s hs => long_step_coefficient_budget (Finset.mem_Icc.mp hs).1
      ((Finset.mem_Icc.mp hs).2.trans (show D ≤ n by omega)))

/- This numerical absorption follows Task9d7ebeec1c1fcebc900d68f7 (Apache-2.0). -/
private theorem late_log_power_bound (K ε δ : ℝ) (hK : 0 ≤ K)
    (hε : 0 < ε) (hδ : 0 < δ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * (1 + Real.log (n : ℝ))^d ≤ ε * (n : ℝ)^δ := by
  let c : ℝ := ε / ((K+1) * (2:ℝ)^d)
  have hc : 0 < c := by unfold c; positivity
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) hδ).comp_tendsto hNat).bound hc
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1 : ℝ)
  filter_upwards [hLog, hPower] with n hn hpower
  have hn' : (1:ℝ) ≤ Real.log (n:ℝ) := hn
  have hp : Real.log (n : ℝ)^d ≤ c*(n : ℝ)^δ := by
    have hall : |Real.log (n : ℝ)^(d:ℝ)| ≤ c*(n : ℝ)^δ := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) δ)] using hpower
    rw [Real.rpow_natCast] at hall
    exact (le_abs_self _).trans hall
  calc
    _ ≤ K * ((2:ℝ) * Real.log (n:ℝ))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith only [hn']) d) hK
    _ = K * (2:ℝ)^d * Real.log (n:ℝ)^d := by rw [mul_pow, mul_assoc]
    _ ≤ (K+1) * (2:ℝ)^d * Real.log (n:ℝ)^d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+1) (by positivity)) (by positivity)
    _ ≤ (K+1) * (2:ℝ)^d * (c*(n:ℝ)^δ) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      dsimp only [c]
      field_simp [show K+1 ≠ 0 by positivity] <;> ring

/-- The polylogarithmic loss is absorbed by the strict progression power saving. -/
theorem late_exterior_long_short_stride_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (n : ℝ) ^ (9 / 16 : ℝ) → 2 * D ≤ n →
      (∫ t in (0 : ℝ)..1, (lateExteriorMask n).indicator
        (fun t => ‖lateLongPrimeShortStride n D t‖^2) t)
        ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  obtain ⟨K, hK, hE⟩ := late_exterior_long_short_stride_power
  let δ := PacketExteriorScalarProfile.saving
  have hδ : 0 < δ := by norm_num [δ, PacketExteriorScalarProfile.saving]
  filter_upwards [hE, late_log_power_bound K ε δ hK.le hε hδ 9,
    eventually_ge_atTop (1 : ℕ)] with n he hl hn
  intro D hD hD'
  let L := 1 + Real.log (n : ℝ)
  have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hL : 0 < L := by dsimp [L]; positivity
  have hLogL : Real.log (n : ℝ) ≤ L := by dsimp [L]; linarith
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply (le_div_iff₀ (show 0 < L^2 by positivity)).mpr
  calc
    _ ≤ (K * (Real.log (n : ℝ))^2 * L^5 * (n : ℝ)^(1 - δ)) * L^2 :=
      mul_le_mul_of_nonneg_right (he D hD hD') (by positivity)
    _ ≤ (K * L^2 * L^5 * (n : ℝ)^(1 - δ)) * L^2 := by gcongr
    _ = K * L^9 * (n : ℝ)^(1 - δ) := by ring
    _ ≤ (ε * (n : ℝ)^δ) * (n : ℝ)^(1 - δ) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hnR, show δ + (1 - δ) = (1 : ℝ) by ring, Real.rpow_one]

end GoldbachResonantMajorArc

end

section

open PacketLongPrimeRemainderProof

open Finset
open scoped BigOperators

namespace GoldbachResonantMajorArc

open PacketShortPrimeSpectrum (tail phase)

private def longPrimes (n u : ℕ) : Finset ℕ := (Finset.Ioc (max u n.sqrt) n).filter Nat.Prime

/- The finite hyperbola reindexing adapts the accepted small-prime
progression identities in Task9d7ebeec1c1fcebc900d68f7, commit 8804be38
(Apache-2.0), to the complementary long prime range. -/

private theorem long_step_reindex {A : Type*} [AddCommMonoid A] (n u : ℕ) (F : ℕ → ℕ → A) :
    (∑ p ∈ longPrimes n u, ∑ d ∈ Finset.Icc 1 u, F (d * p) p) =
      ∑ s ∈ Finset.Icc 1 (u * n), ∑ p ∈ lateLongPrimesAtStep n u s, F s p := by
  classical
  simp only [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun a : Σ _ : ℕ, ℕ => (⟨a.2 * a.1, a.1⟩ : Σ _ : ℕ, ℕ))
    (fun a : Σ _ : ℕ, ℕ => (⟨a.2, a.1 / a.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨p, d⟩ h
    obtain ⟨hp, hd⟩ := mem_sigma.mp h
    obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
    obtain ⟨hpLo, hpN⟩ := mem_Ioc.mp hpI
    obtain ⟨hpU, hpLarge⟩ := max_lt_iff.mp hpLo
    obtain ⟨hd₀, hdU⟩ := Finset.mem_Icc.mp hd
    have hp₀ := hpPrime.pos
    refine mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd₀ hp₀, Nat.mul_le_mul hdU hpN⟩, ?_⟩
    unfold lateLongPrimesAtStep
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨d, Nat.mul_comm _ _⟩, (Nat.mul_pos hd₀ hp₀).ne'⟩,
      hpPrime, hpU, hpLarge, hpN, by simpa [Nat.mul_div_cancel d hp₀] using hdU⟩
  · rintro ⟨s, p⟩ h
    obtain ⟨_, hp⟩ := mem_sigma.mp h
    obtain ⟨hpD, hpPrime, hpU, hpLarge, hpN, hpS⟩ := mem_filter.mp hp
    obtain ⟨hps, hs₀⟩ := Nat.mem_divisors.mp hpD
    have hpLE := Nat.le_of_dvd (Nat.pos_of_ne_zero hs₀) hps
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨max_lt_iff.mpr ⟨hpU, hpLarge⟩, hpN⟩, hpPrime⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hpLE hpPrime.pos, hpS⟩⟩
  · rintro ⟨p,d⟩ h
    have hp := (mem_filter.mp (mem_sigma.mp h).1).2
    change (⟨p, (d*p)/p⟩ : Σ _ : ℕ, ℕ) = ⟨p,d⟩
    rw [Nat.mul_div_cancel _ hp.pos]
  · rintro ⟨s,p⟩ h
    have hpD := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp h).2).1).1
    change (⟨(s/p)*p,p⟩ : Σ _ : ℕ, ℕ) = ⟨s,p⟩
    rw [Nat.div_mul_cancel hpD]
  · intro _ _
    rfl

private noncomputable def longHyperbolaSum (n u : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ longPrimes n u, (Real.log (p : ℝ) : ℂ) *
    ∑ a ∈ Finset.Ioc u (n / p), tail u a * phase (a * p) t

private theorem tail_eq_neg_short {U a : ℕ} (hU : 1 ≤ U) (ha : U < a) :
    tail U a = -(∑ d ∈ a.divisors.filter (fun d => d ≤ U), (ArithmeticFunction.moebius d : ℂ)) := by
  classical
  have hane : a ≠ 1 := by omega
  have hz : ∑ d ∈ a.divisors, ArithmeticFunction.moebius d = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne hane]
  have hzC : (∑ d ∈ a.divisors, (ArithmeticFunction.moebius d : ℂ)) = 0 := by exact_mod_cast hz
  have h := sum_filter_add_sum_filter_not (a.divisors) (fun d => U < d) (fun d => (ArithmeticFunction.moebius d:ℂ))
  simp only [not_lt] at h
  rw [hzC] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem divisor_tail_reindex (N U : ℕ) (hU : 1 ≤ U) (f : ℕ → ℂ) :
    (∑ a ∈ Ioc U N, tail U a * f a) =
      ∑ d ∈ Finset.Icc 1 U, (-(ArithmeticFunction.moebius d : ℂ)) * ∑ k ∈ Ioc (U/d) (N/d), f (d*k) := by
  classical
  let H := fun a d => if U < a ∧ d ≤ U then (-(ArithmeticFunction.moebius d:ℂ)) * f a else 0
  have hLeft :
      (∑ a ∈ Ioc U N, tail U a * f a) = ∑ a ∈ Finset.Icc 1 N, ∑ d ∈ a.divisors, H a d := by
    have hs : (Finset.Icc 1 N).filter (fun a => U<a) = Ioc U N := by
      ext a
      simp only [mem_filter,Finset.mem_Icc,mem_Ioc]
      omega
    rw [←hs,sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha : U < a
    · rw [if_pos ha,tail_eq_neg_short hU ha,neg_mul,Finset.sum_mul,← sum_neg_distrib]
      simp only [H,ha,true_and,← sum_filter,neg_mul]
    · simp [H,ha]
  rw [hLeft,PacketShortPrimeProgressions.divisor_sum_eq_nested]
  have hInner (d : ℕ) (hd : d ∈ Finset.Icc 1 N) :
      (∑ k ∈ Finset.Icc 1 (N/d), H (d*k) d) =
        if d≤U then (-(ArithmeticFunction.moebius d:ℂ)) * (∑ k ∈ Ioc (U/d) (N/d), f (d*k)) else 0 := by
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    by_cases hdu : d≤U
    · have hCompare (k : ℕ) : U < d*k ↔ U/d < k := by
        rw [Nat.mul_comm d k]
        exact (Nat.div_lt_iff_lt_mul hd0).symm
      have hs : (Finset.Icc 1 (N/d)).filter (fun k => U/d<k) = Ioc (U/d) (N/d) := by
        ext k
        constructor
        · intro hk
          obtain ⟨hkI,hkU⟩ := mem_filter.mp hk
          exact mem_Ioc.mpr ⟨hkU,(Finset.mem_Icc.mp hkI).2⟩
        · intro hk
          obtain ⟨hkU,hkN⟩ := mem_Ioc.mp hk
          exact mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.zero_le (U/d)).trans_lt hkU,hkN⟩,hkU⟩
      simp only [H,hdu,and_true,hCompare,if_pos,Finset.mul_sum]
      rw [←sum_filter,hs]
    · simp [H,hdu]
  rw [sum_congr rfl hInner,← sum_filter]
  have hsub : (Finset.Icc 1 N).filter (fun d => d≤U) ⊆ Finset.Icc 1 U := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  refine sum_subset hsub (fun d hU' hN' => ?_)
  have hlarge : N < d := by
    simp only [mem_filter,Finset.mem_Icc] at hN' hU'
    omega
  simp [Nat.div_eq_of_lt hlarge]

private theorem interval_translate {A : Type*} [AddCommMonoid A] (a b : ℕ) (f : ℕ → A) :
    (∑ k ∈ Ioc a b, f k) = ∑ j ∈ range (b-a), f (a+1+j) := by
  classical
  apply Finset.sum_nbij' (fun k => k-(a+1)) (fun j => a+1+j)
  · intro k hk
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hk
    exact mem_range.mpr (by omega)
  · intro j hj
    have h := mem_range.mp hj
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro k hk
    have h := (mem_Ioc.mp hk).1
    omega
  · intro j _
    omega
  · intro k hk
    have h := (mem_Ioc.mp hk).1
    congr 1
    omega

theorem longHyperbolaSum_eq_progressions (n U : ℕ) (hU : 1 ≤ U) (t : ℝ) :
    longHyperbolaSum n U t = ∑ s ∈ Finset.Icc 1 (U*n),
      ∑ p ∈ lateLongPrimesAtStep n U s,
        PacketShortPrimeProgressions.coefficient s p *
        PacketDyadicKernel.progression s (PacketShortPrimeProgressions.firstIndex U s p)
          (PacketShortPrimeProgressions.length n U s p) t := by
  classical
  let F := fun s p =>
    PacketShortPrimeProgressions.coefficient s p *
      ∑ k ∈ Ioc (U/(s/p)) (n/s), phase (s*k) t
  have hp (p : ℕ) (hp : p ∈ longPrimes n U) : 0 < p :=
    (mem_filter.mp hp).2.pos
  have hExpand :
      longHyperbolaSum n U t =
        ∑ p ∈ longPrimes n U,
          ∑ d ∈ Finset.Icc 1 U, F (d*p) p := by
    unfold longHyperbolaSum
    apply sum_congr rfl
    intro p hp'
    rw [divisor_tail_reindex (n/p) U hU (fun a => phase (a*p) t),Finset.mul_sum]
    apply sum_congr rfl
    intro d _
    dsimp [F,PacketShortPrimeProgressions.coefficient]
    rw [Nat.mul_div_cancel d (hp p hp'),Nat.div_div_eq_div_mul,Nat.mul_comm p d]
    have hsum :
        (∑ k ∈ Ioc (U/d) (n/(d*p)), phase (d*k*p) t) =
          ∑ k ∈ Ioc (U/d) (n/(d*p)), phase (d*p*k) t := by
      apply sum_congr rfl
      intro k _
      have hs : d*k*p = d*p*k := by ac_rfl
      rw [hs]
    rw [hsum]
    ring
  rw [hExpand,long_step_reindex n U F]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro p _
  dsimp [F,PacketShortPrimeProgressions.firstIndex,PacketShortPrimeProgressions.length]
  congr 1
  rw [interval_translate]
  unfold PacketDyadicKernel.progression
  apply sum_congr rfl
  intro j _
  unfold phase
  congr 1
  push_cast
  ring


noncomputable def longCoefficient (n U m : ℕ) : ℂ :=
  ∑ a ∈ m.divisors.filter (fun a => U < a ∧ m/a ∈ longPrimes n U),
    tail U a * (Real.log ((m/a:ℕ):ℝ):ℂ)

/-- The long-prime hyperbola agrees with the divisor coefficients in
the ordinary-length exponential sum. -/
theorem longHyperbolaSum_eq_divisor_spectrum (n U : ℕ) (t : ℝ) :
    longHyperbolaSum n U t =
      ∑ m ∈ Finset.Icc 1 n, longCoefficient n U m * phase m t := by
  classical
  let primes := longPrimes n U
  let F := fun m p =>
    if U < m/p ∧ p ∈ primes then tail U (m/p) * (Real.log (p:ℝ):ℂ) * phase m t else 0
  have hPrimes : (Finset.Icc 1 n).filter (fun p => p ∈ primes) = primes := by
    ext p
    simp only [mem_filter,Finset.mem_Icc,and_iff_right_iff_imp]
    intro hp
    have hi := mem_Ioc.mp (mem_filter.mp hp).1
    exact ⟨by have := hi.1; omega,hi.2⟩
  have hLeft : longHyperbolaSum n U t =
      ∑ p ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 (n/p), F (p*a) p := by
    change (∑ p ∈ primes, (Real.log (p:ℝ):ℂ) * ∑ a ∈ Ioc U (n/p),
        tail U a * phase (a*p) t) = _
    rw [←hPrimes,sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hP : p ∈ primes
    · rw [if_pos hP]
      have hp0 : 0 < p := (Finset.mem_Icc.mp hp).1
      have hA : (Finset.Icc 1 (n/p)).filter (fun a => U<a) = Ioc U (n/p) := by
        ext a
        simp only [mem_filter,Finset.mem_Icc,mem_Ioc]
        omega
      rw [Finset.mul_sum,←hA,sum_filter]
      apply sum_congr rfl
      intro a _
      dsimp [F]
      rw [Nat.mul_div_cancel_left _ hp0]
      by_cases ha : U<a
      · simp only [ha,hP,and_self,if_true]
        rw [Nat.mul_comm a p]
        ring
      · simp [ha]
    · simp [hP,F]
  rw [hLeft,← PacketShortPrimeProgressions.divisor_sum_eq_nested n F]
  apply sum_congr rfl
  intro m hm
  have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [← Nat.sum_div_divisors m (F m)]
  unfold longCoefficient
  rw [Finset.sum_mul,sum_filter]
  apply sum_congr rfl
  intro a ha
  have hda := (Nat.mem_divisors.mp ha).1
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hda hm0
  have hq0 := Nat.div_pos (Nat.le_of_dvd hm0 hda) ha0
  have hback : m/(m/a) = a := calc
    _ = (a*(m/a))/(m/a) := by rw [Nat.mul_div_cancel' hda]
    _ = _ := Nat.mul_div_cancel _ hq0
  simp only [F,hback,primes]

theorem late_long_prime_full_progression_identity (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    lateLongPrimeValue n t = lateLongPrimeShortStride n (lateLongCutoff n * n) t := by
  let u := lateLongCutoff n
  have hU : 1 ≤ u := by
    change 1 ≤ ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    exact Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have hExpand : longHyperbolaSum n u t = lateLongPrimeShortStride n (u * n) t :=
    longHyperbolaSum_eq_progressions n u hU t
  rw [← hExpand, longHyperbolaSum_eq_divisor_spectrum]
  have hRange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m
    simp only [mem_range, mem_insert, Finset.mem_Icc]
    omega
  have hZero : lateLongPrimeWeight n 0 = 0 := by simp [lateLongPrimeWeight]
  unfold lateLongPrimeValue lateWeightedValue
  rw [hRange, Finset.sum_insert (by simp), hZero, Complex.ofReal_zero, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro m hm
  have hmN := (Finset.mem_Icc.mp hm).2
  have hCoeff : (lateLongPrimeWeight n m : ℂ) = longCoefficient n u m := by
    unfold lateLongPrimeWeight longCoefficient
    change (↑(∑ d ∈ m.divisors with u < d ∧ u < m / d,
      (∑ a ∈ d.divisors with u < a, (ArithmeticFunction.moebius a : ℝ)) *
        if (m / d).Prime ∧ n.sqrt < m / d then Real.log (m / d : ℕ) else 0) : ℂ) = _
    rw [Complex.ofReal_sum, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    have hpN : m / d ≤ n := (Nat.div_le_self _ _).trans hmN
    have hP : m / d ∈ longPrimes n u ↔ u < m / d ∧ n.sqrt < m / d ∧ (m / d).Prime := by
      simp only [longPrimes, mem_filter, mem_Ioc, max_lt_iff]
      tauto
    by_cases hd : u < d <;> by_cases hu : u < m / d <;>
      by_cases hp : (m / d).Prime ∧ n.sqrt < m / d <;>
      simp [hd, hu, hp, hP, tail, Complex.ofReal_sum, and_comm]
  rw [hCoeff]
  simp only [phase, mul_assoc]

noncomputable def lateLongPrimeLongStride (n D : ℕ) (t : ℝ) : ℂ :=
  ∑ s ∈ Finset.Ioc D (lateLongCutoff n * n),
    ∑ p ∈ lateLongPrimesAtStep n (lateLongCutoff n) s,
      PacketShortPrimeProgressions.coefficient s p * PacketDyadicKernel.progression s
        (PacketShortPrimeProgressions.firstIndex (lateLongCutoff n) s p)
        (PacketShortPrimeProgressions.length n (lateLongCutoff n) s p) t

theorem late_long_prime_split_stride (n D : ℕ) (hn : 1 ≤ n)
    (hD : D ≤ lateLongCutoff n * n) (t : ℝ) :
    lateLongPrimeValue n t = lateLongPrimeShortStride n D t + lateLongPrimeLongStride n D t := by
  let U := lateLongCutoff n
  change D ≤ U*n at hD
  have hlo : (Finset.Icc 1 (U*n)).filter (fun s => s ≤ D) = Finset.Icc 1 D := by
    ext s
    simp only [mem_filter, Finset.mem_Icc]
    omega
  have hhi : (Finset.Icc 1 (U*n)).filter (fun s => ¬ s ≤ D) = Finset.Ioc D (U*n) := by
    ext s
    simp only [mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [late_long_prime_full_progression_identity n hn]
  unfold lateLongPrimeShortStride lateLongPrimeLongStride
  rw [← hlo, ← hhi, Finset.sum_filter_add_sum_filter_not]

end GoldbachResonantMajorArc

end

section

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open Conjectures.Goldbach.PacketExponentialMoment_aux

theorem long_prime_stride_gt_typeI_cap {n a p : ℕ} (hn : 0 < n)
    (ha : ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ < a) (hp : n.sqrt < p) :
    (n : ℝ) ^ (9 / 16 : ℝ) < ((a * p : ℕ) : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have haR : (n : ℝ) ^ (1 / 16 : ℝ) < a :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Nat.succ_le_of_lt ha))
  have hpR : Real.sqrt (n : ℝ) < p := by
    apply (Real.sqrt_lt hnR.le (Nat.cast_nonneg _)).mpr
    exact_mod_cast Nat.sqrt_lt'.mp hp
  rw [Nat.cast_mul]
  calc
    _ = (n : ℝ) ^ (1 / 16 : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnR]
      norm_num
    _ < (a : ℝ) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right haR (Real.sqrt_pos.mpr hnR)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpR.le (Nat.cast_nonneg _)

private theorem charge_far_high_to_replacement {y : ℝ} (hy : 0 < y) {H V B : ℂ}
    (hH : ‖H‖^2 ≤ y / 16) (hClose : ‖V - H‖ ≤ Real.sqrt y / 1000)
    (hB : y / 2 < ‖B‖^2) : y ≤ 16 * ‖V - B‖^2 := by
  let s := Real.sqrt y
  have hs : 0 < s := Real.sqrt_pos.mpr hy
  have hs2 : s^2 = y := Real.sq_sqrt hy.le
  have h₀ : ‖H‖ ≤ s / 4 := by
    apply (sq_le_sq₀ (norm_nonneg H) (by positivity)).mp
    rw [div_pow, hs2]
    norm_num at hH ⊢
    exact hH
  have h₁ : (7 / 10 : ℝ) * s < ‖B‖ := by
    apply (sq_lt_sq₀ (by positivity) (norm_nonneg B)).mp
    rw [mul_pow, hs2]
    linarith only [hB, hy]
  have hv := norm_add_le (V - H) H
  have hb := norm_sub_le V (V - B)
  rw [sub_add_cancel] at hv
  rw [sub_sub_cancel] at hb
  have h₂ : s / 4 ≤ ‖V - B‖ := by
    linarith only [h₀, h₁, hClose, hv, hb, hs]
  have hs₂ := pow_le_pow_left₀ (by positivity : 0 ≤ s / 4) h₂ 2
  rw [div_pow, hs2] at hs₂
  linarith only [hs₂]

/-- Beyond the Vaughan power threshold the actual frozen Type II far window
is paid for by the accepted Mangoldt replacement energy. -/
theorem late_far_upper_window {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (n : ℝ) ^ (8 / 5 + δ) ≤ lateHeight n j →
      lateTypeIIWindowCost n (lateOutsideWide n \ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n := by
  have hPower : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop
  have hOutside := LateExterior.eventually_exterior_power_of_cap
    (σ := 2 / 5) (α := 4 / 5) (δ := δ / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
  have hReplacement := late_error_from_frozen PacketLongPrimeRemainderProof.Conjectures.Cuts.Task9d7ebeec1c1fcebc900d68f7
  filter_upwards [eventually_ge_atTop 1, hPower.eventually_ge_atTop 16, hOutside,
    hReplacement, late_uniform_mangoldt_tight] with n hn hSaving hOff hRepl hClose
  intro j hj
  let y := lateHeight n j
  let A := lateOutsideWide n \ lateMixedArcs n
  let D := lateTypeIIBand (lateLongPrimeValue n) A y
  let f : ℝ → ℝ := fun t => ‖lateMangoldt n t - lateLongPrimeValue n t‖^2
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hy : 0 < y := (Real.rpow_pos_of_pos hn₀ _).trans_le hj
  have hb : Continuous (lateLongPrimeValue n) := continuous_lateWeightedValue _ _
  have hv : Continuous (lateMangoldt n) := continuous_lateWeightedValue _ _
  have hf : IntervalIntegrable f volume 0 1 := ((hv.sub hb).norm.pow 2).intervalIntegrable ..
  have hD : MeasurableSet D := measurable_lateTypeIIBand hb
    ((measurable_lateOutsideWide n).diff (measurable_lateMixedArcs n)) y
  have hExt : MeasurableSet (lateExteriorMask n) :=
    (measurable_lateMask n).diff (measurable_meshArcs n _)
  have hInt : IntervalIntegrable (fun t => y * D.indicator (fun _ => (1 : ℝ)) t) volume 0 1 := by
    have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    exact (show IntervalIntegrable (D.indicator (fun _ => (1 : ℝ))) volume 0 1 from
      ⟨hOne.1.indicator hD, hOne.2.indicator hD⟩).const_mul y
  have hE0 : IntervalIntegrable ((lateExteriorMask n).indicator f) volume 0 1 :=
    ⟨hf.1.indicator hExt, hf.2.indicator hExt⟩
  have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      y * D.indicator (fun _ => (1 : ℝ)) t ≤
        16 * (lateExteriorMask n).indicator f t := by
    by_cases h : t ∈ D
    · have hWide : t ∈ lateOutsideWide n := h.1.1
      have hExt' := lateOutsideWide_subset_exterior hn hWide
      have hPowerBound : ‖LateSpectrum.value n t‖^2 ≤ (n : ℝ) ^ (2 * (4 / 5) + δ / 2 : ℝ) :=
        hOff t ht hWide.2
      have hScale : 16 * (n : ℝ) ^ (2 * (4 / 5) + δ / 2 : ℝ) ≤ y := by
        calc
          _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (2 * (4 / 5) + δ / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hSaving (by positivity)
          _ = (n : ℝ) ^ (8 / 5 + δ) := by rw [← Real.rpow_add hn₀]; congr 1; ring
          _ ≤ y := hj
      have hSmall : ‖LateSpectrum.value n t‖^2 ≤ y / 16 := by linarith only [hPowerBound, hScale]
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hExt', mul_one]
      exact charge_far_high_to_replacement hy hSmall (hClose j t) h.2.1
    · rw [Set.indicator_of_notMem h, mul_zero]
      exact mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  change y * (∫ t in (0 : ℝ)..1, D.indicator (fun _ => (1 : ℝ)) t) ≤ lateBudgetUnit n
  calc
    _ = ∫ t in (0 : ℝ)..1, y * D.indicator (fun _ => (1 : ℝ)) t :=
      (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ t in (0 : ℝ)..1, 16 * (lateExteriorMask n).indicator f t :=
      intervalIntegral.integral_mono_on zero_le_one hInt (hE0.const_mul 16) hBound
    _ = 16 * (∫ t in (0 : ℝ)..1, lateOriginalTypeIIError n t) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by linarith only [hRepl]

theorem late_far_lower_window :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 10000 * j ≤ 2601 * lateLength n + 20000 →
      lateTypeIIWindowCost n (lateOutsideWide n \ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n := by
  obtain ⟨N, hN⟩ := LatePressure.strip_for_subset (K := 1600000) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro j hj
  let A := lateOutsideWide n \ lateMixedArcs n
  let D := lateTypeIIBand (lateLongPrimeValue n) A (lateHeight n j)
  have hD : MeasurableSet D :=
    measurable_lateTypeIIBand (continuous_lateWeightedValue _ _)
      ((measurable_lateOutsideWide n).diff (measurable_lateMixedArcs n)) _
  have hShape (t : ℝ) (ht : t ∈ D) :
      (lateLength n : ℝ) / 2 <
        ∑ i ∈ Finset.range (lateLength n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (i + 1) * t) := by
    rw [← orb_eq_cos_range]
    have hMask : t ∈ lateMask n := ht.1.1.1
    exact hMask.1
  exact hN n hn j hj D hD hShape

theorem late_far_window_of_interior {δ : ℝ} (hδ : 0 < δ)
    (hInterior : ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ,
      2601 * lateLength n + 20000 < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (8 / 5 + δ) →
      lateTypeIIWindowCost n (lateOutsideWide n \ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 2601 * lateLength n < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      lateTypeIIWindowCost n (lateOutsideWide n \ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n := by
  filter_upwards [late_far_lower_window, late_far_upper_window hδ, hInterior] with n hLow hHigh hMid
  intro he j _ _
  by_cases hl : 10000 * j ≤ 2601 * lateLength n + 20000
  · exact hLow j hl
  by_cases hh : (n : ℝ) ^ (8 / 5 + δ) ≤ lateHeight n j
  · exact hHigh j hh
  exact hMid he j (lt_of_not_ge hl) (lt_of_not_ge hh)

end GoldbachResonantMajorArc

end

section

open PacketLongPrimeRemainderProof

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

private theorem long_stride_gate {y : ℝ} (hy : 0 < y) {A B : ℂ}
    (hLow : y / 2 < ‖A + B‖^2) (hHigh : ‖A + B‖^2 ≤ 4 * y)
    (hA : ‖A‖^2 ≤ y / 32) : y / 4 < ‖B‖^2 ∧ ‖B‖^2 ≤ 5 * y := by
  let s := Real.sqrt y
  have hs : 0 < s := Real.sqrt_pos.2 hy
  have hsq : s^2 = y := Real.sq_sqrt hy.le
  have ha : ‖A‖ ≤ s / 5 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [div_pow, hsq]
    linarith only [hA, hy]
  have hab₀ : (7 / 10 : ℝ) * s < ‖A + B‖ := by
    apply (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, hsq]
    linarith only [hLow, hy]
  have hab₁ : ‖A + B‖ ≤ 2 * s := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, hsq]
    norm_num
    exact hHigh
  have hLo := norm_add_le A B
  have hHi := norm_sub_le (A + B) A
  rw [add_sub_cancel_left] at hHi
  have hb₀ : s / 2 < ‖B‖ := by linarith only [ha, hab₀, hLo]
  have hb₁ : ‖B‖ ≤ (11 / 5 : ℝ) * s := by linarith only [ha, hab₁, hHi]
  constructor
  · have hh := (sq_lt_sq₀ (by positivity : 0 ≤ s / 2) (norm_nonneg B)).mpr hb₀
    rw [div_pow, hsq] at hh
    linarith only [hh]
  · have hh := pow_le_pow_left₀ (norm_nonneg B) hb₁ 2
    rw [mul_pow, hsq] at hh
    linarith only [hh, hy]

noncomputable def lateFarRegion (n : ℕ) : Set ℝ := lateOutsideWide n \ lateMixedArcs n

noncomputable def lateFarLongStrideBand (n D : ℕ) (y : ℝ) : Set ℝ :=
  lateFarRegion n ∩ {t | y / 4 < ‖lateLongPrimeLongStride n D t‖^2 ∧
    ‖lateLongPrimeLongStride n D t‖^2 ≤ 5 * y}

theorem late_far_window_of_long_stride (n D : ℕ) (hn : 1 ≤ n)
    (hD : D ≤ lateLongCutoff n * n) {y : ℝ} (hy : 0 < y)
    (hShort : (∫ t in (0 : ℝ)..1, (lateExteriorMask n).indicator
      (fun t => ‖lateLongPrimeShortStride n D t‖^2) t) ≤ lateBudgetUnit n / 64)
    (hLong : y * (∫ t in (0 : ℝ)..1, (lateFarLongStrideBand n D y).indicator
      (fun _ => (1 : ℝ)) t) ≤ lateBudgetUnit n / 2) :
    lateTypeIIWindowCost n (lateFarRegion n) y ≤ lateBudgetUnit n := by
  let S := lateLongPrimeShortStride n D
  let T := lateLongPrimeLongStride n D
  let P := lateTypeIIBand (lateLongPrimeValue n) (lateFarRegion n) y
  let Q := lateFarLongStrideBand n D y
  let sEnergy (t : ℝ) := (lateExteriorMask n).indicator (fun x => ‖S x‖^2) t
  have hFar : MeasurableSet (lateFarRegion n) :=
    (measurable_lateOutsideWide n).diff (measurable_lateMixedArcs n)
  have hExterior : MeasurableSet (lateExteriorMask n) :=
    (measurable_lateMask n).diff (measurable_meshArcs n _)
  have hS : Continuous S := by
    unfold S lateLongPrimeShortStride PacketDyadicKernel.progression
    fun_prop
  have hT : Continuous T := by
    unfold T lateLongPrimeLongStride PacketDyadicKernel.progression
    fun_prop
  have hP : MeasurableSet P := measurable_lateTypeIIBand
    (continuous_lateWeightedValue _ _) hFar y
  have hQ : MeasurableSet Q :=
    hFar.inter ((isOpen_lt continuous_const (hT.norm.pow 2)).measurableSet.inter
      (isClosed_le (hT.norm.pow 2) continuous_const).measurableSet)
  have hI {U : Set ℝ} (hU : MeasurableSet U) :
      IntervalIntegrable (fun t => y * U.indicator (fun _ => (1 : ℝ)) t) volume 0 1 := by
    have hh : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    exact (show IntervalIntegrable (U.indicator (fun _ => (1 : ℝ))) volume 0 1 from
      ⟨hh.1.indicator hU, hh.2.indicator hU⟩).const_mul y
  have hsI : IntervalIntegrable sEnergy volume 0 1 := by
    have hh : IntervalIntegrable (fun t : ℝ => ‖S t‖^2) volume 0 1 :=
      (hS.norm.pow 2).intervalIntegrable ..
    exact ⟨hh.1.indicator hExterior, hh.2.indicator hExterior⟩
  have hp (t : ℝ) :
      y * P.indicator (fun _ => (1 : ℝ)) t ≤
        32 * sEnergy t + y * Q.indicator (fun _ => (1 : ℝ)) t := by
    have hs₀ : 0 ≤ sEnergy t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hq₀ : 0 ≤ Q.indicator (fun _ => (1 : ℝ)) t :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases ht : t ∈ P
    · rw [Set.indicator_of_mem ht, mul_one]
      by_cases hs : ‖S t‖^2 ≤ y / 32
      · have hB := late_long_prime_split_stride n D hn hD t
        obtain ⟨hlo, hhi⟩ := ht.2
        rw [hB] at hlo hhi
        have hBand := long_stride_gate hy hlo hhi hs
        have htQ : t ∈ Q := ⟨ht.1, hBand⟩
        rw [Set.indicator_of_mem htQ, mul_one]
        linarith only [hs₀]
      · have htE : t ∈ lateExteriorMask n := lateOutsideWide_subset_exterior hn ht.1.1
        have hCharge := lt_of_not_ge hs
        have hyq := mul_nonneg hy.le hq₀
        unfold sEnergy
        rw [Set.indicator_of_mem htE]
        linarith only [hCharge, hyq]
    · rw [Set.indicator_of_notMem ht, mul_zero]
      exact add_nonneg (mul_nonneg (by norm_num) hs₀) (mul_nonneg hy.le hq₀)
  have hEstimate := intervalIntegral.integral_mono_on zero_le_one (hI hP)
    ((hsI.const_mul 32).add (hI hQ)) (fun t _ => hp t)
  rw [intervalIntegral.integral_add (hsI.const_mul 32) (hI hQ)] at hEstimate
  simp only [intervalIntegral.integral_const_mul] at hEstimate
  change y * (∫ t in (0 : ℝ)..1, P.indicator (fun _ => (1 : ℝ)) t) ≤ lateBudgetUnit n
  linarith only [hEstimate, hShort, hLong]

noncomputable def lateStrideCap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (9 / 16 : ℝ)⌋₊

/-- The original far estimate follows from the long-stride contribution on
the remaining interior heights. -/
theorem late_far_window_from_remaining_long_strides {δ : ℝ} (hδ : 0 < δ)
    (hRemainder : ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ,
      2601 * lateLength n + 20000 < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (8 / 5 + δ) →
      lateHeight n j * (∫ t in (0 : ℝ)..1, (lateFarLongStrideBand n (lateStrideCap n)
        (lateHeight n j)).indicator (fun _ => (1 : ℝ)) t) ≤ lateBudgetUnit n / 2) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 2601 * lateLength n < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      lateTypeIIWindowCost n (lateOutsideWide n \ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n := by
  apply late_far_window_of_interior hδ
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp hNat).eventually_ge_atTop 2
  have hSlice := late_exterior_long_short_stride_small (ε := 1 / 102400000) (by norm_num)
  filter_upwards [hRemainder, hSlice, hPower, eventually_ge_atTop 1] with n hR hS hP hn
  intro he j hj hY
  let D := lateStrideCap n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hu₁ : 1 ≤ lateLongCutoff n :=
    Nat.le_floor (Real.one_le_rpow hnR (by norm_num))
  have hD : (D : ℝ) ≤ (n : ℝ) ^ (9 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hD2R : 2 * (D : ℝ) ≤ n := by
    calc
      _ ≤ 2 * (n : ℝ) ^ (9 / 16 : ℝ) := mul_le_mul_of_nonneg_left hD (by norm_num)
      _ ≤ (n : ℝ) ^ (7 / 16 : ℝ) * (n : ℝ) ^ (9 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_right hP (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  have hD2 : 2 * D ≤ n := by exact_mod_cast hD2R
  have hDRange : D ≤ lateLongCutoff n * n :=
    (show D ≤ n by omega).trans (by simpa only [one_mul] using Nat.mul_le_mul_right n hu₁)
  have hy : 0 < lateHeight n j := by
    unfold lateHeight
    positivity
  refine late_far_window_of_long_stride n D hn hDRange hy ?_ (hR he j hj hY)
  apply (hS D hD hD2).trans_eq
  unfold lateBudgetUnit
  have hLog : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
  field_simp [hLog.ne'] <;> ring

end GoldbachResonantMajorArc

end

section

namespace GoldbachResonantMajorArc

private theorem sum_integer_powers_two (k : ℕ) :
    (∑ j ∈ Finset.range k, (2 : ℤ) ^ j) = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [Finset.sum_range_succ, hk, pow_succ]
    omega

/-- A signed sum with digits in `{-1,0,1}` stays below the next dyadic place. -/
theorem abs_signed_dyadic_sum_le (e : ℕ → ℤ) (k : ℕ)
    (h : ∀ j < k, |e j| ≤ 1) :
    |∑ j ∈ Finset.range k, e j * (2 : ℤ) ^ j| ≤ 2 ^ k - 1 := by
  calc
    _ ≤ ∑ j ∈ Finset.range k, |e j * (2 : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range k, (2 : ℤ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ j)]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (h j (Finset.mem_range.mp hj))
          (by positivity : (0 : ℤ) ≤ 2 ^ j)
    _ = _ := sum_integer_powers_two k

/-- In the Fourier expansion on the dyadic grid, the highest nonzero digit cannot cancel. -/
theorem signed_dyadic_sum_ne_zero (e : ℕ → ℤ) (k : ℕ)
    (h : ∀ j < k, |e j| ≤ 1) (hk : |e k| = 1) :
    (∑ j ∈ Finset.range (k + 1), e j * (2 : ℤ) ^ j) ≠ 0 := by
  intro hz
  rw [Finset.sum_range_succ] at hz
  have hEq : (∑ j ∈ Finset.range k, e j * (2 : ℤ) ^ j) = -(e k * (2 : ℤ) ^ k) := by
    omega
  have hLower := abs_signed_dyadic_sum_le e k h
  rw [hEq, abs_neg, abs_mul, hk, one_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ k)] at hLower
  omega

/-- A nonempty signed dyadic Fourier mode does not vanish on the larger residue grid. -/
theorem signed_dyadic_sum_zmod_ne_zero (e : ℕ → ℤ) (k m : ℕ)
    (he : ∀ j < k, |e j| ≤ 1) (hs : ∃ j < k, e j ≠ 0)
    (hm : (2 : ℤ) ^ k ≤ (m : ℤ)) :
    ((∑ j ∈ Finset.range k, e j * (2 : ℤ) ^ j : ℤ) : ZMod m) ≠ 0 := by
  have hnz : (∑ j ∈ Finset.range k, e j * (2 : ℤ) ^ j) ≠ 0 := by
    clear hm
    induction k with
    | zero => obtain ⟨j, hj, _⟩ := hs; omega
    | succ k ih =>
      have hprev (j : ℕ) (hj : j < k) : |e j| ≤ 1 := he j (by omega)
      by_cases hk : e k = 0
      · rw [Finset.sum_range_succ, hk, zero_mul, add_zero]
        apply ih hprev
        obtain ⟨j, hj, hne⟩ := hs
        refine ⟨j, ?_, hne⟩
        by_contra hj'
        have hjk : j = k := by omega
        exact hne (hjk.symm ▸ hk)
      · have hmax := he k (by omega)
        have hpos := abs_pos.mpr hk
        exact signed_dyadic_sum_ne_zero e k hprev (by omega)
  intro hz
  obtain ⟨d, hmul⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hd : d ≠ 0 := by
    intro hz'
    exact hnz (by simpa only [hz', mul_zero] using hmul)
  have hunit : (1 : ℤ) ≤ |d| := by have hp := abs_pos.mpr hd; omega
  have hmpos : (0 : ℤ) ≤ m := Int.natCast_nonneg _
  have hlarge : (m : ℤ) ≤ |∑ j ∈ Finset.range k, e j * (2 : ℤ) ^ j| := by
    rw [hmul, abs_mul, abs_of_nonneg hmpos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit hmpos
  have hsmall := abs_signed_dyadic_sum_le e k he
  omega

private def digit (d : Fin 3) : ℤ := (d.val : ℤ) - 1

private def digitWeight (z : ℂ) (d : Fin 3) : ℂ := if d = 1 then 1 else z

private def frequency {k m : ℕ} (e : Fin k → Fin 3) : ZMod m :=
  ∑ i : Fin k, (digit (e i) : ZMod m) * (2 : ZMod m) ^ i.val

private theorem frequency_ne_zero {k m : ℕ} (hm : (2 : ℤ) ^ k ≤ (m : ℤ))
    {e : Fin k → Fin 3} (he : e ≠ fun _ => 1) : (frequency e : ZMod m) ≠ 0 := by
  let d (j : ℕ) : ℤ := if hj : j < k then digit (e ⟨j, hj⟩) else 0
  have hd (j : ℕ) (hj : j < k) : |d j| ≤ 1 := by
    simp only [d, dite_eq_left hj, digit, abs_le]
    have h := (e ⟨j, hj⟩).isLt
    omega
  have hs : ∃ j < k, d j ≠ 0 := by
    by_contra hn
    apply he
    funext i
    apply Fin.ext
    have hzero : d i.val = 0 := by
      by_contra hi
      exact hn ⟨i.val, i.isLt, hi⟩
    simp only [d, dite_eq_left i.isLt, digit] at hzero
    change ((e i).val : ℤ) - 1 = 0 at hzero
    change (e i).val = 1
    omega
  have hsum : (∑ i : Fin k, digit (e i) * (2 : ℤ) ^ i.val) =
      ∑ j ∈ Finset.range k, d j * (2 : ℤ) ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => by simp [d, i.isLt])
  unfold frequency
  exact_mod_cast hsum ▸ signed_dyadic_sum_zmod_ne_zero d k m hd hs hm

private theorem char_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (χ : AddChar A M) (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

private theorem complex_scaled_grid_moment {k m : ℕ} [NeZero m] (a : ZMod m)
    (ha : ∀ e : Fin k → Fin 3, e ≠ (fun _ => 1) → a * frequency e ≠ 0) (z : ℂ) :
    (∑ b : ZMod m, ∏ i : Fin k,
      (1 + z * (ZMod.stdAddChar (a * (2 : ZMod m) ^ i.val * b) +
        ZMod.stdAddChar (-(a * (2 : ZMod m) ^ i.val * b))))) = (m : ℂ) := by
  classical
  let f (b : ZMod m) (i : Fin k) (d : Fin 3) : ℂ :=
    digitWeight z d * ZMod.stdAddChar ((digit d : ZMod m) * a * (2 : ZMod m) ^ i.val * b)
  have hfactor (b : ZMod m) (i : Fin k) :
      (∑ d : Fin 3, f b i d) =
        1 + z * (ZMod.stdAddChar (a * (2 : ZMod m) ^ i.val * b) +
          ZMod.stdAddChar (-(a * (2 : ZMod m) ^ i.val * b))) := by
    rw [Fin.sum_univ_three]
    norm_num [f, digit, digitWeight, AddChar.map_zero_eq_one]
    ring
  simp only [← hfactor, Fintype.prod_sum]
  rw [Finset.sum_comm]
  have hweight (e : Fin k → Fin 3) :
      (∑ b : ZMod m, ∏ i : Fin k, f b i (e i)) =
        (∏ i : Fin k, digitWeight z (e i)) *
          (if a * frequency e = 0 then (m : ℂ) else 0) := by
    have hp (b : ZMod m) :
        (∏ i : Fin k, f b i (e i)) =
          (∏ i : Fin k, digitWeight z (e i)) * ZMod.stdAddChar (b * (a * frequency e)) := by
      simp only [f, Finset.prod_mul_distrib, ← char_sum_eq_prod, frequency, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp only [hp, ← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m),
      ZMod.card]
    by_cases he : a * frequency e = 0 <;> simp [he]
  simp only [hweight]
  rw [Finset.sum_eq_single (fun _ : Fin k => (1 : Fin 3))]
  · simp [digit, digitWeight, frequency]
  · intro e _ he
    rw [ite_eq_right (ha e he), mul_zero]
  · simp

private theorem scaled_grid_moment {k m : ℕ} [NeZero m] (a : ℕ)
    (ha : ∀ e : Fin k → Fin 3, e ≠ (fun _ => 1) → (a : ZMod m) * frequency e ≠ 0) (c : ℝ) :
    (∑ b : ZMod m, ∏ i ∈ Finset.range k,
      (1 + c * Real.cos (2 * Real.pi * a * (2 : ℝ) ^ i * (b.val : ℝ) / m))) = (m : ℝ) := by
  let θ (b : ZMod m) (i : Fin k) : ℝ :=
    2 * Real.pi * a * (2 : ℝ) ^ i.val * (b.val : ℝ) / m
  have hfactor (b : ZMod m) (i : Fin k) :
      (1 + (c : ℂ) * (Real.cos (θ b i) : ℂ)) =
        1 + (c : ℂ) / 2 * (ZMod.stdAddChar ((a : ZMod m) * (2 : ZMod m) ^ i.val * b) +
          ZMod.stdAddChar (-((a : ZMod m) * (2 : ZMod m) ^ i.val * b))) := by
    have hcast : ((((a : ℤ) * (2 : ℤ) ^ i.val * (b.val : ℤ)) : ℤ) : ZMod m) =
        (a : ZMod m) * (2 : ZMod m) ^ i.val * b := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hp : ZMod.stdAddChar ((a : ZMod m) * (2 : ZMod m) ^ i.val * b) =
        Complex.exp (((θ b i : ℝ) : ℂ) * Complex.I) := by
      rw [← hcast, ZMod.stdAddChar_coe]
      congr 1
      unfold θ
      push_cast
      ring
    have hn : ZMod.stdAddChar (-((a : ZMod m) * (2 : ZMod m) ^ i.val * b)) =
        Complex.exp (-((θ b i : ℝ) : ℂ) * Complex.I) := by
      rw [← hcast, ← Int.cast_neg, ZMod.stdAddChar_coe]
      congr 1
      unfold θ
      push_cast
      ring
    rw [hp, hn, Complex.ofReal_cos, Complex.cos]
    ring
  simp_rw [← Fin.prod_univ_eq_prod_range]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  change (∑ b : ZMod m, ∏ i : Fin k, (1 + (c : ℂ) * (Real.cos (θ b i) : ℂ))) = (m : ℂ)
  simp_rw [hfactor]
  exact complex_scaled_grid_moment (a : ZMod m) ha ((c : ℂ) / 2)

theorem dyadic_grid_moment {k m : ℕ} [NeZero m]
    (hm : (2 : ℤ) ^ k ≤ (m : ℤ)) (c : ℝ) :
    (∑ b : ZMod m, ∏ i ∈ Finset.range k,
      (1 + c * Real.cos (2 * Real.pi * (2 : ℝ) ^ i * (b.val : ℝ) / m))) = (m : ℝ) := by
  have h (e : Fin k → Fin 3) (he : e ≠ fun _ => 1) :
      ((1 : ℕ) : ZMod m) * frequency e ≠ 0 := by
    simpa only [Nat.cast_one, one_mul] using frequency_ne_zero hm he
  simpa only [Nat.cast_one, mul_one] using scaled_grid_moment 1 h c

/-- Even moduli are allowed when their odd divisor detects every nonzero block frequency. -/
theorem shifted_dyadic_grid_moment {k m d : ℕ} [NeZero m]
    (hd : d ∣ m) (hodd : Odd d) (hk : (2 : ℤ) ^ k ≤ (d : ℤ)) (s : ℕ) (c : ℝ) :
    (∑ b : ZMod m, ∏ i ∈ Finset.range k,
      (1 + c * Real.cos (2 * Real.pi * (2 : ℝ) ^ (s + i) * (b.val : ℝ) / m))) = (m : ℝ) := by
  have h (e : Fin k → Fin 3) (he : e ≠ fun _ => 1) :
      ((2 ^ s : ℕ) : ZMod m) * frequency e ≠ 0 := by
    intro hvanish
    let A : ZMod m →+* ZMod d := ZMod.castHom hd (ZMod d)
    have hz : (2 : ZMod d) ^ s * frequency e = 0 := by
      simpa only [A, frequency, map_mul, map_sum, map_pow, map_natCast, map_intCast, map_ofNat,
        map_zero, Nat.cast_pow, Nat.cast_ofNat] using congrArg A hvanish
    have hu2 : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).2 hodd.coprime_two_left
    exact frequency_ne_zero hk he ((hu2.pow s).mul_right_eq_zero.mp hz)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc] using
    scaled_grid_moment (2 ^ s) h c

end GoldbachResonantMajorArc

end

section

namespace GoldbachResonantMajorArc

private theorem log_one_add_lower (y : ℝ) (hy : |y| ≤ 1 / 8) :
    y - y ^ 2 ≤ Real.log (1 + y) := by
  have hl : |(-y)| < 1 := by rw [abs_neg]; linarith
  have hseries := Real.abs_log_sub_add_sum_range_le hl 2
  have hsum : (∑ i ∈ Finset.range 2, (-y) ^ (i + 1) / ((i : ℝ) + 1)) = -y + y ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum, abs_neg] at hseries
  have htail : |y| ^ 3 / (1 - |y|) ≤ y ^ 2 / 2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - |y|), ← sq_abs y]
    have hsmall : |y| ≤ (1 - |y|) / 2 := by linarith
    calc
      |y| ^ 3 = |y| ^ 2 * |y| := by ring
      _ ≤ |y| ^ 2 * ((1 - |y|) / 2) := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      _ = |y| ^ 2 / 2 * (1 - |y|) := by ring
  have h := neg_abs_le (-y + y ^ 2 / 2 + Real.log (1 - -y))
  simp only [sub_neg_eq_add] at hseries h
  linarith

private theorem exp_eighth_le (u : ℝ) (hu : |u| ≤ 1) :
    Real.exp (u / 8 - 1 / 64) ≤ 1 + u / 8 := by
  have hscale : |u / 8| ≤ 1 / 8 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    gcongr
  have hsq : (u / 8) ^ 2 ≤ 1 / 64 := by
    calc
      (u / 8) ^ 2 = |u / 8| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / 8 : ℝ) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hlog := log_one_add_lower (u / 8) hscale
  have hpos : 0 < 1 + u / 8 := by linarith [neg_abs_le (u / 8)]
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (by linarith)

theorem dyadic_block_exponential_le_product (k : ℕ) (u : ℕ → ℝ)
    (hu : ∀ j < k, |u j| ≤ 1) :
    Real.exp ((∑ j ∈ Finset.range k, u j) / 8 - (k : ℝ) / 64) ≤
      ∏ j ∈ Finset.range k, (1 + u j / 8) := by
  have hsum : (∑ j ∈ Finset.range k, (u j / 8 - 1 / 64)) =
      (∑ j ∈ Finset.range k, u j) / 8 - (k : ℝ) / 64 := by
    rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [← hsum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun j hj => exp_eighth_le _ (hu j (Finset.mem_range.mp hj)))

/-- A unit average of the finite product makes large positive block averages rare. -/
theorem card_large_dyadic_block_le {ι : Type*} (grid : Finset ι) (k : ℕ) (u : ι → ℕ → ℝ)
    (hu : ∀ b ∈ grid, ∀ j < k, |u b j| ≤ 1)
    (hmoment : (∑ b ∈ grid, ∏ j ∈ Finset.range k, (1 + u b j / 8)) = (grid.card : ℝ)) :
    ((grid.filter (fun b => (k : ℝ) / 4 ≤ ∑ j ∈ Finset.range k, u b j)).card : ℝ) ≤
      (grid.card : ℝ) * Real.exp (-(k : ℝ) / 64) := by
  classical
  let large := grid.filter (fun b => (k : ℝ) / 4 ≤ ∑ j ∈ Finset.range k, u b j)
  let weight := fun b => ∏ j ∈ Finset.range k, (1 + u b j / 8)
  have hfactor {b j} (hb : b ∈ grid) (hj : j ∈ Finset.range k) : 0 ≤ 1 + u b j / 8 := by
    have h := hu b hb j (Finset.mem_range.mp hj)
    linarith [neg_abs_le (u b j)]
  have hweight {b} (hb : b ∈ large) : Real.exp ((k : ℝ) / 64) ≤ weight b := by
    obtain ⟨hgrid, hlarge⟩ := Finset.mem_filter.mp hb
    calc
      _ ≤ Real.exp ((∑ j ∈ Finset.range k, u b j) / 8 - (k : ℝ) / 64) := by
        rw [Real.exp_le_exp]
        linarith
      _ ≤ weight b := dyadic_block_exponential_le_product k (u b) (hu b hgrid)
  have hbound : (large.card : ℝ) * Real.exp ((k : ℝ) / 64) ≤ grid.card := by
    calc
      _ = ∑ _b ∈ large, Real.exp ((k : ℝ) / 64) := by simp
      _ ≤ ∑ b ∈ large, weight b := Finset.sum_le_sum (fun _ hb => hweight hb)
      _ ≤ ∑ b ∈ grid, weight b := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        exact fun b hb _ => Finset.prod_nonneg (fun _ hj => hfactor hb hj)
      _ = _ := hmoment
  have hneg : -(k : ℝ) / 64 = -((k : ℝ) / 64) := by ring
  rw [hneg, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).2 hbound

end GoldbachResonantMajorArc

end

section

open Set Finset Filter
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open Conjectures.Goldbach.PacketExponentialMoment_aux

theorem dyadic_cos_lipschitz (k : ℕ) (x y : ℝ) :
    |orb g0 k x - orb g0 k y| ≤ 2 * Real.pi * ((2 : ℝ) ^ k - 1) * |x - y| := by
  induction k generalizing x y with
  | zero => simp [orb]
  | succ k ih =>
    have hg : |g0 x - g0 y| ≤ 2 * Real.pi * |x - y| := by
      calc
        _ ≤ |2 * Real.pi * x - 2 * Real.pi * y| := Real.abs_cos_sub_cos_le _ _
        _ = _ := by rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hrest := ih (2 * x) (2 * y)
    rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hrest
    simp only [orb]
    rw [show g0 x + orb g0 k (2 * x) - (g0 y + orb g0 k (2 * y)) =
      (g0 x - g0 y) + (orb g0 k (2 * x) - orb g0 k (2 * y)) by ring]
    refine (abs_add_le ..).trans ((add_le_add hg hrest).trans_eq ?_)
    rw [pow_succ]
    ring

noncomputable def farModelArc (n q a : ℕ) : Set ℝ :=
  {t | |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ))}

noncomputable def farModelNumerators (n q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (q + 1)).filter fun a =>
    a.Coprime q ∧ (lateFarRegion n ∩ farModelArc n q a).Nonempty

private theorem farModelNumerator_positive_block (n q a k : ℕ)
    (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hk : k ≤ lateLength n) (hMargin : 2 * lateLength n + 9 ≤ 3 * k)
    (hScale : 8 * (2 : ℝ) ^ (k + 1) ≤ q)
    (ha : a ∈ farModelNumerators n q) :
    ((k + 1 : ℕ) : ℝ) / 4 ≤ orb g0 (k + 1) ((a : ℝ) / q) := by
  let J := lateLength n
  have haW : (lateFarRegion n ∩ farModelArc n q a).Nonempty := by
    classical
    exact ((Finset.mem_filter.mp ha).2).2
  obtain ⟨t, hf, ht⟩ := haW
  have hMask : t ∈ lateMask n := hf.1.1
  have hFull : (J : ℝ) / 2 < orb g0 J (2 * t) := hMask.1
  let u (i : ℕ) := Real.cos (2 * Real.pi * (2 : ℝ) ^ (i + 1) * t)
  have hSplit : orb g0 J (2 * t) =
      orb g0 k (2 * t) + ∑ i ∈ Finset.range (J - k), u (k + i) := by
    rw [orb_eq_cos_range, orb_eq_cos_range]
    change (∑ i ∈ Finset.range J, u i) =
      (∑ i ∈ Finset.range k, u i) + ∑ i ∈ Finset.range (J - k), u (k + i)
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hk]
  have hTail : (∑ i ∈ Finset.range (J - k), u (k + i)) ≤ ((J - k : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (J - k), (1 : ℝ) :=
        Finset.sum_le_sum (fun _ _ => Real.cos_le_one _)
      _ = _ := by simp
  have hFirst : (k : ℝ) - (J : ℝ) / 2 < orb g0 k (2 * t) := by
    rw [Nat.cast_sub hk] at hTail
    linarith only [hFull, hSplit, hTail]
  have hg0 : -1 ≤ g0 t := Real.neg_one_le_cos _
  have hOrb : orb g0 (k + 1) t = g0 t + orb g0 k (2 * t) := rfl
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hSqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have ht' : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) :=
    ht.trans (one_div_le_one_div_of_le hqR (le_mul_of_one_le_right hqR.le hSqrt))
  have hLipschitz : |orb g0 (k + 1) t - orb g0 (k + 1) ((a : ℝ) / q)| ≤ 1 := by
    calc
      _ ≤ 2 * Real.pi * ((2 : ℝ) ^ (k + 1) - 1) * |t - (a : ℝ) / q| :=
        dyadic_cos_lipschitz _ _ _
      _ ≤ (q : ℝ) * (1 / (q : ℝ)) := by
        have hπ : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
        have hPower : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
        have hFactor : 2 * Real.pi * ((2 : ℝ) ^ (k + 1) - 1) ≤ q := by
          have h := mul_le_mul_of_nonneg_right hπ (sub_nonneg.mpr hPower)
          linarith only [h, hScale]
        exact mul_le_mul hFactor ht' (abs_nonneg _) hqR.le
      _ = 1 := by field_simp
  have hMarginR : 2 * (J : ℝ) + 9 ≤ 3 * (k : ℝ) := by exact_mod_cast hMargin
  push_cast
  linarith only [hFirst, hg0, hOrb, (abs_le.mp hLipschitz).2, hMarginR]

/-- The whole modulus grid is used, so the count is uniform in the
two-adic part of the denominator. -/
theorem farModelNumerators_card_le (n q k : ℕ) (hn : 1 ≤ n) (hq : 1 < q)
    (hk : k ≤ lateLength n) (hMargin : 2 * lateLength n + 9 ≤ 3 * k)
    (hScale : 8 * (2 : ℝ) ^ (k + 1) ≤ q) :
    ((farModelNumerators n q).card : ℝ) ≤ (q : ℝ) * Real.exp (-((k+1 : ℕ) : ℝ) / 64) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  let u (z : ZMod q) (i : ℕ) :=
    Real.cos (2 * Real.pi * (2 : ℝ) ^ i * (z.val : ℝ) / q)
  let F : Finset (ZMod q) := Finset.univ
  let A := F.filter (fun z => ((k + 1 : ℕ) : ℝ) / 4 ≤ ∑ i ∈ Finset.range (k + 1), u z i)
  have hScale' : (2 : ℤ) ^ (k + 1) ≤ q := by
    have h : (2 : ℝ) ^ (k + 1) ≤ q := by linarith [show (0 : ℝ) ≤ 2 ^ (k + 1) by positivity]
    exact_mod_cast h
  have hUnit (z : ZMod q) (_ : z ∈ F) (i : ℕ) (_ : i < k + 1) : |u z i| ≤ 1 :=
    Real.abs_cos_le_one _
  have hMean : (∑ z ∈ F, ∏ i ∈ Finset.range (k + 1), (1 + u z i / 8)) = (F.card : ℝ) := by
    simpa only [F, u, Finset.card_univ, ZMod.card, div_eq_mul_inv, one_mul, mul_comm] using
      dyadic_grid_moment hScale' (1 / 8 : ℝ)
  have hLarge := card_large_dyadic_block_le F (k + 1) u hUnit hMean
  have hVal (a : ℕ) (ha : a ∈ farModelNumerators n q) : (a : ZMod q).val = a := by
    have ha' := Finset.mem_filter.mp ha
    have haLE : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'.1)
    have haNE : a ≠ q := by
      intro haEq
      subst a
      have hh := ha'.2.1
      rw [Nat.Coprime, Nat.gcd_self] at hh
      omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_ne haLE haNE)]
  have hMaps (a : ℕ) (ha : a ∈ farModelNumerators n q) : (a : ZMod q) ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := farModelNumerator_positive_block n q a k (by omega) (by omega) hk hMargin hScale ha
    simpa only [u, hVal a ha, orb_g0_eq, mul_div_assoc] using h
  have hC : (farModelNumerators n q).card ≤ A.card :=
    Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod q)) hMaps <| by
      intro a ha b hb hEq
      exact (hVal a ha).symm.trans ((congrArg ZMod.val hEq).trans (hVal b hb))
  refine (show ((farModelNumerators n q).card : ℝ) ≤ (A.card : ℝ) by exact_mod_cast hC).trans ?_
  simpa only [A, F, Finset.card_univ, ZMod.card] using hLarge

private theorem far_two_pow_lateLength_le_sqrt {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ^ lateLength n ≤ Real.sqrt (n : ℝ) := by
  have hm : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num; omega)
  have hk : 2 * lateLength n ≤ Nat.log 2 n := by
    unfold lateLength
    omega
  apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : lateLength n * 2 ≤ Nat.log 2 n)).trans
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))

theorem farModelNumerators_card_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (n : ℝ) ^ (3 / 8 : ℝ) ≤ q →
      ((farModelNumerators n q).card : ℝ) ≤ (q : ℝ) * (n : ℝ) ^ (-1 / 320 : ℝ) := by
  have hGrowth : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 40 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop ((2 : ℕ)^240), hGrowth.eventually_ge_atTop 16] with n hn hGrowth'
  have hn₄ : 4 ≤ n := (by norm_num : 4 ≤ (2 : ℕ)^240).trans hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hJbig : 120 ≤ lateLength n := by
    have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    unfold lateLength
    omega
  let J := lateLength n
  let k := 7 * J / 10
  have hKJ : k ≤ J := by omega
  have hMargin : 2 * J + 9 ≤ 3 * k := by omega
  have hkR : (k : ℝ) ≤ (J : ℝ) * (7 / 10) := by
    have h : (10 : ℝ) * k ≤ 7 * (J : ℝ) := by exact_mod_cast (show 10 * k ≤ 7 * J by omega)
    linarith
  have hPower : (2 : ℝ) ^ k ≤ (n : ℝ) ^ (7 / 20 : ℝ) := calc
    _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((J : ℝ) * (7 / 10)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hkR
    _ = (((2 : ℝ) ^ J) ^ (7 / 10 : ℝ)) := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (Real.sqrt (n : ℝ)) ^ (7 / 10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (far_two_pow_lateLength_le_sqrt hn₄) (by norm_num)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnR.le]; norm_num
  have hScale : 8 * (2 : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := calc
    _ = 16 * (2 : ℝ)^k := by rw [pow_succ]; ring
    _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (7 / 20 : ℝ) :=
      mul_le_mul hGrowth' hPower (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num
  have hLog₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hLog : Real.log (n : ℝ) ≤ 2 * (J : ℝ) + 2 := by
    have hReal : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hLog₀.le
    have h := Real.log_le_log hnR hReal
    rw [Real.log_pow] at h
    have hFactor : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hNum : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * (J : ℝ) + 2 := by
      exact_mod_cast (show Nat.log 2 n + 1 ≤ 2 * J + 2 by dsimp only [J, lateLength]; omega)
    exact (h.trans (mul_le_of_le_one_right (by positivity) hFactor)).trans hNum
  have hkLower : Real.log (n : ℝ) ≤ 5 * ((k + 1 : ℕ) : ℝ) := by
    have hj : (120 : ℝ) ≤ J := by exact_mod_cast hJbig
    have hk : (7 : ℝ) * J ≤ 10 * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 7 * J ≤ 10 * (k + 1) by omega)
    linarith only [hj, hk, hLog]
  have hDecay : Real.exp (-((k + 1 : ℕ) : ℝ) / 64) ≤ (n : ℝ) ^ (-1 / 320 : ℝ) := by
    rw [Real.rpow_def_of_pos hnR, Real.exp_le_exp]
    linarith only [hkLower]
  intro q hq
  have hq₂ : 1 < q := by
    have hh := hScale.trans hq
    have hp : (1 : ℝ) ≤ (2 : ℝ)^(k + 1) := one_le_pow₀ (by norm_num)
    exact_mod_cast (show (1 : ℝ) < q by linarith only [hh, hp])
  exact (farModelNumerators_card_le n q k (by omega) hq₂ hKJ hMargin (hScale.trans hq)).trans
    (mul_le_mul_of_nonneg_left hDecay (by positivity))

end GoldbachResonantMajorArc

end

section

open Set Finset Filter MeasureTheory
open scoped Topology BigOperators

namespace GoldbachResonantMajorArc

open PacketWidePrincipal

/- The geometric-series envelope uses Taskfeb5639a4748f27d35bcc832
(commit 5a56815, Apache-2.0). -/

private noncomputable def lorentz (r c t : ℝ) := 1 / (r^2 + (t - c)^2)

private theorem lorentzContinuous {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Continuous (lorentz r c) := by
  unfold lorentz
  fun_prop (disch := intro t; positivity)

private theorem lorentzIntegral {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, lorentz r c t) ≤ Real.pi / r := by
  let F := fun t : ℝ => Real.arctan ((t - c) / r) / r
  have deriv (t : ℝ) : HasDerivAt F (lorentz r c t) t := by
    have h := (((Real.hasDerivAt_arctan ((t - c) / r)).comp t
      (((hasDerivAt_id t).sub_const c).div_const r)).div_const r)
    have eq : lorentz r c t = 1 / (1 + ((t - c) / r)^2) * (1 / r) / r := by
      unfold lorentz
      field_simp
    rw [eq]
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    ((lorentzContinuous hr c).intervalIntegrable ..)]
  dsimp [F]
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hr.le
  have ha := Real.arctan_lt_pi_div_two ((1 - c) / r)
  have hb := Real.neg_pi_div_two_lt_arctan ((0 - c) / r)
  linarith


private theorem norm_poleGeomSum_sq_le {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : |β| ≤ 1/2) :
    ‖poleGeomSum (n+1) β‖^2 ≤ 8 * lorentz (1 / (n : ℝ)) 0 β := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnorm := norm_poleGeomSum_le (n+1) β
  push_cast at hnorm
  have hnormSq : ‖poleGeomSum (n+1) β‖^2 ≤ (2 * (n : ℝ))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hnorm, hn1]) _
  have hdecay := pow_le_pow_left₀
    (mul_nonneg (abs_nonneg _) (norm_nonneg (poleGeomSum (n+1) β)))
    (abs_mul_norm_poleGeomSum_le_half (n+1) hβ) 2
  rw [mul_pow, sq_abs] at hdecay
  dsimp [lorentz]
  rw [sub_zero, div_pow, one_pow, mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hfirst := mul_le_mul_of_nonneg_right hnormSq
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)^2)
  rw [show (2*(n:ℝ))^2 * (1/(n:ℝ)^2) = 4 by field_simp; ring] at hfirst
  calc
    _ = ‖poleGeomSum (n+1) β‖^2 * (1/(n:ℝ)^2) + β^2 * ‖poleGeomSum (n+1) β‖^2 := by ring
    _ ≤ 4 + (1/2 : ℝ)^2 := add_le_add hfirst hdecay
    _ ≤ 8 := by norm_num

private theorem poleFunction_le_lorentz {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (a : ℕ)
    {t : ℝ} (ht : |t - (a:ℝ)/q| ≤ 1/2) :
    poleFunction n q a t ≤ (8/(q.totient:ℝ)^2) * lorentz (1/(n:ℝ)) ((a:ℝ)/q) t := by
  have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold poleFunction
  rw [norm_mul, norm_div, Complex.norm_natCast, mul_pow, div_pow]
  calc
    _ ≤ (1/(q.totient:ℝ)^2) * ‖poleGeomSum (n+1) (t-(a:ℝ)/q)‖^2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) hμ 2)
          (sq_nonneg _)) (sq_nonneg _)
    _ ≤ (1/(q.totient:ℝ)^2) * (8 * lorentz (1/(n:ℝ)) 0 (t-(a:ℝ)/q)) :=
      mul_le_mul_of_nonneg_left (norm_poleGeomSum_sq_le hn ht) (by positivity)
    _ = _ := by simp only [lorentz, sub_zero]; ring


noncomputable def farModelTerm (n q a : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (lateFarRegion n ∩ farModelArc n q a).indicator (poleFunction n q a) t

theorem farModelArc_measurable (n q a : ℕ) : MeasurableSet (farModelArc n q a) :=
  (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet

theorem farModelTerm_integrable (n q a : ℕ) :
    IntervalIntegrable
      ((lateFarRegion n ∩ farModelArc n q a).indicator (poleFunction n q a))
      volume 0 1 := by
  have hE : MeasurableSet (lateFarRegion n ∩ farModelArc n q a) :=
    ((measurable_lateOutsideWide n).diff (measurable_lateMixedArcs n)).inter
      (farModelArc_measurable n q a)
  have hf := (poleFunction_continuous n q a).intervalIntegrable (μ := volume) (0 : ℝ) 1
  exact ⟨hf.1.indicator hE, hf.2.indicator hE⟩

private theorem farModelArc_abs_le_half {n q a : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    {t : ℝ} (ht : t ∈ farModelArc n q a) : |t - (a : ℝ) / q| ≤ 1 / 2 := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hSqrt : 2 ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hn)
  have hprod := mul_nonneg (sub_nonneg.mpr hqR) (sub_nonneg.mpr hSqrt)
  exact ht.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hqR, hSqrt, hprod]))

private theorem farModelTerm_le_of_lorentz {n q a : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    {r : ℝ} (hr : 0 < r)
    (hTail : ∀ t ∈ lateFarRegion n ∩ farModelArc n q a,
      lorentz (1 / (n : ℝ)) ((a : ℝ) / q) t ≤
        2 * lorentz r ((a : ℝ) / q) t) :
    farModelTerm n q a ≤ (16 / (q.totient : ℝ)^2) * (Real.pi / r) := by
  let E := lateFarRegion n ∩ farModelArc n q a
  let f := poleFunction n q a
  let c : ℝ := (a : ℝ) / q
  have hfI : IntervalIntegrable (E.indicator f) volume 0 1 :=
    farModelTerm_integrable n q a
  have hLorI := (lorentzContinuous hr c).intervalIntegrable (μ := volume) (0 : ℝ) 1
  unfold farModelTerm
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (16 / (q.totient : ℝ)^2) * lorentz r c t := by
      apply intervalIntegral.integral_mono_on zero_le_one hfI (hLorI.const_mul _)
      intro t _
      by_cases ht : t ∈ E
      · rw [Set.indicator_of_mem ht]
        refine (poleFunction_le_lorentz (by omega) hq a (farModelArc_abs_le_half hn hq ht.2)).trans ?_
        exact (mul_le_mul_of_nonneg_left (hTail t ht) (by positivity :
          0 ≤ (8 / (q.totient : ℝ)^2))).trans_eq (by ring)
      · rw [Set.indicator_of_notMem ht]
        unfold lorentz
        positivity
    _ = (16 / (q.totient : ℝ)^2) * (∫ t in (0 : ℝ)..1, lorentz r c t) :=
      intervalIntegral.integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (lorentzIntegral hr c) (by positivity)

theorem farModelTerm_le_plain {n q a : ℕ} (hn : 4 ≤ n) (hq : 0 < q) :
    farModelTerm n q a ≤ 16 * Real.pi * n / (q.totient : ℝ)^2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine (farModelTerm_le_of_lorentz hn hq (a := a) (r := 1 / (n : ℝ)) (by positivity) ?_).trans_eq ?_
  · intro t _
    have h : 0 ≤ lorentz (1 / (n : ℝ)) ((a : ℝ)/q) t := by unfold lorentz; positivity
    linarith
  · field_simp [hnR.ne'] <;> ring

private theorem farModelRadius_larger_than_mixed {n q a : ℕ}
    (hn : 1 ≤ n) (hT : 2 ≤ (n : ℝ) ^ (829 / 2000 : ℝ))
    (hq : 0 < q) (hQ : q ≤ ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊)
    (ha : a ≤ q) (hcop : a.Coprime q)
    {t : ℝ} (ht : t ∈ lateFarRegion n) :
    ((n : ℝ) ^ (829 / 2000 : ℝ) / 2) / ((q : ℝ) * n) ≤ |t - (a : ℝ) / q| := by
  let T := (n : ℝ) ^ (829 / 2000 : ℝ)
  let P := min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / q)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqT : (q : ℝ) ≤ T :=
    (show (q : ℝ) ≤ (⌊T⌋₊ : ℕ) by exact_mod_cast hQ).trans (Nat.floor_le (by positivity))
  have hT₂ : T^2 = (n : ℝ) ^ (829 / 1000 : ℝ) := by
    dsimp only [T]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have htp : T ≤ P := le_min
    (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
    ((le_div_iff₀ hqR).mpr (by
      rw [← hT₂, sq]
      exact mul_le_mul_of_nonneg_left hqT (by positivity)))
  have hP : T / 2 ≤ (⌊P⌋₊ : ℕ) := by
    have hh := htp.trans_lt (Nat.lt_floor_add_one P)
    change (2 : ℝ) ≤ T at hT
    linarith only [hh, hT]
  have hDist : (⌊P⌋₊ : ℕ) / ((q : ℝ) * n) < |t - (a : ℝ) / q| := by
    by_contra! h
    exact ht.2 ⟨q, a, hq, hQ, ha, hcop, h⟩
  exact (div_le_div_of_nonneg_right hP (by positivity)).trans hDist.le

theorem farModelTerm_le_on_small_denominator {n q a : ℕ}
    (hn : 4 ≤ n) (hT : 2 ≤ (n : ℝ) ^ (829 / 2000 : ℝ))
    (hq : 0 < q) (hQ : q ≤ ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊)
    (ha : a ≤ q) (hcop : a.Coprime q) :
    farModelTerm n q a ≤
      32 * Real.pi * n * q / ((n : ℝ) ^ (829 / 2000 : ℝ) * (q.totient : ℝ)^2) := by
  let T := (n : ℝ) ^ (829 / 2000 : ℝ)
  let r := (T / 2) / ((q : ℝ) * n)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hT₀ : 0 < T := by dsimp only [T]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  refine (farModelTerm_le_of_lorentz hn hq (a := a) hr ?_).trans_eq ?_
  · intro t ht
    have hRadius := farModelRadius_larger_than_mixed (by omega : 1 ≤ n) hT hq hQ ha hcop ht.1
    have hSq := pow_le_pow_left₀ hr.le hRadius 2
    rw [sq_abs] at hSq
    unfold lorentz
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hSq, sq_nonneg (1/(n:ℝ))]
  · change _ = 32 * Real.pi * n * q / (T * (q.totient : ℝ)^2)
    dsimp only [r]
    field_simp [hT₀.ne', hnR.ne', hqR.ne'] <;> ring

end GoldbachResonantMajorArc

end

section

open Set Finset Filter
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open PacketWidePrincipal

noncomputable def farModelEnergy (n : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 n.sqrt, ∑ a ∈ farModelNumerators n q, farModelTerm n q a

private theorem far_totient_ratio_le {n q : ℕ} (hq : 0 < q) (hqn : q ≤ n) :
    (q : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by
  have hPow : (2 : ℝ) ^ Nat.log 2 q ≤ q :=
    by exact_mod_cast Nat.pow_log_le_self 2 hq.ne'
  have hLog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 q) hPow
  rw [Real.log_pow] at hLog
  have hHalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL := mul_le_mul_of_nonneg_left hHalf (Nat.cast_nonneg (α := ℝ) (Nat.log 2 q))
  have hqnR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
  have hLogMono := Real.log_le_log (by exact_mod_cast hq : (0 : ℝ) < q) hqnR
  linarith only [totientLogLower q hq, hLog, hL, hLogMono]

private theorem far_card_ratio_bound {n q : ℕ} (hq : 0 < q) :
    ((farModelNumerators n q).card : ℝ) / q ≤ 2 := by
  classical
  have h : (farModelNumerators n q).card ≤ q + 1 := by
    unfold farModelNumerators
    exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
  have h' : ((farModelNumerators n q).card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast h
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < q)).mpr (by linarith)

private theorem far_model_num_bound (n : ℕ)
    (H : ∀ q : ℕ, (n : ℝ) ^ (3 / 8 : ℝ) ≤ q →
      ((farModelNumerators n q).card : ℝ) ≤ (q : ℝ) * (n : ℝ)^(-1 / 320 : ℝ)) :
    ∀ (s : Finset ℕ) (Q : ℕ), s ⊆ Finset.Icc 1 Q →
      (∑ q ∈ s, ((farModelNumerators n q).card : ℝ) / q) ≤
        2 * (n : ℝ)^(3 / 8 : ℝ) + (Q : ℝ) * (n : ℝ)^(-1 / 320 : ℝ) := by
  classical
  intro s Q hs
  let B : ℝ := (n : ℝ) ^ (3 / 8 : ℝ)
  let d : ℝ := (n : ℝ) ^ (-1 / 320 : ℝ)
  let w (q : ℕ) : ℝ := ((farModelNumerators n q).card : ℝ) / q
  let t := s.filter (fun q : ℕ => (q : ℝ) < B)
  have hSmall : t ⊆ Finset.Icc 1 ⌊B⌋₊ := by
    intro q hq
    have hqt : q ∈ s ∧ (q : ℝ) < B := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hqt.1)).1, Nat.le_floor hqt.2.le⟩
  have hCardT : (t.card : ℝ) ≤ B := by
    have hh : t.card ≤ ⌊B⌋₊ := (Finset.card_le_card hSmall).trans (by simp [Nat.card_Icc])
    exact (show (t.card : ℝ) ≤ (⌊B⌋₊ : ℕ) by exact_mod_cast hh).trans (Nat.floor_le (by positivity))
  have hCardS : s.card ≤ Q := (Finset.card_le_card hs).trans (by simp [Nat.card_Icc])
  have hPoint : ∀ q ∈ s, w q ≤ (if (q : ℝ) < B then (2 : ℝ) else 0) + d := by
    intro q hq
    have hq₀ : 0 < q := (Finset.mem_Icc.mp (hs hq)).1
    by_cases h : (q : ℝ) < B
    · rw [if_pos h]
      exact (far_card_ratio_bound hq₀).trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h, zero_add]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < q)).mpr
        ((H q (le_of_not_gt h)).trans_eq (mul_comm _ _))
  change (∑ q ∈ s, w q) ≤ 2 * B + (Q : ℝ) * d
  calc
    _ ≤ ∑ q ∈ s, ((if (q : ℝ) < B then (2 : ℝ) else 0) + d) := Finset.sum_le_sum hPoint
    _ = (t.card : ℝ) * 2 + (s.card : ℝ) * d := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [t, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm (t.card : ℝ) 2]
      exact add_le_add (mul_le_mul_of_nonneg_left hCardT (by norm_num))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hCardS) (by positivity))

private theorem far_harmonic_set_le {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    (∑ q ∈ S, (q : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans ?_
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log n

theorem farModelEnergy_eventually_power :
    ∀ᶠ n : ℕ in atTop,
      farModelEnergy n ≤ 448 * Real.pi * (n : ℝ) * (1 + Real.log (n : ℝ))^3 *
        (n : ℝ)^(-1 / 320 : ℝ) := by
  have hGrowth : Tendsto (fun n : ℕ => (n : ℝ) ^ (829 / 2000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 829 / 2000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [farModelNumerators_card_eventually, eventually_ge_atTop 4,
    hGrowth.eventually_ge_atTop 2] with n hCount hn hG
  let X : ℝ := n
  let L := 1 + Real.log X
  let Y := X^(829 / 2000 : ℝ)
  let B := X^(3 / 8 : ℝ)
  let d := X^(-1 / 320 : ℝ)
  let Q := ⌊Y⌋₊
  let J := Finset.Icc 1 n.sqrt
  let lo := J.filter (fun q => q ≤ Q)
  let hi := J.filter (fun q => ¬ q ≤ Q)
  let f (q : ℕ) := ∑ a ∈ farModelNumerators n q, farModelTerm n q a
  have hX₁ : 1 ≤ X := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hX : 0 < X := zero_lt_one.trans_le hX₁
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_natCast_nonneg n]
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hQY : (Q : ℝ) ≤ Y := Nat.floor_le hY.le
  have hB : B ≤ Y * d := by
    dsimp only [B, Y, d]
    rw [← Real.rpow_add hX]
    exact Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num)
  have hJ (q : ℕ) (hq : q ∈ J) : 0 < q ∧ q ≤ n := by
    have hh := Finset.mem_Icc.mp hq
    exact ⟨hh.1, hh.2.trans (Nat.sqrt_le_self _)⟩
  have hφ (q : ℕ) (hq : q ∈ J) :
      ((q : ℝ) / (q.totient : ℝ))^2 ≤ 4 * L^2 := by
    have h := pow_le_pow_left₀ (by positivity)
      (far_totient_ratio_le (hJ q hq).1 (hJ q hq).2) 2
    dsimp only [L]
    nlinarith only [h]
  have hLo q (hq : q ∈ lo) :
      f q ≤ (128 * Real.pi * X * L^2 / Y) * (((farModelNumerators n q).card : ℝ) / q) := by
    classical
    obtain ⟨hqJ, hqQ⟩ := Finset.mem_filter.mp hq
    have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (hJ q hqJ).1
    have hTerm (a : ℕ) (ha : a ∈ farModelNumerators n q) :
        farModelTerm n q a ≤ (128 * Real.pi * X * L^2 / Y) / q := by
      have hma := Finset.mem_filter.mp ha
      refine (farModelTerm_le_on_small_denominator hn hG (hJ q hqJ).1 hqQ
        (by simpa using Finset.mem_range.mp hma.1) hma.2.1).trans ?_
      have hφ₀ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (hJ q hqJ).1
      calc
        _ = (32 * Real.pi * X / Y / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ))^2 := by
          field_simp [hq₀.ne', hφ₀.ne', hY.ne'] <;> ring
        _ ≤ (32 * Real.pi * X / Y / (q : ℝ)) * (4 * L^2) :=
          mul_le_mul_of_nonneg_left (hφ q hqJ) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∑ _a ∈ farModelNumerators n q, (128 * Real.pi * X * L^2 / Y) / q := Finset.sum_le_sum hTerm
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hHi q (hq : q ∈ hi) : f q ≤ (64 * Real.pi * X * L^2 * d) * (q : ℝ)⁻¹ := by
    obtain ⟨hqJ, hqQ⟩ := Finset.mem_filter.mp hq
    have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (hJ q hqJ).1
    have hφ₀ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (hJ q hqJ).1
    have hYq : Y ≤ q := (Nat.lt_floor_add_one Y).le.trans (by exact_mod_cast (by omega : Q + 1 ≤ q))
    have hBq : B ≤ q :=
      (Real.rpow_le_rpow_of_exponent_le hX₁ (show (3 / 8 : ℝ) ≤ 829 / 2000 by norm_num)).trans hYq
    have hTerm (a : ℕ) : farModelTerm n q a ≤ (64 * Real.pi * X * L^2) / (q : ℝ)^2 := by
      refine (farModelTerm_le_plain (a := a) hn (hJ q hqJ).1).trans ?_
      calc
        _ = (16 * Real.pi * X / (q : ℝ)^2) * ((q : ℝ) / (q.totient : ℝ))^2 := by
          field_simp [hq₀.ne', hφ₀.ne'] <;> ring
        _ ≤ (16 * Real.pi * X / (q : ℝ)^2) * (4 * L^2) :=
          mul_le_mul_of_nonneg_left (hφ q hqJ) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∑ _a ∈ farModelNumerators n q, (64 * Real.pi * X * L^2) / (q : ℝ)^2 :=
        Finset.sum_le_sum (fun a _ => hTerm a)
      _ ≤ ((q : ℝ) * d) * ((64 * Real.pi * X * L^2) / (q : ℝ)^2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hCount q hBq) (by positivity)
      _ = _ := by field_simp [hq₀.ne'] <;> ring
  have hLoSum : (∑ q ∈ lo, f q) ≤ 384 * Real.pi * X * L^2 * d := by
    have hSub : lo ⊆ Finset.Icc 1 Q := by
      intro q hq
      exact Finset.mem_Icc.mpr ⟨(hJ q (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩
    have hCount' := far_model_num_bound n hCount lo Q hSub
    have hh : 2 * B + (Q : ℝ) * d ≤ 3 * Y * d := by
      linarith only [hB, mul_le_mul_of_nonneg_right hQY hd]
    calc
      _ ≤ ∑ q ∈ lo, (128 * Real.pi * X * L^2 / Y) * (((farModelNumerators n q).card : ℝ) / q) :=
        Finset.sum_le_sum hLo
      _ ≤ (128 * Real.pi * X * L^2 / Y) * (3 * Y * d) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hCount'.trans hh) (by positivity)
      _ = _ := by field_simp [hY.ne'] <;> ring
  have hHiSum : (∑ q ∈ hi, f q) ≤ 64 * Real.pi * X * L^3 * d := by
    have hSub : hi ⊆ Finset.Icc 1 n := by
      intro q hq
      exact Finset.mem_Icc.mpr (hJ q (Finset.mem_filter.mp hq).1)
    calc
      _ ≤ ∑ q ∈ hi, (64 * Real.pi * X * L^2 * d) * (q : ℝ)⁻¹ := Finset.sum_le_sum hHi
      _ ≤ (64 * Real.pi * X * L^2 * d) * L := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (far_harmonic_set_le hSub) (by positivity)
      _ = _ := by ring
  change (∑ q ∈ J, f q) ≤ 448 * Real.pi * X * L^3 * d
  rw [← Finset.sum_filter_add_sum_filter_not J (fun q => q ≤ Q)]
  have hPow : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by norm_num)
  have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow
    (show 0 ≤ 384 * Real.pi * X by positivity)) hd
  linarith only [hLoSum, hHiSum, hbd]

set_option maxHeartbeats 1600000 in
theorem farModelEnergy_eventually_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      farModelEnergy n ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  let K := 448 * Real.pi
  let v : ℝ := 1 / 320
  let c := ε / (K * (2 : ℝ)^5)
  have hc : 0 < c := by dsimp [c, K]; positivity
  have hv : 0 < v := by norm_num [v]
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower := ((isLittleO_log_rpow_rpow_atTop 5 hv).comp_tendsto hNat).bound hc
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1 : ℝ)
  filter_upwards [farModelEnergy_eventually_power, hPower, hLog, eventually_ge_atTop 1]
    with n hE hp hl hn
  let X : ℝ := n
  let L := 1 + Real.log X
  have hX : 0 < X := Nat.cast_pos.mpr (show 0 < n by omega)
  have hl' : 1 ≤ Real.log X := hl
  have hL : 0 < L := by dsimp [L]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp' : Real.log X ^ 5 ≤ c * X ^ v := by
    have hh : |Real.log X ^ (5 : ℝ)| ≤ c * |X ^ v| := by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hp
    rw [abs_of_nonneg (Real.rpow_nonneg hX.le v)] at hh
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast] at hh
    exact (le_abs_self _).trans hh
  have hB : K * L^5 ≤ ε * X^v := by
    calc
      _ ≤ K * (2 * Real.log X)^5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL.le (by dsimp [L]; linarith) 5) hK
      _ = K * (2 : ℝ)^5 * Real.log X^5 := by rw [mul_pow]; ring
      _ ≤ K * (2 : ℝ)^5 * (c * X^v) := mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = _ := by dsimp [c, K]; field_simp
  have hCancel : X^v * X^(-v) = 1 := by rw [← Real.rpow_add hX, add_neg_cancel, Real.rpow_zero]
  have hExp : (-1 / 320 : ℝ) = -v := by dsimp [v]; ring
  rw [hExp] at hE
  change farModelEnergy n ≤ K * X * L^3 * X^(-v) at hE
  change farModelEnergy n ≤ ε * X / L^2
  refine hE.trans ((le_div_iff₀ (sq_pos_of_pos hL)).mpr ?_)
  change (K * X * L^3 * X^(-v)) * L^2 ≤ ε * X
  calc
    _ = (K * L^5) * (X * X^(-v)) := by ring
    _ ≤ (ε * X^v) * (X * X^(-v)) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = ε * X := by rw [show (ε * X^v) * (X * X^(-v)) = (ε * X) * (X^v * X^(-v)) by ring,
      hCancel, mul_one]

end GoldbachResonantMajorArc

end

section

open Finset Set

namespace GoldbachResonantMajorArc

/-- The approximation uses the closed unit interval and the full Dirichlet width. -/
theorem farModelArc_exists {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q ∈ Finset.Icc 1 n.sqrt, ∃ a : ℕ, a ≤ q ∧ a.Coprime q ∧ t ∈ farModelArc n q a := by
  have hRoot : 0 < n.sqrt := Nat.sqrt_pos.2 hn
  obtain ⟨x, hx, hxDen⟩ := Real.exists_rat_abs_sub_le_and_den_le t hRoot
  have hDen : (0 : ℝ) < x.den := Nat.cast_pos.mpr x.pos
  have hRootR : (0 : ℝ) < n.sqrt := Nat.cast_pos.mpr hRoot
  have hRootPlus : Real.sqrt (n : ℝ) ≤ (n.sqrt : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩
  rw [Rat.cast_def, mul_comm ((n.sqrt : ℝ) + 1) (x.den : ℝ)] at hx
  have hClose : |t * x.den - x.num| < 1 := by
    have h := mul_le_mul_of_nonneg_right hx hDen.le
    rw [← abs_of_pos hDen, ← abs_mul, abs_of_pos hDen, sub_mul,
      div_mul_cancel₀ _ hDen.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith only [hDen, hRootR, mul_pos hDen hRootR]
  obtain ⟨hl, hu⟩ := abs_lt.mp hClose
  have ht₀ : 0 ≤ t * x.den := mul_nonneg ht.1 hDen.le
  have ht₁ : t * (x.den : ℝ) ≤ x.den := by
    simpa using mul_le_mul_of_nonneg_right ht.2 hDen.le
  have hNum0 : (-1 : ℤ) < x.num := by exact_mod_cast (show (-1 : ℝ) < x.num by linarith)
  have hNum1 : x.num < (x.den : ℤ) + 1 := by
    exact_mod_cast (show (x.num : ℝ) < x.den + 1 by linarith)
  have hNumInt : (x.num.natAbs : ℤ) = x.num := by
    rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hNumReal : (x.num.natAbs : ℝ) = x.num := calc
    _ = ((x.num.natAbs : ℤ) : ℝ) := by simp
    _ = _ := congrArg (fun i : ℤ => (i : ℝ)) hNumInt
  have hNumLe : x.num.natAbs ≤ x.den := by
    exact_mod_cast (show (x.num.natAbs : ℤ) ≤ x.den by omega)
  refine ⟨x.den, Finset.mem_Icc.mpr ⟨x.pos, hxDen⟩, x.num.natAbs, hNumLe, x.reduced, ?_⟩
  change |t - (x.num.natAbs : ℝ) / x.den| ≤ 1 / ((x.den : ℝ) * Real.sqrt n)
  rw [hNumReal]
  exact hx.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hRootPlus hDen.le))

theorem farModelArc_exists_on_region {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hFar : t ∈ lateFarRegion n) :
    ∃ q ∈ Finset.Icc 1 n.sqrt, ∃ a ∈ farModelNumerators n q, t ∈ farModelArc n q a := by
  classical
  obtain ⟨q, hq, a, ha, hCop, hArc⟩ := farModelArc_exists hn ht
  exact ⟨q, hq, a, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha), hCop, ⟨t, hFar, hArc⟩⟩, hArc⟩

end GoldbachResonantMajorArc

end

section

open PacketLongPrimeRemainderProof

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

open PacketWidePrincipal

private theorem measurable_lateFarRegion (n : ℕ) : MeasurableSet (lateFarRegion n) :=
  (measurable_lateOutsideWide n).diff (measurable_lateMixedArcs n)

private theorem masked_integrable {E : Set ℝ} (hE : MeasurableSet E)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (E.indicator f) volume 0 1 := by
  have hfI := hf.intervalIntegrable (μ := volume) (0 : ℝ) 1
  exact ⟨hfI.1.indicator hE, hfI.2.indicator hE⟩

/-- Points of the far mask whose Dirichlet approximants all have residuals in the band. -/
noncomputable def lateFarPrimeResidualBand (n : ℕ) (y : ℝ) : Set ℝ :=
  lateFarRegion n \ ⋃ q ∈ Finset.Icc 1 n.sqrt, ⋃ a ∈ farModelNumerators n q,
    farModelArc n q a ∩ {t | ‖lateMangoldt n t - lateRationalModel n q a t‖^2 ≤ y / 64 ∨
      8 * y < ‖lateMangoldt n t - lateRationalModel n q a t‖^2}

private theorem measurable_lateFarPrimeResidualBand (n : ℕ) (y : ℝ) :
    MeasurableSet (lateFarPrimeResidualBand n y) := by
  apply (measurable_lateFarRegion n).diff
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => ?_
  have hM : Continuous (lateMangoldt n) := continuous_lateWeightedValue _ _
  refine (farModelArc_measurable n q a).inter ?_
  have hP : Continuous (lateRationalModel n q a) := by
    unfold lateRationalModel poleGeomSum polePhase
    fun_prop
  have h := (hM.sub hP).norm.pow 2
  exact (isClosed_le h continuous_const).measurableSet.union
    (isOpen_lt continuous_const h).measurableSet

private theorem norm_add_four_sq (a b c d : ℂ) :
    ‖a + b + c + d‖^2 ≤ 4 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith only [norm_add_le a b, norm_add_le (a + b) c, norm_add_le (a + b + c) d]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖c‖ - ‖d‖),
    sq_nonneg (‖a‖ + ‖b‖ - (‖c‖ + ‖d‖))]

private theorem norm_add_four_sq_weighted (a b c d : ℂ) :
    ‖a + b + c + d‖^2 ≤ (3 / 2 : ℝ) * ‖a‖^2 + 9 * (‖b‖^2 + ‖c‖^2 + ‖d‖^2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith only [norm_add_le a b, norm_add_le (a + b) c, norm_add_le (a + b + c) d]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖a‖ - 2 * (‖b‖ + ‖c‖ + ‖d‖)),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

open PacketDyadicKernel (progression)

/-- The large nonprincipal residual supplies the only remaining term in the long-stride estimate. -/
theorem lateFarLongStrideBand_cost_le_primeResidual (n D : ℕ) (hn : 1 ≤ n)
    (hD : D ≤ lateLongCutoff n * n) {y : ℝ} (hy : 0 < y) :
    y * (∫ t in (0 : ℝ)..1, (lateFarLongStrideBand n D y).indicator (fun _ => (1 : ℝ)) t)
    ≤ y * (∫ t in (0 : ℝ)..1, (lateFarPrimeResidualBand n y).indicator (fun _ => (1 : ℝ)) t)
      + 32 * ((∫ t in (0 : ℝ)..1, lateOriginalTypeIIError n t)
        + (∫ t in (0 : ℝ)..1, (lateExteriorMask n).indicator
          (fun t => ‖lateLongPrimeShortStride n D t‖^2) t) + farModelEnergy n) := by
  let A := lateFarLongStrideBand n D y
  let R := lateFarPrimeResidualBand n y
  let T := lateLongPrimeLongStride n D
  let S := lateLongPrimeShortStride n D
  let V := lateMangoldt n
  let B := lateLongPrimeValue n
  let P := lateRationalModel n
  let e := lateOriginalTypeIIError n
  let s := (lateExteriorMask n).indicator (fun t => ‖S t‖^2)
  let p (q a : ℕ) := (lateFarRegion n ∩ farModelArc n q a).indicator (poleFunction n q a)
  let m (t : ℝ) := ∑ q ∈ Finset.Icc 1 n.sqrt, ∑ a ∈ farModelNumerators n q, p q a t
  let f (t : ℝ) := y * A.indicator (fun _ => (1 : ℝ)) t
  let g (t : ℝ) := y * R.indicator (fun _ => (1 : ℝ)) t
  have hExterior : MeasurableSet (lateExteriorMask n) :=
    (measurable_lateMask n).diff (measurable_meshArcs n _)
  have hT : Continuous T := by unfold T lateLongPrimeLongStride progression; fun_prop
  have hS : Continuous S := by unfold S lateLongPrimeShortStride progression; fun_prop
  have hV : Continuous V := continuous_lateWeightedValue _ _
  have hB : Continuous B := continuous_lateWeightedValue _ _
  have hA : MeasurableSet A := (measurable_lateFarRegion n).inter
    ((isOpen_lt continuous_const (hT.norm.pow 2)).measurableSet.inter
      (isClosed_le (hT.norm.pow 2) continuous_const).measurableSet)
  have hf : IntervalIntegrable f volume 0 1 := (masked_integrable hA continuous_const).const_mul y
  have hg : IntervalIntegrable g volume 0 1 :=
    (masked_integrable (measurable_lateFarPrimeResidualBand n y) continuous_const).const_mul y
  have he : IntervalIntegrable e volume 0 1 := masked_integrable hExterior ((hV.sub hB).norm.pow 2)
  have hs : IntervalIntegrable s volume 0 1 := masked_integrable hExterior (hS.norm.pow 2)
  have hp (q : ℕ) :
      IntervalIntegrable (fun t => ∑ a ∈ farModelNumerators n q, p q a t) volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (farModelNumerators n q)
      (fun a _ => farModelTerm_integrable n q a)
  have hm : IntervalIntegrable m volume 0 1 := by
    simpa only [m, Finset.sum_fn] using IntervalIntegrable.sum (Finset.Icc 1 n.sqrt) (fun q _ => hp q)
  have hpn (q a : ℕ) (t : ℝ) : 0 ≤ p q a t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hPoint (t : ℝ) : f t ≤ g t + 32 * (e t + s t + m t) := by
    have he₀ : 0 ≤ e t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hs₀ : 0 ≤ s t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hm₀ : 0 ≤ m t := Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun a _ => hpn q a t))
    have hg₀ : 0 ≤ g t := mul_nonneg hy.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    by_cases h : t ∈ A
    · have hFar : t ∈ lateFarRegion n := h.1
      have hBand : y / 4 < ‖T t‖^2 := h.2.1
      have hExt := lateOutsideWide_subset_exterior hn hFar.1
      rw [show f t = y by simp [f, h]]
      by_cases hr : t ∈ R
      · rw [show g t = y by simp [g, hr]]
        linarith only [he₀, hs₀, hm₀]
      · have hr' : t ∈ ⋃ q ∈ Finset.Icc 1 n.sqrt, ⋃ a ∈ farModelNumerators n q,
            farModelArc n q a ∩ {u | ‖V u - P q a u‖^2 ≤ y/64 ∨ 8*y < ‖V u - P q a u‖^2} := by
          by_contra hnot
          exact hr ⟨hFar, hnot⟩
        simp only [Set.mem_iUnion] at hr'
        obtain ⟨q, hq, a, ha, hArc, hFail⟩ := hr'
        have hPole : ‖P q a t‖^2 ≤ m t := by
          have hVal : ‖P q a t‖^2 = p q a t := by
            dsimp only [p]
            have htP : t ∈ lateFarRegion n ∩ farModelArc n q a := ⟨hFar, hArc⟩
            rw [Set.indicator_of_mem htP]
            rfl
          rw [hVal]
          exact (Finset.single_le_sum (fun a _ => hpn q a t) ha).trans
            (Finset.single_le_sum (fun q _ => Finset.sum_nonneg (fun a _ => hpn q a t)) hq)
        have hEq : T t = (V t - P q a t) + P q a t + -(V t - B t) + -(S t) := by
          have hSplit := late_long_prime_split_stride n D hn hD t
          change B t = S t + T t at hSplit
          rw [hSplit]
          abel
        have heVal : e t = ‖V t - B t‖^2 := Set.indicator_of_mem hExt _
        have hsVal : s t = ‖S t‖^2 := Set.indicator_of_mem hExt _
        change ‖V t - P q a t‖^2 ≤ y/64 ∨ 8*y < ‖V t - P q a t‖^2 at hFail
        rcases hFail with hSmall | hBig
        · have hFour := norm_add_four_sq (V t - P q a t) (P q a t) (-(V t - B t)) (-(S t))
          rw [← hEq, norm_neg, norm_neg, ← heVal, ← hsVal] at hFour
          linarith only [hFour, hSmall, hBand, hPole, hg₀, hy]
        · have hUpper : ‖T t‖^2 ≤ 5 * y := h.2.2
          have hRev : V t - P q a t = T t + -(P q a t) + (V t - B t) + S t := by
            rw [hEq]
            abel
          have hFour := norm_add_four_sq_weighted (T t) (-(P q a t)) (V t - B t) (S t)
          rw [← hRev, norm_neg, ← heVal, ← hsVal] at hFour
          linarith only [hFour, hBig, hUpper, hPole, hg₀, hy]
    · rw [show f t = 0 by simp [f, h]]
      linarith only [he₀, hs₀, hm₀, hg₀]
  have hEstimate := intervalIntegral.integral_mono_on zero_le_one hf
    (hg.add (((he.add hs).add hm).const_mul 32)) (fun t _ => hPoint t)
  rw [intervalIntegral.integral_add hg (((he.add hs).add hm).const_mul 32)] at hEstimate
  simp only [intervalIntegral.integral_const_mul] at hEstimate
  rw [intervalIntegral.integral_add (he.add hs) hm, intervalIntegral.integral_add he hs] at hEstimate
  have hmEq : (∫ t in (0 : ℝ)..1, m t) = farModelEnergy n := by
    unfold m farModelEnergy
    rw [intervalIntegral.integral_finsetSum (fun q _ => hp q)]
    apply Finset.sum_congr rfl
    intro q hq
    exact intervalIntegral.integral_finsetSum (fun a _ => farModelTerm_integrable n q a)
  rw [hmEq] at hEstimate
  simpa only [f, g, intervalIntegral.integral_const_mul] using hEstimate

open Conjectures.Goldbach.PacketExponentialMoment_aux

private theorem late_originalTypeIIError_eventually_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, lateOriginalTypeIIError n t) ≤
        ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  filter_upwards [PacketExteriorLowerExact.long_prime_approximation ε hε] with n h
  have hE : MeasurableSet (lateExteriorMask n) :=
    (measurable_lateMask n).diff (measurable_meshArcs n _)
  have hSub : lateExteriorMask n ⊆ (PacketMediumTypeIExterior.arcs n)ᶜ := fun _ ht => ht.2
  have hRes : ∀ t ∈ lateExteriorMask n, (PacketExteriorGrid.packetLength n : ℝ) / 2 <
      PacketExteriorGrid.dyadicCosineSum (PacketExteriorGrid.packetLength n) t := by
    intro t ht
    have hh : (lateLength n : ℝ) / 2 < orb g0 (lateLength n) (2 * t) := ht.1.1
    rw [orb_eq_cos_range] at hh
    exact hh
  exact h (lateExteriorMask n) hE hSub hRes

theorem late_far_window_from_primeResidual {δ : ℝ} (hδ : 0 < δ)
    (hRemainder : ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ,
      2601 * lateLength n + 20000 < 10000 * j → lateHeight n j < (n : ℝ) ^ (8 / 5 + δ) →
      lateHeight n j * (∫ t in (0 : ℝ)..1, (lateFarPrimeResidualBand n (lateHeight n j)).indicator
        (fun _ => (1 : ℝ)) t) ≤ lateBudgetUnit n / 4) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 2601 * lateLength n < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      lateTypeIIWindowCost n (lateOutsideWide n \ lateMixedArcs n) (lateHeight n j) ≤ lateBudgetUnit n := by
  apply late_far_window_from_remaining_long_strides hδ
  let ε : ℝ := 1 / 614400000
  have hε : 0 < ε := by norm_num [ε]
  have hGrowth := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hRemainder, eventually_ge_atTop 1, hGrowth,
    late_originalTypeIIError_eventually_small hε, late_exterior_long_short_stride_small hε,
    farModelEnergy_eventually_small hε] with n hR hn hG hErr hShort hModel
  intro hEven j hLo hHi
  let D := lateStrideCap n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hD : (D : ℝ) ≤ (n : ℝ) ^ (9 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hDC : 2 * D ≤ n := by
    have hLE : 2 * (D : ℝ) ≤ n := calc
      _ ≤ 2 * (n : ℝ) ^ (9 / 16 : ℝ) := mul_le_mul_of_nonneg_left hD (by norm_num)
      _ ≤ (n : ℝ) ^ (7 / 16 : ℝ) * (n : ℝ) ^ (9 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_right hG (by positivity)
      _ = _ := by rw [← Real.rpow_add h0]; norm_num
    exact_mod_cast hLE
  have hU : 1 ≤ lateLongCutoff n := Nat.le_floor (Real.one_le_rpow hnR (by norm_num))
  have hRange : D ≤ lateLongCutoff n * n := (show D ≤ n by omega).trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right n hU)
  have hy : 0 < lateHeight n j := by unfold lateHeight; positivity
  have hScale : ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 = lateBudgetUnit n / 384 := by
    have hLog : 1 + Real.log (n : ℝ) ≠ 0 := by linarith [Real.log_natCast_nonneg n]
    unfold lateBudgetUnit ε
    field_simp [hLog] <;> norm_num
  have hCost := lateFarLongStrideBand_cost_le_primeResidual n D hn hRange hy
  have hShort' := hShort D hD hDC
  rw [hScale] at hErr hShort' hModel
  linarith only [hCost, hErr, hShort', hModel, hR hEven j hLo hHi]

end GoldbachResonantMajorArc

end

section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachResonantMajorArc

theorem late_frozen_grid_from_primeResidual {δ : ℝ} (hδ : 0 < δ)
    (hRem : ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ,
      2601 * lateLength n + 20000 < 10000 * j → lateHeight n j < (n : ℝ) ^ (8 / 5 + δ) →
      lateHeight n j * (∫ t in (0 : ℝ)..1, (lateFarPrimeResidualBand n (lateHeight n j)).indicator
        (fun _ => (1 : ℝ)) t) ≤ lateBudgetUnit n / 4) :
    ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : Set ℝ := {x8 : ℝ | x8 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x9 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑x5} \ x7 (x6 ^ (2 : ℕ));       ∀ (x9 : ℕ),         x5 / (16 : ℕ) ≤ x9 →           x9 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             have x12 : ℝ := (2 : ℝ) ^ x9 * (↑x2 * ((1 : ℝ) + Real.log ↑x2) ^ (4 : ℕ));             have x13 : ℕ → ℝ := fun (x13 : ℕ) => if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ);             have x14 : ℝ → ℝ := fun (x14 : ℝ) => ‖∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x13 x15 - if x15 ^ (3 : ℕ) ≤ x2 then x13 x15 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x15 * x14)) * Complex.I)‖ ^ (2 : ℕ);             have x15 : ℕ := (x2 + (1 : ℕ)) ^ (2 : ℕ);             have x16 : ℕ → ℝ := fun (x16 : ℕ) => ↑x16 / ↑x15;             have x17 : Set ℕ := {x17 : ℕ | x17 < x15 ∧ (∃ x18 ∈ x8, |x18 - x16 x17| ≤ (1 : ℝ) / ↑x15) ∧ x12 / (4 : ℝ) < x14 (x16 x17) ∧ x14 (x16 x17) ≤ (4 : ℝ) * x12};             x12 * (↑x17.ncard / ↑x15) ≤ ↑x2 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x2) ^ (2 : ℕ)) := by
  apply late_frozen_grid_from_far
  obtain ⟨N, hN⟩ := eventually_atTop.1 (late_far_window_from_primeResidual hδ hRem)
  refine ⟨max N 1, ?_⟩
  intro n hn he j hj
  dsimp only
  intro hY
  let y := lateHeight n j
  let T : Set ℝ := {t | y / 2 < ‖lateLongPrimeValue n t‖^2 ∧ ‖lateLongPrimeValue n t‖^2 ≤ 4 * y}
  have hShape : lateTypeIIBand (lateLongPrimeValue n) (lateOutsideWide n \ lateMixedArcs n) y =
      ((lateExteriorMask n ∩ T) \ lateFirstExterior n) \ lateMixedArcs n := by
    rw [lateOutsideWide_eq_original_diff (show 1 ≤ n by omega)]
    ext t
    simp only [lateTypeIIBand, Set.mem_inter_iff, Set.mem_sdiff, T, Set.mem_ofPred_eq]
    tauto
  have h := hN n (by omega) he j hj hY
  change y * (∫ t in (0 : ℝ)..1,
    (lateTypeIIBand (lateLongPrimeValue n) (lateOutsideWide n \ lateMixedArcs n) y).indicator
      (fun _ => (1 : ℝ)) t) ≤ lateBudgetUnit n at h
  rw [hShape, lateExteriorMask, lateMask_eq_frozen_predicate] at h
  exact h

end GoldbachResonantMajorArc

end

section

open Filter
open scoped Classical Topology

namespace GoldbachResonantMajorArc

theorem lateGridOuterHeightCandidate : ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : Set ℝ := {x8 : ℝ | x8 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x9 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑x5} \ x7 (x6 ^ (2 : ℕ));       ∀ (x9 : ℕ), x5 / (16 : ℕ) ≤ x9 → x9 < Nat.log (2 : ℕ) x2 + (3 : ℕ) → have x12 : ℝ := (2 : ℝ) ^ x9 * (↑x2 * ((1 : ℝ) + Real.log ↑x2) ^ (4 : ℕ)); (10000*x9 ≤ 2601*x5+20000 ∨ (x2 : ℝ)^(1601/1000 : ℝ)/2 ≤ x12) → have x13 : ℕ → ℝ := fun (x13 : ℕ) => if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ);             have x14 : ℝ → ℝ := fun (x14 : ℝ) => ‖∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x13 x15 - if x15 ^ (3 : ℕ) ≤ x2 then x13 x15 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x15 * x14)) * Complex.I)‖ ^ (2 : ℕ);             have x15 : ℕ := (x2 + (1 : ℕ)) ^ (2 : ℕ);             have x16 : ℕ → ℝ := fun (x16 : ℕ) => ↑x16 / ↑x15;             have x17 : Set ℕ := {x17 : ℕ | x17 < x15 ∧ (∃ x18 ∈ x8, |x18 - x16 x17| ≤ (1 : ℝ) / ↑x15) ∧ x12 / (4 : ℝ) < x14 (x16 x17) ∧ x14 (x16 x17) ≤ (4 : ℝ) * x12};             x12 * (↑x17.ncard / ↑x15) ≤ ↑x2 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x2) ^ (2 : ℕ)) := by
  obtain ⟨N, hN⟩ := late_grid_of_pressure_lower_transition
  obtain ⟨M, hM⟩ := eventually_atTop.mp late_grid_top_of_wide_arcs
  refine ⟨max N M, ?_⟩
  intro n hn _
  dsimp only
  intro j _ _ h
  have h' : 10000*j ≤ 2601*lateLength n+20000 ∨
      (n : ℝ)^(1601/1000 : ℝ)/2 ≤ lateHeight n j := h
  have hResult : lateHeight n j * (((lateMeshNodes n (lateHeight n j)).ncard : ℝ) /
      (lateMeshSize n : ℝ)) ≤ lateTarget n := by
    rcases h' with hLow | hHigh
    · exact hN n ((le_max_left N M).trans hn) j hLow
    · exact hM n ((le_max_right N M).trans hn) j hHigh
  unfold lateHeight lateTarget lateMeshNodes lateMeshPoint lateMeshSize at hResult
  rw [lateMask_eq_for_mesh] at hResult
  exact hResult

end GoldbachResonantMajorArc

end

open scoped Classical

theorem Conjectures.Cuts.Taske09c851025b79efb44eed763 :
  (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : Set ℝ := {x8 : ℝ | x8 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x9 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑x5} \ x7 (x6 ^ (2 : ℕ));       ∀ (x9 : ℕ), x5 / (16 : ℕ) ≤ x9 → x9 < Nat.log (2 : ℕ) x2 + (3 : ℕ) → have x12 : ℝ := (2 : ℝ) ^ x9 * (↑x2 * ((1 : ℝ) + Real.log ↑x2) ^ (4 : ℕ)); (10000*x9 ≤ 2601*x5+20000 ∨ (x2 : ℝ)^(1601/1000 : ℝ)/2 ≤ x12) → have x13 : ℕ → ℝ := fun (x13 : ℕ) => if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ);             have x14 : ℝ → ℝ := fun (x14 : ℝ) => ‖∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x13 x15 - if x15 ^ (3 : ℕ) ≤ x2 then x13 x15 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x15 * x14)) * Complex.I)‖ ^ (2 : ℕ);             have x15 : ℕ := (x2 + (1 : ℕ)) ^ (2 : ℕ);             have x16 : ℕ → ℝ := fun (x16 : ℕ) => ↑x16 / ↑x15;             have x17 : Set ℕ := {x17 : ℕ | x17 < x15 ∧ (∃ x18 ∈ x8, |x18 - x16 x17| ≤ (1 : ℝ) / ↑x15) ∧ x12 / (4 : ℝ) < x14 (x16 x17) ∧ x14 (x16 x17) ≤ (4 : ℝ) * x12};             x12 * (↑x17.ncard / ↑x15) ≤ ↑x2 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x2) ^ (2 : ℕ))) :=
  GoldbachResonantMajorArc.lateGridOuterHeightCandidate
