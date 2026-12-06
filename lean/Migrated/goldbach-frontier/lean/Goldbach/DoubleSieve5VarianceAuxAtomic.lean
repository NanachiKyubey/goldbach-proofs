import Goldbach.DoubleSieve5VarianceAuxEndpoints
import Goldbach.DoubleSieve5ProfilesAuxRegular

/-! Identifying the half-open prime-box discrepancy with the actual labelled weights. -/

namespace Goldbach.DS5Variance

open Finset DS5Plan DS5Profile
open scoped Classical

noncomputable section

private def tupleProd {k T : ℕ} (p : Fin k → Fin (T + 1)) : ℕ := ∏ i, (p i).val

private def tupleIn {k T : ℕ} (e : Fin k → ℝ × ℝ) (p : Fin k → Fin (T + 1)) : Prop :=
  ∀ i, (p i).val ∈ primesHalfIn (e i).1 (e i).2

private theorem atomHalf_below_one {d : ℕ} (χ : DirichletCharacter ℂ d)
    (l : List (ℝ × ℝ)) {y : ℝ} (hy : y < 1) : atomHalf χ l y = 0 := by
  induction l generalizing y with
  | nil => simp [atomHalf, hy.not_ge]
  | cons e l ih =>
    rw [atomHalf]
    refine sum_eq_zero fun p hp => ?_
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (mem_primesHalfIn.mp hp).1.one_le
    rw [ih ((div_lt_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)), mul_zero]

private theorem atomHalf_ofFn {d k T : ℕ} (χ : DirichletCharacter ℂ d) (e : Fin k → ℝ × ℝ)
    {y : ℝ} (hy : y ≤ T) :
    atomHalf χ (List.ofFn e) y = ∑ p : Fin k → Fin (T + 1),
      if (tupleProd p : ℝ) ≤ y ∧ tupleIn e p then χ (tupleProd p : ZMod d) else 0 := by
  induction k generalizing y with
  | zero =>
    have he (p : Fin 0 → Fin (T + 1)) : tupleIn e p := nofun
    simp [List.ofFn_zero, atomHalf, tupleProd, he]
  | succ k ih =>
    let E := Fin.consEquiv (fun _ : Fin (k + 1) => Fin (T + 1))
    let F (p : Fin (k + 1) → Fin (T + 1)) :=
      if (tupleProd p : ℝ) ≤ y ∧ tupleIn e p then χ (tupleProd p : ZMod d) else 0
    change _ = ∑ p, F p
    rw [← E.sum_comp F, Fintype.sum_prod_type, List.ofFn_succ, atomHalf]
    let S := primesHalfIn (e 0).1 (e 0).2
    have hfin : (∑ p ∈ S, χ (p : ZMod d) * atomHalf χ (List.ofFn (fun i => e i.succ)) (y / p)) =
        ∑ p : Fin (T + 1), if p.val ∈ S then
          χ (p.val : ZMod d) * atomHalf χ (List.ofFn (fun i => e i.succ)) (y / p.val) else 0 := by
      let f (p : ℕ) := χ (p : ZMod d) * atomHalf χ (List.ofFn (fun i : Fin k => e i.succ)) (y / p)
      have hf (p : ℕ) (hp : p ∈ S) (hp' : p ∉ range (T + 1)) : f p = 0 := by
        have hab : y < p := hy.trans_lt (by exact_mod_cast (show T < p by simp only [mem_range] at hp'; omega))
        dsimp only [f]
        rw [atomHalf_below_one χ _ ((div_lt_one (Nat.cast_pos.mpr (mem_primesHalfIn.mp hp).1.pos)).mpr hab), mul_zero]
      change (∑ p ∈ S, f p) = ∑ p : Fin (T + 1), if p.val ∈ S then f p.val else 0
      rw [show (∑ p ∈ S, f p) = ∑ p ∈ S ∩ range (T + 1), f p by
        symm
        apply sum_subset inter_subset_left
        intro p hp hpt
        exact hf p hp (fun h => hpt (mem_inter.mpr ⟨hp, h⟩))]
      rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
      exact sum_range (f := fun p => if p ∈ S then f p else 0)
    change (∑ p ∈ S, _) = _
    rw [hfin]
    refine sum_congr rfl fun p _ => ?_
    have hprod (q : Fin k → Fin (T + 1)) : tupleProd (E (p, q)) = p.val * tupleProd q := by
      simp [tupleProd, E, Fin.consEquiv, Fin.prod_univ_succ]
    have hin (q : Fin k → Fin (T + 1)) :
        tupleIn e (E (p, q)) ↔ p.val ∈ S ∧ tupleIn (fun i => e i.succ) q := by
      simp only [tupleIn, Fin.forall_fin_succ, E, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
        Fin.cons_succ, S]
    by_cases hp : p.val ∈ S
    · have hpp := (mem_primesHalfIn.mp hp).1
      have hpos : (0 : ℝ) < p.val := Nat.cast_pos.mpr hpp.pos
      have hdiv : y / p.val ≤ T := (div_le_iff₀ hpos).mpr
        (hy.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hpp.one_le)))
      rw [if_pos hp, ih (fun i => e i.succ) hdiv, mul_sum]
      refine sum_congr rfl fun q _ => ?_
      simp only [F, hprod, hin, hp, true_and, Nat.cast_mul, ← le_div_iff₀' hpos,
        map_mul, mul_ite, mul_zero]
    · rw [if_neg hp]
      symm
      refine sum_eq_zero fun q _ => ?_
      simp [F, hin, hp]

private theorem primeTuple_two_mul_le_prod {k T : ℕ} (hk : 2 ≤ k)
    {p : Fin k → Fin (T + 1)} (hp : ∀ i, (p i).val.Prime) (i : Fin k) :
    2 * (p i).val ≤ tupleProd p := by
  let S : Finset (Fin k) := univ.erase i
  have hne : S.Nonempty := by
    rw [← card_pos, show S.card = k - 1 by simp [S]]
    omega
  obtain ⟨j, hj⟩ := hne
  have hsub : {j} ⊆ S := singleton_subset_iff.mpr hj
  have hj' : (p j).val ≤ ∏ q ∈ S, (p q).val := by
    simpa using (prod_le_prod_of_subset_of_one_le' hsub fun q _ _ => (hp q).one_le)
  have he := prod_erase_mul univ (fun q => (p q).val) (mem_univ i)
  unfold tupleProd
  rw [← he]
  exact Nat.mul_le_mul_right _ ((hp j).two_le.trans hj')

private theorem mem_continuousBox_iff {k X : ℕ} {g : Layout} (hX : 1 < X)
    (j : FineBox k) (i : Fin k) {p : ℕ} (hp : p.Prime) :
    p ∈ primesHalfIn (x X ^ max (cellLo (j i).val) (movingCutoff g X))
      (x X ^ max (cellHi (j i).val) (movingCutoff g X)) ↔
      sr2Z (Y X) g.cutoff ≤ p ∧
        Real.log (p : ℝ) / Real.log (x X) ∈ Set.Ico (cellLo (j i).val) (cellHi (j i).val) := by
  rw [mem_primesHalfIn, and_iff_right hp]
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hx₀ : 0 < x X := zero_lt_one.trans hx
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hy : 1 < x (Y X) := Nat.one_lt_cast.mpr (by unfold Y; omega)
  have hz : (0 : ℝ) < sr2Z (Y X) g.cutoff :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans hy) _).trans_le (Nat.le_ceil _)
  have hl (v : ℝ) : x X ^ v ≤ p ↔ v ≤ Real.log (p : ℝ) / Real.log (x X) := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx₀ _) hp₀, Real.log_rpow hx₀,
      le_div_iff₀ (Real.log_pos hx)]
  have hh (v : ℝ) : (p : ℝ) < x X ^ v ↔ Real.log (p : ℝ) / Real.log (x X) < v := by
    rw [← not_le, hl, not_le]
  have hc : movingCutoff g X ≤ Real.log (p : ℝ) / Real.log (x X) ↔ sr2Z (Y X) g.cutoff ≤ p := by
    rw [movingCutoff, div_le_div_iff_of_pos_right (Real.log_pos hx), Real.log_le_log_iff hz hp₀, Nat.cast_le]
  rw [hl, hh, max_le_iff, hc]
  change (_ ∧ _ ) ∧ _ ↔ _ ∧ _ ∧ _
  constructor
  · rintro ⟨⟨hlo, hcut⟩, hhi⟩
    have hcut' := hc.mpr hcut
    exact ⟨hcut, hlo, (lt_max_iff.mp hhi).resolve_right (not_lt_of_ge hcut')⟩
  · rintro ⟨hcut, hlo, hhi⟩
    exact ⟨⟨hlo, hcut⟩, hhi.trans_le (le_max_left ..)⟩

theorem atomHalf_interval {d k X u v : ℕ} (χ : DirichletCharacter ℂ d) {g : Layout}
    (hX : 1 < X) (hk : 2 ≤ k) (huv : u ≤ v) (hv : v ≤ 4 * X) (j : FineBox k) :
    atomHalf χ (continuousBox g X j) v - atomHalf χ (continuousBox g X j) u =
      ∑ n ∈ Ioc u v, (primeBoxAtom g X n j : ℂ) * χ (n : ZMod d) := by
  let e (i : Fin k) := (x X ^ max (cellLo (j i).val) (movingCutoff g X),
    x X ^ max (cellHi (j i).val) (movingCutoff g X))
  have he : continuousBox g X j = List.ofFn e := by simp [continuousBox, physicalBox, clippedBox, e, Function.comp_def]
  rw [he, atomHalf_ofFn χ e (T := 4 * X) (Nat.cast_le.mpr hv),
    atomHalf_ofFn χ e (T := 4 * X) (Nat.cast_le.mpr (huv.trans hv)), ← sum_sub_distrib]
  let good (p : Fin k → Fin (4 * X + 1)) := tupleIn e p
  let S (n : ℕ) := (univ : Finset (Fin k → Fin (4 * X + 1))).filter
      fun p => tupleProd p = n ∧ good p
  have hcard (n : ℕ) (hn : n ≤ 4 * X) : (S n).card = primeBoxAtom g X n j := by
    unfold primeBoxAtom
    let F (p : Fin k → Fin (Y X + 1)) : Fin k → Fin (4 * X + 1) := fun i =>
      ⟨(p i).val, (p i).isLt.trans_le (by unfold Y; omega)⟩
    symm
    apply card_bij (fun p _ => F p)
    · intro p hp
      obtain ⟨_, hprod, hc⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_univ _, hprod, ?_⟩
      intro i
      exact (mem_continuousBox_iff hX j i (hc i).1).mpr (hc i).2
    · intro p _ q _ hEq
      exact funext fun i => Fin.ext (congrArg (fun r : Fin (4 * X + 1) => r.val) (congrFun hEq i))
    · intro q hq
      obtain ⟨_, hprod, hq⟩ := mem_filter.mp hq
      have hpr (i : Fin k) := (mem_primesHalfIn.mp (hq i)).1
      have hbound (i : Fin k) : (q i).val ≤ Y X := by
        have hh := primeTuple_two_mul_le_prod hk hpr i
        rw [hprod] at hh
        unfold Y
        omega
      let p (i : Fin k) : Fin (Y X + 1) := ⟨(q i).val, by have := hbound i; omega⟩
      refine ⟨p, mem_filter.mpr ⟨mem_univ _, hprod, fun i => ⟨hpr i, ?_⟩⟩, rfl⟩
      exact (mem_continuousBox_iff hX j i (hpr i)).mp (hq i)
  have hsum (n : ℕ) (hn : n ∈ Ioc u v) :
      (primeBoxAtom g X n j : ℂ) * χ (n : ZMod d) =
        ∑ p : Fin k → Fin (4 * X + 1), if tupleProd p = n ∧ good p then χ (n : ZMod d) else 0 := by
    rw [← hcard n ((mem_Ioc.mp hn).2.trans hv), ← sum_filter]
    simp [sum_const, nsmul_eq_mul, S]
  rw [sum_congr rfl hsum, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hg : tupleIn e p
  · simp only [hg, good, and_true, Nat.cast_le]
    rw [sum_ite_eq]
    by_cases hl : u < tupleProd p
    · by_cases hh : tupleProd p ≤ v <;> simp [mem_Ioc, hl, hl.not_ge, hh]
    · simp [mem_Ioc, if_pos ((not_lt.mp hl).trans huv), not_lt.mp hl, hl]
  · simp [hg, good]

end

end Goldbach.DS5Variance
