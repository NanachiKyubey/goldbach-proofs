import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Conjectures.Cuts.ColumnSampling

private abbrev Pt := ℕ × ℕ
private abbrev Triple := (Pt × Pt) × Pt

private def col (U : Finset Pt) (j : ℕ) := U.filter (fun p => p.1 = j)

private noncomputable def choices (n : ℕ) (U : Finset Pt) :=
  Fintype.piFinset fun j : Fin n => col U j

private noncomputable def retain {n : ℕ} (U : Finset Pt) (f : Fin n → Pt) :=
  U \ Finset.univ.image f

private lemma retained_col {n : ℕ} {U : Finset Pt} {f : Fin n → Pt}
    (hf : f ∈ choices n U) (j : Fin n) : col (retain U f) j = (col U j).erase (f j) := by
  classical
  have hl (i : Fin n) := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)
  ext p
  simp only [col, retain, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hp, hnot⟩, hx⟩
    exact ⟨fun he => hnot ⟨j,he.symm⟩,hp,hx⟩
  · rintro ⟨hne,hp,hx⟩
    refine ⟨⟨hp, ?_⟩,hx⟩
    rintro ⟨i,hi⟩
    have hij : i = j := Fin.ext (by simpa [hi,hx] using (hl i).2.symm)
    exact hne (hij ▸ hi.symm)

private lemma sum_cols {n : ℕ} {U : Finset Pt} (hU : ∀ a ∈ U, a.1 < n) :
    (∑ i : Fin n, (col U i).card) = U.card := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (col U i).card)]
  exact (Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=Finset.range n)
    (fun p hp => Finset.mem_range.mpr (hU p hp))).symm

private def verts (t : Triple) : Finset Pt := {t.1.1, t.1.2, t.2}

private lemma avoid_count {n : ℕ} {U X : Finset Pt} (hX : X ⊆ U) :
    ((choices n U).filter (fun f => X ⊆ retain U f)).card =
      ∏ j : Fin n, ((col U j) \ X).card := by
  classical
  rw [← Fintype.card_piFinset]
  congr 1
  ext f
  simp only [choices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sdiff]
  constructor
  · rintro ⟨hf,hret⟩ j
    exact ⟨hf j,fun h => (Finset.mem_sdiff.mp (hret h)).2
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,rfl⟩)⟩
  · intro h
    refine ⟨fun j => (h j).1, ?_⟩
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨hX ha,?_⟩
    rintro hmem
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hmem
    exact (h j).2 ha

-- If k prescribed vertices lie in a column, there are 3-k ways to delete
-- a point there. Multiplication over the columns accounts for dependence
-- within a column and independence between columns.
private lemma bound_product {n : ℕ} {U X : Finset Pt} (hX : X ⊆ U)
    (hu : ∀ p ∈ U, p.1 < n) (hc : ∀ j < n, (col U j).card = 3) (hthree : X.card = 3) :
    27 * (∏ j : Fin n, ((col U j) \ X).card) ≤ 8 * 3^n := by
  classical
  let k (j : Fin n) := (col X j).card
  have hall : ∑ j, k j = 3 := (sum_cols (n:=n) (fun p hp => hu p (hX hp))).trans hthree
  have hinter (j : Fin n) : col U j ∩ X = col X j := by
    ext p
    simp only [col, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hX h.1,h.2⟩,h.1⟩⟩
  have hper (j : Fin n) : ((col U j) \ X).card * 3^(k j) ≤ 3*2^(k j) := by
    have h := Finset.card_sdiff_add_card_inter (col U j) X
    rw [hinter, hc j j.isLt] at h
    change _ + k j = 3 at h
    have diff : ((col U j) \ X).card = 3-k j := by omega
    rw [diff]
    have digit_bound (a : ℕ) (ha : a ≤ 3) : (3-a)*3^a ≤ 3*2^a := by
      interval_cases a <;> decide
    exact digit_bound _ (by omega)
  have hp := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => hper j)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hall, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hp
  simpa only [show (3:ℕ)^3=27 by decide, show (2:ℕ)^3=8 by decide, Nat.mul_comm] using hp

private lemma triple_count {n : ℕ} {U : Finset Pt} (hu : ∀ p ∈ U, p.1 < n)
    (hc : ∀ j < n, (col U j).card = 3) (t : Triple)
    (ht : t.1.1 ∈ U ∧ t.1.2 ∈ U ∧ t.2 ∈ U ∧
      t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2) :
    27*((choices n U).filter (fun f => verts t ⊆ retain U f)).card ≤
      (if ¬(t.1.1.1 = t.1.2.1 ∧ t.1.2.1 = t.2.1) then 8 else 0) * 3^n := by
  classical
  obtain ⟨ha,hb,hc',hab,hac,hbc⟩ := ht
  have hsub : verts t ⊆ U := by simp [verts, Finset.insert_subset_iff, ha,hb,hc']
  have hcard : (verts t).card = 3 := by simp [verts,hab,hac,hbc]
  rw [avoid_count hsub]
  split
  · exact bound_product hsub hu hc hcard
  · rename_i h
    have h := Classical.not_not.mp h
    let j : Fin n := ⟨t.1.1.1, hu _ ha⟩
    have this : verts t ⊆ col U j := by
      simp [verts,Finset.insert_subset_iff,col,j,ha,hb,hc',h.1,h.2]
    have heq := Finset.eq_of_subset_of_card_le this (by rw [hcard, hc j j.isLt])
    have hz : ∏ i : Fin n, ((col U i) \ verts t).card = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [heq])
    simp [hz]

end Conjectures.Cuts.ColumnSampling

open Conjectures.Cuts.ColumnSampling

theorem Conjectures.Cuts.Task797890debf95b0f494144031 : (∀ (x1 : ℕ) (x2 : Finset (ℕ × ℕ)), (∀ x3 ∈ x2, x3.1 < x1) → (∀ x4 < x1, {x6 ∈ x2 | x6.1 = x4}.card = (3 : ℕ)) → ∀ (x5 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ)), (∀ x6 ∈ x5, x6.1.1 ∈ x2 ∧ x6.1.2 ∈ x2 ∧ x6.2 ∈ x2 ∧ x6.1.1 ≠ x6.1.2 ∧ x6.1.1 ≠ x6.2 ∧ x6.1.2 ≠ x6.2) → ∀ (x7 : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ → ℕ), ∃ x8 ⊆ x2, x8.card = (2 : ℕ) * x1 ∧ (∀ x9 < x1, {x11 ∈ x8 | x11.1 = x9}.card = (2 : ℕ)) ∧ (27 : ℕ) * ∑ x9 ∈ x5 with x9.1.1 ∈ x8 ∧ x9.1.2 ∈ x8 ∧ x9.2 ∈ x8, x7 x9 ≤ (8 : ℕ) * ∑ x9 ∈ x5 with ¬(x9.1.1.1 = x9.1.2.1 ∧ x9.1.2.1 = x9.2.1), x7 x9) := by
  classical
  intro n U hu hc E hE w
  change ∀ j < n, (col U j).card = 3 at hc
  let A := choices n U
  have hA : A.card = 3^n := by
    simp only [A,choices,Fintype.card_piFinset]
    simp [show ∀ j : Fin n, (col U j).card = 3 from fun j => hc j j.isLt]
  have hpos : A.Nonempty := Finset.card_pos.mp (hA ▸ pow_pos (by decide) n)
  let keep (f : Fin n → Pt) (t : Triple) := verts t ⊆ retain U f
  let good (t : Triple) := ¬(t.1.1.1 = t.1.2.1 ∧ t.1.2.1 = t.2.1)
  let cost (f : Fin n → Pt) := ∑ t ∈ E, if keep f t then w t else 0
  let rhs := 8 * ∑ t ∈ E.filter good, w t
  have htotal : ∑ f ∈ A, 27*cost f ≤ ∑ _f ∈ A, rhs := by
    calc
      _ = 27 * ∑ f ∈ A, ∑ t ∈ E, if keep f t then w t else 0 :=
        (Finset.mul_sum ..).symm
      _ = 27 * ∑ t ∈ E, ∑ f ∈ A, if keep f t then w t else 0 := by rw [Finset.sum_comm]
      _ = ∑ t ∈ E, (27*(A.filter fun f => keep f t).card)*w t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.sum_filter]
        simp [Nat.mul_assoc]
      _ ≤ ∑ t ∈ E, ((if good t then 8 else 0)*3^n)*w t := by
        apply Finset.sum_le_sum
        intro t ht
        exact Nat.mul_le_mul_right _ (triple_count hu hc t (hE t ht))
      _ = (3^n*8) * (∑ t ∈ E.filter good, w t) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        change ((if good t then 8 else 0)*3^n)*w t =
          (3^n*8)*(if good t then w t else 0)
        by_cases h : good t <;> simp only [h, ite_true, ite_false] <;> ring
      _ = _ := by simp [rhs,hA,Nat.mul_assoc]
  obtain ⟨f,hf,hfbound⟩ := Finset.exists_le_of_sum_le hpos htotal
  let S := retain U f
  have hSU : S ⊆ U := Finset.sdiff_subset
  have hcols (j : ℕ) (hj : j < n) : (col S j).card = 2 := by
    let i : Fin n := ⟨j,hj⟩
    change (col (retain U f) i).card = 2
    rw [retained_col hf, Finset.card_erase_of_mem (Fintype.mem_piFinset.mp hf i), hc _ hj]
  have hcard : S.card = 2*n := by
    rw [← sum_cols (fun a ha => hu a (hSU ha))]
    simp [fun i : Fin n => hcols i i.isLt, Nat.mul_comm]
  refine ⟨S,hSU,hcard,hcols,?_⟩
  simpa only [cost,keep,verts,Finset.insert_subset_iff,Finset.singleton_subset_iff,
    rhs,good,Finset.sum_filter,S] using hfbound
