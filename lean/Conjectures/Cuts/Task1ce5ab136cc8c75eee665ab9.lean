import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Conjectures.Cuts.Task1ce5ab136cc8c75eee665ab9_aux

private theorem alt_sum_choose_succ (n K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) =
      (-1 : ℤ) ^ K * (n.choose K : ℤ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private theorem sum_powerset_card_le {α : Type*} [DecidableEq α]
    (B : Finset α) (K : ℕ) :
    ∑ F ∈ B.powerset.filter (fun F => F.card ≤ K), (-1 : ℤ) ^ F.card =
      ∑ j ∈ Finset.range (K + 1), (-1 : ℤ) ^ j * (B.card.choose j : ℤ) := by
  have hbi : B.powerset.filter (fun F => F.card ≤ K) =
      (Finset.range (K + 1)).biUnion (fun j => B.powersetCard j) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hFB, hle⟩
      exact ⟨F.card, Nat.lt_succ_of_le hle, hFB, rfl⟩
    · rintro ⟨j, hj, hFB, rfl⟩
      exact ⟨hFB, Nat.lt_succ_iff.mp hj⟩
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro j _
    have hconst : ∀ F ∈ B.powersetCard j, (-1 : ℤ) ^ F.card = (-1 : ℤ) ^ j := by
      intro F hF
      rw [(Finset.mem_powersetCard.mp hF).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      nsmul_eq_mul, mul_comm]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro F hFi hFj
    exact hij ((Finset.mem_powersetCard.mp hFi).2.symm.trans (Finset.mem_powersetCard.mp hFj).2)

private theorem bonferroni_nonempty_odd {α : Type*} [DecidableEq α]
    (B : Finset α) (hB : B.Nonempty) (t : ℕ) :
    ∑ F ∈ B.powerset.filter (fun F => F.card ≤ 2 * t + 1), (-1 : ℤ) ^ F.card ≤ 0 := by
  rw [sum_powerset_card_le]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hB).ne'
  rw [hn, alt_sum_choose_succ]
  have hneg : (-1 : ℤ) ^ (2 * t + 1) = -1 := by
    rw [pow_succ, pow_mul]
    simp
  rw [hneg]
  have hnn : (0 : ℤ) ≤ (n.choose (2 * t + 1) : ℤ) := Nat.cast_nonneg _
  linarith

private theorem card_powersetCard_superset {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (m : ℕ) :
    (((Finset.univ : Finset V).powersetCard m).filter (fun S => U ⊆ S)).card =
      if U.card ≤ m then (Fintype.card V - U.card).choose (m - U.card) else 0 := by
  split_ifs with hle
  · have hbij : ((Finset.univ : Finset V).powersetCard m).filter (fun S => U ⊆ S) =
        ((Finset.univ \ U).powersetCard (m - U.card)).image (fun R => U ∪ R) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hSm, hUS⟩
        refine ⟨S \ U, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hUS⟩
        · intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
        · rw [Finset.card_sdiff_of_subset hUS, hSm]
      · rintro ⟨R, ⟨hRsub, hRcard⟩, rfl⟩
        have hdisj : Disjoint U R := by
          refine Finset.disjoint_left.mpr ?_
          intro x hxU hxR
          exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxU
        refine ⟨?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hRcard]
        omega
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
        Finset.card_univ]
    · intro R1 hR1 R2 hR2 heq
      have hd1 : Disjoint U R1 := Finset.disjoint_left.mpr fun x hxU hx1 =>
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR1).1 hx1)).2 hxU
      have hd2 : Disjoint U R2 := Finset.disjoint_left.mpr fun x hxU hx2 =>
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR2).1 hx2)).2 hxU
      have h1 : (U ∪ R1) \ U = R1 := Finset.union_sdiff_cancel_left hd1
      have h2 : (U ∪ R2) \ U = R2 := Finset.union_sdiff_cancel_left hd2
      dsimp only at heq
      rw [← h1, ← h2, heq]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hUS
    have := Finset.card_le_card hUS
    rw [(Finset.mem_powersetCard.mp hS).2] at this
    exact hle this

end Conjectures.Cuts.Task1ce5ab136cc8c75eee665ab9_aux

open Conjectures.Cuts.Task1ce5ab136cc8c75eee665ab9_aux in
theorem Conjectures.Cuts.Task1ce5ab136cc8c75eee665ab9 :
    (∀ (x1 x2 x3 : ℕ)
      (x4 : Finset ((Fin x1 × Fin (4 : ℕ)) × (Fin x1 × Fin (4 : ℕ)) × Fin x1 × Fin (4 : ℕ))),
      (∑ x5 ∈ x4.powerset with x5.card ≤ (2 : ℕ) * x3 + (1 : ℕ),
          (-1 : ℤ) ^ x5.card *
            have x6 : ℕ :=
              (x5.biUnion fun (x6 : (Fin x1 × Fin (4 : ℕ)) × (Fin x1 × Fin (4 : ℕ)) × Fin x1 × Fin (4 : ℕ)) =>
                {x6.1, x6.2.1, x6.2.2}).card;
            if x6 ≤ x2 then ↑(((4 : ℕ) * x1 - x6).choose (x2 - x6)) else (0 : ℤ)) ≤
        ↑(Nat.card { x5 : Finset (Fin x1 × Fin (4 : ℕ)) //
          x5.card = x2 ∧ ∀ x6 ∈ x4, ¬(x6.1 ∈ x5 ∧ x6.2.1 ∈ x5 ∧ x6.2.2 ∈ x5) })) := by
  classical
  intro n m t E
  let V := Fin n × Fin (4 : ℕ)
  let Ω : Finset (Finset V) := (Finset.univ : Finset V).powersetCard m
  let U : Finset (V × V × V) → Finset V :=
    fun F => F.biUnion (fun e => {e.1, e.2.1, e.2.2})
  let B : Finset V → Finset (V × V × V) :=
    fun S => E.filter (fun e => e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.2.2 ∈ S)
  have hcardV : Fintype.card V = 4 * n := by
    simp [V, mul_comm]
  have hterm : ∀ F ∈ E.powerset.filter (fun F => F.card ≤ 2 * t + 1),
      (-1 : ℤ) ^ F.card *
        (if (U F).card ≤ m then (((4 * n - (U F).card).choose (m - (U F).card)) : ℤ) else 0) =
      ∑ S ∈ Ω, if F ⊆ B S then (-1 : ℤ) ^ F.card else 0 := by
    intro F hF
    have hFE : F ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    have hfilt_eq : Ω.filter (fun S => F ⊆ B S) = Ω.filter (fun S => U F ⊆ S) := by
      ext S
      simp only [Finset.mem_filter, B, U, Finset.subset_iff, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hSΩ, hFB⟩
        refine ⟨hSΩ, ?_⟩
        rintro v ⟨e, heF, hv⟩
        have heBS := hFB heF
        rcases hv with rfl | rfl | rfl
        · exact heBS.2.1
        · exact heBS.2.2.1
        · exact heBS.2.2.2
      · rintro ⟨hSΩ, hUS⟩
        refine ⟨hSΩ, ?_⟩
        intro e heF
        refine ⟨hFE heF, ?_, ?_, ?_⟩
        · exact hUS ⟨e, heF, Or.inl rfl⟩
        · exact hUS ⟨e, heF, Or.inr (Or.inl rfl)⟩
        · exact hUS ⟨e, heF, Or.inr (Or.inr rfl)⟩
    rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hc := card_powersetCard_superset (V := V) (U F) m
    rw [hcardV] at hc
    symm
    change ((Ω.filter (fun S => U F ⊆ S)).card : ℤ) = _
    rw [hc]
    split_ifs <;> simp
  have hlhs_swap :
      (∑ x5 ∈ E.powerset with x5.card ≤ 2 * t + 1,
          (-1 : ℤ) ^ x5.card *
            have x6 : ℕ :=
              (x5.biUnion fun (x6 : V × V × V) => {x6.1, x6.2.1, x6.2.2}).card;
            if x6 ≤ m then ↑(((4 : ℕ) * n - x6).choose (m - x6)) else (0 : ℤ)) =
        ∑ S ∈ Ω, ∑ F ∈ (B S).powerset.filter (fun F => F.card ≤ 2 * t + 1),
          (-1 : ℤ) ^ F.card := by
    change ∑ F ∈ E.powerset.filter (fun F => F.card ≤ 2 * t + 1),
        (-1 : ℤ) ^ F.card *
          (if (U F).card ≤ m then (((4 * n - (U F).card).choose (m - (U F).card)) : ℤ) else 0) = _
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [← Finset.sum_filter]
    congr 1
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨_, hle⟩, hFB⟩
      exact ⟨hFB, hle⟩
    · rintro ⟨hFB, hle⟩
      have hBSE : B S ⊆ E := Finset.filter_subset _ E
      exact ⟨⟨Finset.Subset.trans hFB hBSE, hle⟩, hFB⟩
  rw [hlhs_swap]
  have hpointwise : ∀ S ∈ Ω,
      (∑ F ∈ (B S).powerset.filter (fun F => F.card ≤ 2 * t + 1), (-1 : ℤ) ^ F.card) ≤
        if B S = ∅ then (1 : ℤ) else 0 := by
    intro S _
    by_cases hBe : B S = ∅
    · rw [hBe, Finset.powerset_empty, Finset.filter_singleton]
      simp
    · simp only [hBe, ↓reduceIte]
      exact bonferroni_nonempty_odd (B S) (Finset.nonempty_iff_ne_empty.mpr hBe) t
  have hle_sum :
      (∑ S ∈ Ω, ∑ F ∈ (B S).powerset.filter (fun F => F.card ≤ 2 * t + 1), (-1 : ℤ) ^ F.card) ≤
        ∑ S ∈ Ω, if B S = ∅ then (1 : ℤ) else 0 :=
    Finset.sum_le_sum hpointwise
  have hrhs_eq :
      (∑ S ∈ Ω, if B S = ∅ then (1 : ℤ) else 0) =
        ↑(Nat.card { x5 : Finset V //
          x5.card = m ∧ ∀ x6 ∈ E, ¬(x6.1 ∈ x5 ∧ x6.2.1 ∈ x5 ∧ x6.2.2 ∈ x5) }) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext S
    simp only [Ω, B, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_univ, Finset.filter_eq_empty_iff]
    exact Iff.rfl
  exact hle_sum.trans_eq hrhs_eq
