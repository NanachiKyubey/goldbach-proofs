import Goldbach.PowerSavingDefs

/-! Divisor and incidence counts for the fine triples and their signed quotients. -/

namespace Goldbach.Rows

open Finset
open scoped Classical

theorem targets_support {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : Targets X A p) :
    Aℤ A ⊆ Icc (X : ℤ) (D X) := by
  intro i hi
  obtain ⟨n, hn, rfl⟩ := mem_map.mp hi
  obtain ⟨hlo, hhi⟩ := (Exc.mem_sumFailures.mp (hA.1 hn)).1
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · change (X : ℤ) ≤ (n : ℤ)
    exact_mod_cast hlo
  · change (n : ℤ) ≤ ((2 * X : ℕ) : ℤ)
    exact_mod_cast hhi

theorem targets_support_nonneg {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : Targets X A p) :
    Aℤ A ⊆ Icc 0 (D X) :=
  (targets_support hA).trans (Icc_subset_Icc_left (Int.natCast_nonneg _))

theorem total_triples_le {X N : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : Targets X A p)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * X → (n.divisors.card : ℝ) ≤ Dv X p)
    (hDv : 0 ≤ Dv X p) :
    ((tripleSet (Aℤ A) N).card : ℝ) ≤ Dv X p * (m A) ^ 2 := by
  have hshort (h : ℤ) (hlo : 1 ≤ |h|) (hhi : |h| ≤ D X) :
      ((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ∣ h).card ≤ ⌊Dv X p⌋₊ := by
    have hpos : 1 ≤ h.natAbs := by
      have hc : (1 : ℤ) ≤ (h.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact hlo
      exact_mod_cast hc
    have hupper : h.natAbs ≤ 2 * X := by
      have hc : (h.natAbs : ℤ) ≤ ((2 * X : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hhi
      exact_mod_cast hc
    refine (card_le_card (t := h.natAbs.divisors) ?_).trans
      (Nat.le_floor (hdiv h.natAbs hpos (by omega)))
    intro n hn
    obtain ⟨q, hq⟩ := (mem_filter.mp hn).2
    refine Nat.mem_divisors.mpr ⟨⟨q.natAbs, ?_⟩, by omega⟩
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hq
  calc
    _ ≤ (⌊Dv X p⌋₊ : ℝ) * (m A) ^ 2 := by
      have ht := tripleSet_card_le (Aℤ A) (D X) N ⌊Dv X p⌋₊ (targets_support_nonneg hA) hshort
      rw [Aℤ, card_map] at ht
      unfold m
      exact_mod_cast ht
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le hDv) (sq_nonneg _)

theorem triple_quot_bounds {X N : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : Targets X A p)
    {t : (ℤ × ℤ) × ℕ} (ht : t ∈ tripleSet (Aℤ A) N) :
    tripleQuot t ≠ 0 ∧ |tripleQuot t| * (N : ℤ) ≤ (X : ℤ) := by
  obtain ⟨ht, hne, hdvd⟩ := mem_filter.mp ht
  obtain ⟨hab, hn⟩ := mem_product.mp ht
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have ha' := mem_Icc.mp (targets_support hA ha)
  have hb' := mem_Icc.mp (targets_support hA hb)
  have hn' : (N : ℤ) ≤ t.2 := by exact_mod_cast (mem_Ico.mp hn).1
  have hmul : tripleQuot t * (t.2 : ℤ) = t.1.1 - t.1.2 := Int.ediv_mul_cancel hdvd
  refine ⟨fun he => hne (sub_eq_zero.mp ?_), ?_⟩
  · simpa only [he, zero_mul] using hmul.symm
  · calc
      |tripleQuot t| * (N : ℤ) ≤ |tripleQuot t| * (t.2 : ℤ) :=
        mul_le_mul_of_nonneg_left hn' (abs_nonneg _)
      _ = |t.1.1 - t.1.2| := by rw [← hmul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      _ ≤ (X : ℤ) := by
        simp only [D, Y, Nat.cast_mul, Nat.cast_ofNat] at ha' hb'
        exact abs_le.mpr ⟨by omega, by omega⟩

private lemma sum_fine_card_eq_sum_witnesses (X N : ℕ) (Z : Finset ℤ) (Θ : Finset ℕ) (width : ℝ) :
    ∑ k ∈ Θ, ((fineTriples Z N (α_k X k) width).card : ℝ) =
      ∑ t ∈ tripleSet Z N, (witnessCount (P X) Θ (tripleQuot t) width : ℝ) := by
  let close (k : ℕ) (t : (ℤ × ℤ) × ℕ) := torusDist ((tripleQuot t : ℝ) * α_k X k) ≤ width
  change (∑ k ∈ Θ, (((tripleSet Z N).filter (close k)).card : ℝ)) =
    ∑ t ∈ tripleSet Z N, ((Θ.filter (fun k => close k t)).card : ℝ)
  calc
    _ = ∑ k ∈ Θ, ∑ t ∈ tripleSet Z N, if close k t then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun k _ => ?_
      rw [card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, close]
    _ = ∑ t ∈ tripleSet Z N, ∑ k ∈ Θ, if close k t then (1 : ℝ) else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun t _ => ?_
      rw [card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem commonTriples_card_lower {X N : ℕ} {A Θ : Finset ℕ} {p : PSExponents}
    (hΘ : Θ.Nonempty) (hDv : 0 < Dv X p) (hv : 0 < v X p)
    (htotal : ((tripleSet (Aℤ A) N).card : ℝ) ≤ Dv X p * (m A) ^ 2)
    (hfine : ∀ k ∈ Θ,
      v X p * (m A) ^ 2 / 2 ≤ ((fineTriples (Aℤ A) N (α_k X k) (fineWidth X N p)).card : ℝ)) :
    v X p * (m A) ^ 2 / 4 ≤ ((commonTriples X A N Θ p).card : ℝ) := by
  let triples := tripleSet (Aℤ A) N
  let R : ℝ := Θ.card
  let witnesses (t : (ℤ × ℤ) × ℕ) : ℝ := witnessCount (P X) Θ (tripleQuot t) (fineWidth X N p)
  let isCommon (t : (ℤ × ℤ) × ℕ) : Prop := ω X p * R ≤ witnesses t
  have hR : 0 < R := Nat.cast_pos.mpr (card_pos.mpr hΘ)
  have hω : 0 ≤ ω X p := div_nonneg hv.le (mul_nonneg (by norm_num) hDv.le)
  have hcount : R * (v X p * (m A) ^ 2 / 2) ≤ ∑ t ∈ triples, witnesses t := by
    calc
      _ = ∑ _ ∈ Θ, v X p * (m A) ^ 2 / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Θ, ((fineTriples (Aℤ A) N (α_k X k) (fineWidth X N p)).card : ℝ) :=
        sum_le_sum hfine
      _ = _ := sum_fine_card_eq_sum_witnesses X N (Aℤ A) Θ (fineWidth X N p)
  have hωDv : ω X p * Dv X p = v X p / 4 := by
    rw [ω]
    field_simp [hDv.ne']
  have hupper : (∑ t ∈ triples, witnesses t) ≤
      ((commonTriples X A N Θ p).card : ℝ) * R + R * (v X p * (m A) ^ 2 / 4) := by
    rw [← sum_filter_add_sum_filter_not triples isCommon witnesses]
    refine add_le_add ?_ ?_
    · calc
        ∑ t ∈ triples.filter isCommon, witnesses t ≤ ∑ _ ∈ triples.filter isCommon, R :=
          sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le _ _)
        _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl
    · calc
        ∑ t ∈ triples.filter (fun t => ¬ isCommon t), witnesses t ≤
            ∑ _ ∈ triples.filter (fun t => ¬ isCommon t), ω X p * R :=
          sum_le_sum fun _ ht => le_of_not_ge (mem_filter.mp ht).2
        _ = ((triples.filter (fun t => ¬ isCommon t)).card : ℝ) * (ω X p * R) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (triples.card : ℝ) * (ω X p * R) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (mul_nonneg hω hR.le)
        _ ≤ (Dv X p * (m A) ^ 2) * (ω X p * R) :=
          mul_le_mul_of_nonneg_right htotal (mul_nonneg hω hR.le)
        _ = (ω X p * Dv X p) * (m A) ^ 2 * R := by ring
        _ = _ := by rw [hωDv]; ring
  apply le_of_mul_le_mul_right _ hR
  linarith only [hcount, hupper]

end Goldbach.Rows
