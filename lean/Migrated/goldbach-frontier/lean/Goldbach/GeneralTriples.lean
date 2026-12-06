import Goldbach.GeneralDefs
import Goldbach.PowerSavingElementary
import Goldbach.PowerSavingRowsAuxTriples

/-! Good rows supply common fine triples and signed quotients for any dyadic targets. -/

namespace Goldbach.GeneralTargets

open Finset
open scoped Classical

private lemma x_pos_of_three {X : ℕ} (hX : 3 ≤ X) : 0 < x X :=
  Nat.cast_pos.mpr (by omega)

private theorem targets_support {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) :
    Aℤ A ⊆ Icc (X : ℤ) (D X) := by
  intro i hi
  obtain ⟨n, hn, rfl⟩ := mem_map.mp hi
  obtain ⟨hlo, hhi⟩ := hA.1 n hn
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · change (X : ℤ) ≤ (n : ℤ)
    exact_mod_cast hlo
  · change (n : ℤ) ≤ ((2 * X : ℕ) : ℤ)
    exact_mod_cast hhi

theorem targets_support_nonneg {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) :
    Aℤ A ⊆ Icc 0 (D X) :=
  (targets_support hA).trans (Icc_subset_Icc_left (Int.natCast_nonneg _))

private theorem total_triples_le {X N : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p)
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

private theorem triple_quot_bounds {X N : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p)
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

/-- The diagonal and the far tail each use at most a quarter of a good row's threshold. -/
private theorem fine_rows (hdiv : ps_divisor_budget) :
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (k : ℕ), GTargets X A p → Admissible X A T p →
      W_T X A T p ≤ pieceRow X A T k →
      let total : ℝ := (tripleSet (Aℤ A) T.N).card
      let fine : ℝ := (fineTriples (Aℤ A) T.N (α_k X k) (fineWidth X T.N p)).card
      total ≤ Dv X p * (m A) ^ 2 ∧
        v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) ∧
        v X p * (m A) ^ 2 / 2 ≤ fine := by
  intro p
  obtain ⟨X₁, hX₁, hdivs⟩ := hdiv p
  have hgap : 0 < s p - 20 * ξ p := by
    change 0 < p.s - 20 * (p.s / 10000)
    linarith only [p.s_pos]
  obtain ⟨X₂, _, hlarge⟩ := ps_log_budget_of 4 (s p - 20 * ξ p) 0 hgap
  refine ⟨max X₁ X₂, hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX A T k hA hT hrow
  have hX₁' := (le_max_left X₁ X₂).trans hX
  have hX₂' := (le_max_right X₁ X₂).trans hX
  have hx := x_pos_of_three (hX₁.trans hX₁')
  have hDv : 0 < Dv X p := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hΛ : 0 < Λ X p := div_pos (mul_pos (by norm_num) hDv) hv
  have hNr : 0 < (T.N : ℝ) := by exact_mod_cast hT.2.1
  let total : ℝ := (tripleSet (Aℤ A) T.N).card
  let fine : ℝ := (fineTriples (Aℤ A) T.N (α_k X k) (fineWidth X T.N p)).card
  change total ≤ Dv X p * (m A) ^ 2 ∧
    v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) ∧
    v X p * (m A) ^ 2 / 2 ≤ fine
  have htotal : total ≤ Dv X p * (m A) ^ 2 :=
    total_triples_le hA (fun n hlo hhi => (hdivs X hX₁' n hlo hhi).1) hDv.le
  have hnorm : v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) := by
    apply le_of_mul_le_mul_left _ hNr
    calc
      _ = W_T X A T p := by rw [W_T]; ring
      _ ≤ pieceRow X A T k := hrow
      _ ≤ _ := by
        simpa only [pieceRow, fine, fineWidth, total, Aℤ, card_map, m] using
          weightedRow_bound (Aℤ A) T.M T.N hT.2.1 (Λ X p) hΛ (α_k X k)
  have hsmall : x X ^ (-s p) ≤ v X p / 4 := by
    have hbound : (4 : ℝ) ≤ x X ^ (s p - 20 * ξ p) := by simpa using hlarge X hX₂'
    have hmul := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hx.le (-s p))
    rw [← Real.rpow_add hx, show s p - 20 * ξ p + -s p = -20 * ξ p by ring] at hmul
    unfold v
    linarith only [hmul]
  have hdiag : (T.N : ℝ) * m A ≤ v X p * (m A) ^ 2 / 4 := by
    calc
      _ ≤ (m A * x X ^ (-s p)) * m A :=
        mul_le_mul_of_nonneg_right hT.2.2.2.2.1 (Nat.cast_nonneg _)
      _ = x X ^ (-s p) * (m A) ^ 2 := by ring
      _ ≤ _ := by
        simpa only [div_mul_eq_mul_div₀] using mul_le_mul_of_nonneg_right hsmall (sq_nonneg (m A))
  have htail : total / (2 * Λ X p) ≤ v X p * (m A) ^ 2 / 4 := by
    calc
      _ ≤ (Dv X p * (m A) ^ 2) / (2 * Λ X p) := div_le_div_of_nonneg_right htotal (by positivity)
      _ = _ := by
        rw [Λ]
        field_simp [hDv.ne', hv.ne']
        ring
  exact ⟨htotal, hnorm, by linarith only [hnorm, hdiag, htail]⟩

/-- Many fine triples stay fine on the prescribed fraction of the good grid points. -/
theorem common_quotients (hdiv : ps_divisor_budget) :
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), GTargets X A p → Admissible X A T p →
      Θ.Nonempty → (∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k) →
      v X p * (m A) ^ 2 / 4 ≤ ((commonTriples X A T.N Θ p).card : ℝ) ∧
      ∀ h ∈ commonQuotients X A T.N Θ p, h ≠ 0 ∧ |h| * (T.N : ℤ) ≤ (X : ℤ) ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ) := by
  intro p
  obtain ⟨X₁, hX₁, hfine⟩ := fine_rows hdiv p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A T Θ hA hT hΘ hrows
  have hx := x_pos_of_three (hX₁.trans hX)
  obtain ⟨k, hk⟩ := hΘ
  have htotal := (hfine X hX A T k hA hT (hrows k hk)).1
  refine ⟨Rows.commonTriples_card_lower ⟨k, hk⟩ (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)
    htotal (fun i hi => (hfine X hX A T i hA hT (hrows i hi)).2.2), ?_⟩
  intro h hh
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hh
  obtain ⟨htT, htGood⟩ := mem_filter.mp ht
  obtain ⟨hzero, hbound⟩ := triple_quot_bounds hA htT
  exact ⟨hzero, hbound, htGood⟩

end Goldbach.GeneralTargets
