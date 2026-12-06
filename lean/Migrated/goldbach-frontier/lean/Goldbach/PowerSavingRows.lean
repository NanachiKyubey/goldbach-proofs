import Goldbach.PowerSavingDefs
import Goldbach.PowerSavingRowsAuxMean
import Goldbach.PowerSavingRowsAuxTriples

/-!
# Weighted rows and common quotients

The Fejér sieve bounds each cutoff mode on low rows. The shell residual and the
pointwise arc bound then force a piece with many good points. Good rows give
fine triples, and double counting finds triples shared by many grid points.
-/

namespace Goldbach

open Finset
open scoped Classical

private lemma x_pos_of_three {X : ℕ} (hX : 3 ≤ X) : 0 < x X :=
  Nat.cast_pos.mpr (by omega)

private lemma ξ_pos (p : PSExponents) : 0 < ξ p := by
  exact div_pos p.s_pos (by norm_num)

private lemma exists_const_le_rpow (C h : ℝ) (hh : 0 < h) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → C ≤ x X ^ h := by
  let threshold := (max C 1) ^ (1 / h)
  refine ⟨max 3 ⌈threshold⌉₊, le_max_left _ _, ?_⟩
  intro X hX
  have hthr : threshold ≤ x X :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 3 ⌈threshold⌉₊).trans hX))
  have hbase : 0 ≤ max C 1 := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  calc
    C ≤ max C 1 := le_max_left _ _
    _ = threshold ^ h := by
      dsimp only [threshold]
      rw [← Real.rpow_mul hbase, one_div_mul_cancel hh.ne', Real.rpow_one]
    _ ≤ x X ^ h := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hthr hh.le

private lemma grid_no_wrap {X M N : ℕ} (hX : 3 ≤ X) (hprod : M * N ≤ Y X) :
    D X + 4 * (M : ℤ) * (N : ℤ) < (P X : ℤ) := by
  have hMN : (M : ℤ) * (N : ℤ) ≤ 2 * (X : ℤ) := by
    unfold Y at hprod
    exact_mod_cast hprod
  have hX₁ : (1 : ℤ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  unfold D Y P
  push_cast
  nlinarith only [hMN, hX₁, mul_nonneg (Int.natCast_nonneg X) (sub_nonneg.mpr hX₁)]

/-- Control the full piece on any part of the spectrum where its row is small. -/
theorem ps_piece_bad_mass_of : ps_piece_bad_mass := by
  intro p
  refine ⟨3, le_rfl, ?_⟩
  intro X hX A T E hA hT hE hrow
  obtain ⟨hM, hN, hprod, _, _, hcoeff, hmodes⟩ := hT
  have hx := x_pos_of_three hX
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hm : 0 < m A := by
    change 0 < (A.card : ℝ)
    rw [hA.2]
    exact (Real.rpow_pos_of_pos hx _).trans_le (Nat.le_ceil _)
  have hAne : (Aℤ A).Nonempty := by
    apply card_pos.mp
    simpa only [Aℤ, card_map] using (Nat.cast_pos.mp hm)
  have hgrid : E ⊆ range (P X) := fun _ hk => (mem_filter.mp (hE hk)).1
  have hspec : ∀ k ∈ E, η X p * ((Aℤ A).card : ℝ) ≤ ‖gridFourier (Aℤ A) (P X) k‖ := by
    intro k hk
    simpa only [Aℤ, card_map, m] using (mem_filter.mp (hE hk)).2
  have hprod' : (T.M : ℝ) * (T.N : ℝ) ≤ 2 * x X := by
    unfold Y at hprod
    unfold x
    exact_mod_cast hprod
  have hcoefloss : Bcoef X p ^ 4 / η X p ^ 2 = x X ^ (6 * ξ p) := by
    unfold Bcoef η
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_sub hx]
    congr 1
    norm_num
    ring
  let Z (h : ℕ) (α : ℝ) := bilinSum (T.a h) (T.b h) T.M T.N α
  let bound : ℝ := 8 * x X ^ (1 + 6 * ξ p) * v X p
  have hmode (h : ℕ) : gridMean (P X) E (Z h) ≤ bound := by
    have hs := weighted_schur (Aℤ A) (D X) (P X) T.M T.N
      (Rows.targets_support_nonneg hA) (grid_no_wrap hX hprod) hM hN E hgrid
      (η X p) (W_T X A T p) hη (by unfold W_T; positivity) hAne hspec hrow
      (T.a h) (T.b h) (Bcoef X p) (Bcoef X p) (fun i => (hcoeff h i).1) (fun i => (hcoeff h i).2)
    calc
      _ ≤ (4 * (T.M : ℝ) * Bcoef X p ^ 2 * Bcoef X p ^ 2 * (P X : ℝ) * W_T X A T p /
          (η X p * m A) ^ 2) / (P X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP.le
        simpa only [Aℤ, card_map, m, Z, gridPoint] using hs
      _ = 4 * ((T.M : ℝ) * (T.N : ℝ)) * v X p * (Bcoef X p ^ 4 / η X p ^ 2) := by
        rw [W_T]
        field_simp [hP.ne', hη.ne', hm.ne']
      _ ≤ 4 * (2 * x X) * v X p * (Bcoef X p ^ 4 / η X p ^ 2) := by
        gcongr
      _ = bound := by
        dsimp only [bound]
        rw [hcoefloss, Real.rpow_add hx 1 (6 * ξ p), Real.rpow_one]
        ring
  have hw (h : ℕ) (hh : h ∈ range (U_N T.N)) : 0 ≤ modeWeight T.N h := by
    have hupper : (h : ℝ) ≤ (U_N T.N : ℝ) := Nat.cast_le.mpr (mem_range.mp hh).le
    unfold modeWeight
    exact div_nonneg (by norm_num) (add_nonneg zero_le_one
      (le_min (Nat.cast_nonneg h) (sub_nonneg.mpr hupper)))
  have hbound : 0 ≤ bound :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _)) hv.le
  calc
    _ ≤ (∑ h ∈ range (U_N T.N), modeWeight T.N h) ^ 2 * bound :=
      Rows.gridMean_weighted_sum_le (P X) E (range (U_N T.N)) _ Z bound hw (fun h _ => hmode h)
    _ ≤ Bcoef X p ^ 2 * bound :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hmodes 2) hbound
    _ = _ := by
      dsimp only [Bcoef, bound]
      rw [← Real.rpow_mul_natCast hx.le]
      calc
        _ = 8 * (x X ^ (1 + 6 * ξ p) * x X ^ (ξ p * 2)) * v X p := by push_cast; ring
        _ = _ := by
          rw [← Real.rpow_add hx, show 1 + 6 * ξ p + ξ p * 2 = 1 + 8 * ξ p by ring]

private lemma low_piece_family_bound {X : ℕ} {p : PSExponents} (hx : 0 < x X)
    (hlarge : 2048 ≤ x X ^ (10 * ξ p)) :
    (x X ^ ξ p) ^ 2 * (8 * x X ^ (1 + 8 * ξ p) * v X p) ≤ x X / 256 := by
  have hmul := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hx.le (1 - 10 * ξ p))
  rw [← Real.rpow_add hx, show 10 * ξ p + (1 - 10 * ξ p) = 1 by ring, Real.rpow_one] at hmul
  calc
    _ = 8 * ((x X ^ (ξ p * 2) * x X ^ (1 + 8 * ξ p)) * x X ^ (-20 * ξ p)) := by
      rw [v, ← Real.rpow_mul_natCast hx.le]
      push_cast
      ring
    _ = 8 * x X ^ (1 - 10 * ξ p) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      rw [show ξ p * 2 + (1 + 8 * ξ p) + -20 * ξ p = 1 - 10 * ξ p by ring]
    _ ≤ _ := by linarith only [hmul]

/-- A massive subshell supplies a single rectangle with many good rows for all modes. -/
theorem ps_good_piece_of (hbox : ps_box_package) (harcs : ps_arc_bounds) : ps_good_piece := by
  intro H p
  obtain ⟨X₁, hX₁, hpackage⟩ := hbox H p
  obtain ⟨X₂, _, harc⟩ := harcs H p
  obtain ⟨X₃, _, hbad⟩ := ps_piece_bad_mass_of p
  obtain ⟨X₄, _, hlarge⟩ := exists_const_le_rpow 2048 (10 * ξ p) (by linarith only [ξ_pos p])
  refine ⟨max (max X₁ X₂) (max X₃ X₄), hX₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X hX A E hA hE hmass
  simp only [max_le_iff] at hX
  obtain ⟨⟨hX₁', hX₂'⟩, ⟨hX₃', hX₄'⟩⟩ := hX
  have hX3 : 3 ≤ X := hX₁.trans hX₁'
  have hx := x_pos_of_three hX3
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  obtain ⟨l, T, hl, hT, hres⟩ := hpackage X hX₁' A hA
  let G := (univ : Finset (Fin l)).biUnion fun i => 𝒢_T X A (T i) E p
  let bad := E \ G
  have hG : G ⊆ E := biUnion_subset.mpr (fun _ _ => filter_subset _ _)
  have hbadShell : bad ⊆ ℋ X A p := sdiff_subset.trans hE
  have hbadSpec : bad ⊆ Spec X A p := hbadShell.trans (filter_subset _ _)
  have hbadRows (i : Fin l) : ∀ k ∈ bad, pieceRow X A (T i) k ≤ W_T X A (T i) p := by
    intro k hk
    obtain ⟨hkE, hkG⟩ := mem_sdiff.mp hk
    exact le_of_not_ge (fun hkrow => hkG (mem_biUnion.mpr
      ⟨i, mem_univ i, mem_filter.mpr ⟨hkE, hkrow⟩⟩))
  have hresid : gridMean (P X) bad (residual X T) ≤ x X / 256 := by
    have hsq : Real.sqrt (gridMean (P X) (ℋ X A p) (residual X T)) ^ 2 ≤
        (Real.sqrt (x X) / 16) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hres 2
    rw [Real.sq_sqrt (Rows.gridMean_nonneg _ _ _), div_pow, Real.sq_sqrt hx.le] at hsq
    exact (Rows.gridMean_mono (P X) hbadShell (residual X T)).trans
      (by simpa only [show (16 : ℝ) ^ 2 = 256 by norm_num] using hsq)
  let pieces : ℝ → ℂ := fun α => ∑ i, (T i).val α
  let B : ℝ := 8 * x X ^ (1 + 8 * ξ p) * v X p
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _))
    (Real.rpow_nonneg hx.le _)
  have hpieces : gridMean (P X) bad pieces ≤ x X / 256 := by
    have hsum := Rows.gridMean_weighted_sum_le (P X) bad (univ : Finset (Fin l))
      (fun _ => 1) (fun i => (T i).val) B (fun _ _ => zero_le_one)
      (fun i _ => hbad X hX₃' A (T i) bad hA (hT i) hbadSpec (hbadRows i))
    have hweight : gridMean (P X) bad pieces ≤ (l : ℝ) ^ 2 * B := by simpa [pieces] using hsum
    calc
      _ ≤ (l : ℝ) ^ 2 * B := hweight
      _ ≤ (x X ^ ξ p) ^ 2 * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg l) hl 2) hB
      _ ≤ _ := low_piece_family_bound hx (hlarge X hX₄')
  have hFbad : gridMean (P X) bad (F X) ≤ x X / 64 := by
    have hdecomp : F X = fun α => residual X T α + pieces α := by
      funext α
      simp only [residual, pieces, sub_add_cancel]
    calc
      _ ≤ 2 * gridMean (P X) bad (residual X T) + 2 * gridMean (P X) bad pieces := by
        rw [hdecomp]
        exact Rows.gridMean_add_le _ _ _ _
      _ ≤ _ := by linarith only [hresid, hpieces]
  have hF (k : ℕ) : ‖F X (α_k X k)‖ ^ 2 ≤ x X ^ (3 / 2 + 2 * ξ p) := by
    have hu := (harc X hX₂' (α_k X k) (chosenArc X k).val
      ((chosenArc X k).property hX3)).2.2.2.1
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  by_contra hno
  have hcard (i : Fin l) : ((𝒢_T X A (T i) E p).card : ℝ) ≤ goodCountLower X p :=
    le_of_not_ge (fun hi => hno ⟨T i, hT i, hi⟩)
  have hgc : 0 ≤ goodCountLower X p :=
    div_nonneg (mul_nonneg hP.le (Real.rpow_nonneg hx.le _)) (by norm_num)
  have hGcard : (G.card : ℝ) ≤ x X ^ ξ p * goodCountLower X p := by
    calc
      _ ≤ ∑ i : Fin l, ((𝒢_T X A (T i) E p).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := univ) (t := fun i : Fin l => 𝒢_T X A (T i) E p))
      _ ≤ ∑ _ : Fin l, goodCountLower X p := sum_le_sum fun i _ => hcard i
      _ = (l : ℝ) * goodCountLower X p := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hgc
  have hGmass : gridMean (P X) G (F X) ≤ x X / 16 := by
    calc
      _ ≤ (∑ _ ∈ G, x X ^ (3 / 2 + 2 * ξ p)) / (P X : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun k _ => hF k) hP.le
      _ = (G.card : ℝ) * x X ^ (3 / 2 + 2 * ξ p) / (P X : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (x X ^ ξ p * goodCountLower X p) * x X ^ (3 / 2 + 2 * ξ p) / (P X : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hGcard (Real.rpow_nonneg hx.le _)) hP.le
      _ = _ := by
        unfold goodCountLower
        calc
          _ = ((x X ^ ξ p * x X ^ (-1 / 2 - 3 * ξ p)) * x X ^ (3 / 2 + 2 * ξ p)) / 16 := by
            field_simp [hP.ne']
          _ = _ := by
            rw [← Real.rpow_add hx, ← Real.rpow_add hx,
              show ξ p + (-1 / 2 - 3 * ξ p) + (3 / 2 + 2 * ξ p) = 1 by ring, Real.rpow_one]
  have hsplit := Rows.gridMean_sdiff_add (P X) hG (F X)
  change gridMean (P X) bad (F X) + gridMean (P X) G (F X) = gridMean (P X) E (F X) at hsplit
  linarith only [hsplit, hmass, hFbad, hGmass, hx]

/-- The diagonal and the far tail each use at most a quarter of a good row's threshold. -/
theorem ps_fine_rows_of (hdiv : ps_divisor_budget) : ps_fine_rows := by
  intro p
  obtain ⟨X₁, hX₁, hdivs⟩ := hdiv p
  have hgap : 0 < s p - 20 * ξ p := by
    change 0 < p.s - 20 * (p.s / 10000)
    linarith only [p.s_pos]
  obtain ⟨X₂, _, hlarge⟩ := exists_const_le_rpow 4 (s p - 20 * ξ p) hgap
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
    Rows.total_triples_le hA (fun n hlo hhi => (hdivs X hX₁' n hlo hhi).1) hDv.le
  have hnorm : v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) := by
    apply le_of_mul_le_mul_left _ hNr
    calc
      _ = W_T X A T p := by rw [W_T]; ring
      _ ≤ pieceRow X A T k := hrow
      _ ≤ _ := by
        simpa only [pieceRow, fine, fineWidth, total, Aℤ, card_map, m] using
          weightedRow_bound (Aℤ A) T.M T.N hT.2.1 (Λ X p) hΛ (α_k X k)
  have hsmall : x X ^ (-s p) ≤ v X p / 4 := by
    have hmul := mul_le_mul_of_nonneg_right (hlarge X hX₂') (Real.rpow_nonneg hx.le (-s p))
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
theorem ps_common_quotients_of (hdiv : ps_divisor_budget) : ps_common_quotients := by
  intro p
  obtain ⟨X₁, hX₁, hfine⟩ := ps_fine_rows_of hdiv p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A T Θ hA hT hΘ _ hrows
  have hx := x_pos_of_three (hX₁.trans hX)
  obtain ⟨k, hk⟩ := hΘ
  have htotal := (hfine X hX A T k hA hT (hrows k hk)).1
  refine ⟨Rows.commonTriples_card_lower ⟨k, hk⟩ (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)
    htotal (fun i hi => (hfine X hX A T i hA hT (hrows i hi)).2.2), ?_⟩
  intro h hh
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hh
  obtain ⟨htT, htGood⟩ := mem_filter.mp ht
  obtain ⟨hzero, hbound⟩ := Rows.triple_quot_bounds hA htT
  exact ⟨hzero, hbound, htGood⟩

end Goldbach
