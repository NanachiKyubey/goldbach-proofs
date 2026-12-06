import Goldbach.GeneralBoxes
import Goldbach.GeneralTriples
import Goldbach.PowerSavingRowsAuxMean

/-! The shell mass and weighted row upper bounds force many good rows in one piece. -/

namespace Goldbach.GeneralTargets

open Finset
open scoped Classical

private lemma x_pos_of_three {X : ℕ} (hX : 3 ≤ X) : 0 < x X :=
  Nat.cast_pos.mpr (by omega)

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
private theorem piece_bad_mass {X : ℕ} {A : Finset ℕ} {T : Piece} {E : Finset ℕ}
    {p : PSExponents} (hX : 3 ≤ X) (hA : GTargets X A p) (hT : Admissible X A T p)
    (hE : E ⊆ Spec X A p) (hrow : ∀ k ∈ E, pieceRow X A T k ≤ W_T X A T p) :
    gridMean (P X) E T.val ≤ 8 * x X ^ (1 + 8 * ξ p) * v X p := by
  obtain ⟨hM, hN, hprod, _, _, hcoeff, hmodes⟩ := hT
  have hx := x_pos_of_three hX
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hm : 0 < m A := (Real.rpow_pos_of_pos hx _).trans_le (target_card_lower hA)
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
      (targets_support_nonneg hA) (grid_no_wrap hX hprod) hM hN E hgrid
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
    (hlarge : 2048 ≤ x X ^ (10 * ξ p - coefficientSaving p)) :
    (x X ^ ξ p) ^ 2 * (8 * x X ^ (1 + 8 * ξ p) * v X p) ≤ gapSize X p / 256 := by
  calc
    _ = 8 * ((x X ^ (ξ p * 2) * x X ^ (1 + 8 * ξ p)) * x X ^ (-20 * ξ p)) := by
      rw [v, ← Real.rpow_mul_natCast hx.le]
      push_cast
      ring
    _ = 8 * x X ^ (1 - 10 * ξ p) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      rw [show ξ p * 2 + (1 + 8 * ξ p) + -20 * ξ p = 1 - 10 * ξ p by ring]
    _ ≤ _ := mass_budget p hx (C := 8) (K := 256) (loss := 10 * ξ p) (by norm_num)
      (by simpa only [show (8 : ℝ) * 256 = 2048 by norm_num] using hlarge)

/-- A massive subshell supplies a single rectangle with many good rows for all modes. -/
theorem good_piece (hbox : BoxPackage) (harcs : ps_arc_bounds) : GoodPiece := by
  intro H p
  obtain ⟨X₁, hX₁, hpackage⟩ := hbox p
  obtain ⟨X₂, _, harc⟩ := harcs H p
  have hmargin : 0 < 10 * ξ p - coefficientSaving p := by
    unfold coefficientSaving
    linarith only [PowerSavingShell.xi_pos p]
  obtain ⟨X₃, _, hlarge⟩ := ps_log_budget_of 2048 _ 0 hmargin
  refine ⟨max X₁ (max X₂ X₃), hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX A E hA hShell hE hmass
  simp only [max_le_iff] at hX
  obtain ⟨hX₁', hX₂', hX₃'⟩ := hX
  have hX3 : 3 ≤ X := hX₁.trans hX₁'
  have hx := x_pos_of_three hX3
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  obtain ⟨l, T, hl, hT, hres⟩ := hpackage X hX₁' A (target_card_lower hA) hShell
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
  have hresid : gridMean (P X) bad (residual X T) ≤ gapSize X p / 256 :=
    (Rows.gridMean_mono (P X) hbadShell (residual X T)).trans hres
  let pieces : ℝ → ℂ := fun α => ∑ i, (T i).val α
  let B : ℝ := 8 * x X ^ (1 + 8 * ξ p) * v X p
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _))
    (Real.rpow_nonneg hx.le _)
  have hpieces : gridMean (P X) bad pieces ≤ gapSize X p / 256 := by
    have hsum := Rows.gridMean_weighted_sum_le (P X) bad (univ : Finset (Fin l))
      (fun _ => 1) (fun i => (T i).val) B (fun _ _ => zero_le_one)
      (fun i _ => piece_bad_mass hX3 hA (hT i) hbadSpec (hbadRows i))
    have hweight : gridMean (P X) bad pieces ≤ (l : ℝ) ^ 2 * B := by simpa [pieces] using hsum
    calc
      _ ≤ (l : ℝ) ^ 2 * B := hweight
      _ ≤ (x X ^ ξ p) ^ 2 * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg l) hl 2) hB
      _ ≤ _ := low_piece_family_bound hx (by simpa using hlarge X hX₃')
  have hFbad : gridMean (P X) bad (F X) ≤ gapSize X p / 64 := by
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
  have hcard (i : Fin l) : ((𝒢_T X A (T i) E p).card : ℝ) ≤ goodCount X p :=
    le_of_not_ge (fun hi => hno ⟨T i, hT i, hi⟩)
  have hgc : 0 ≤ goodCount X p :=
    div_nonneg (mul_nonneg hP.le (Real.rpow_nonneg hx.le _)) (by norm_num)
  have hGcard : (G.card : ℝ) ≤ x X ^ ξ p * goodCount X p := by
    calc
      _ ≤ ∑ i : Fin l, ((𝒢_T X A (T i) E p).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := univ) (t := fun i : Fin l => 𝒢_T X A (T i) E p))
      _ ≤ ∑ _ : Fin l, goodCount X p := sum_le_sum fun i _ => hcard i
      _ = (l : ℝ) * goodCount X p := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hgc
  have hGmass : gridMean (P X) G (F X) ≤ gapSize X p / 16 := by
    calc
      _ ≤ (G.card : ℝ) / P X * x X ^ (3 / 2 + 2 * ξ p) :=
        gridMean_le_card_mul fun k _ => hF k
      _ ≤ (x X ^ ξ p * goodCount X p) / P X * x X ^ (3 / 2 + 2 * ξ p) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGcard hP.le) (by positivity)
      _ = _ := by
        unfold goodCount gapSize
        calc
          _ = ((x X ^ ξ p * x X ^ (-1 / 2 - 3 * ξ p - coefficientSaving p)) *
              x X ^ (3 / 2 + 2 * ξ p)) / 16 := by field_simp [hP.ne']
          _ = _ := by
            rw [← Real.rpow_add hx, ← Real.rpow_add hx]
            congr 2
            ring
  have hsplit := Rows.gridMean_sdiff_add (P X) hG (F X)
  change gridMean (P X) bad (F X) + gridMean (P X) G (F X) = gridMean (P X) E (F X) at hsplit
  linarith only [hsplit, hmass, hFbad, hGmass, gapSize_pos hx p]

end Goldbach.GeneralTargets
