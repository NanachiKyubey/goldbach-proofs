import Goldbach.EnergyKBoxes

/-!
# Bad rows of the `2k`-th moment and one good piece

In the weighted Schur test the majorant `|Â|^(2k)/(η'm)^(2k)` replaces `|Â|²/(ηm)²`. With the row
height `v N m^(2k)` the Schur denominator is `η'^(2k) m^(2k) ≥ x^(-2ξ) m^(2k)`, so a piece's mean
square on rows below the height is at most `8 x^(1+8ξ) v`, as for `k = 1`. A massive subshell
therefore contains many good rows of one piece.
-/

namespace Goldbach.EnergyK

open Finset
open scoped Classical

/-- No wrap-around on the grid for `k`-fold sums and rectangles of volume at most `2X`. -/
lemma grid_no_wrap_k {X M N k : ℕ} (hX : 1 ≤ X) (hkX : k ≤ X) (hprod : M * N ≤ Y X) :
    ((k * (2 * X) : ℕ) : ℤ) + 4 * (M : ℤ) * (N : ℤ) < (P X : ℤ) := by
  have hMN : (M : ℤ) * (N : ℤ) ≤ 2 * (X : ℤ) := by
    unfold Y at hprod
    exact_mod_cast hprod
  have hk : (k : ℤ) ≤ X := by exact_mod_cast hkX
  have hX₁ : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℤ) ≤ X := by positivity
  unfold P
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hk hX0, mul_le_mul_of_nonneg_left hX₁ hX0]

/-- Control a whole piece on any part of the spectrum where its `2k`-th moment row is small. -/
theorem piece_bad_mass_k {X : ℕ} {A : Finset ℕ} {T : Piece} {E : Finset ℕ} {p : PSExponents}
    {k : ℕ} (hX : 3 ≤ X) (hkX : k ≤ X) (hA : EnergyTargets X A p k)
    (hT : Admissible X (refA X p) T p) (hE : E ⊆ SpecK X A p k)
    (hrow : ∀ j ∈ E, pieceRowK X A k T j ≤ W_TK X A k T p) :
    gridMean (P X) E T.val ≤ 8 * x X ^ (1 + 8 * ξ p) * v X p := by
  obtain ⟨hM, hN, hprod, _, _, hcoeff, hmodes⟩ := hT
  have hx1 : 1 ≤ x X := PowerSavingShell.one_le_x (by omega)
  have hx : 0 < x X := lt_of_lt_of_le one_pos hx1
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hη : 0 < η X (specExp p k) := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hm := m_pos_of_targets hA
  have hgrid : E ⊆ range (P X) := fun _ hj => (mem_filter.mp (hE hj)).1
  let c₀ : ℝ := (η X (specExp p k) * m A) ^ k
  have hc₀ : 0 < c₀ := pow_pos (mul_pos hη hm) _
  have hspec : ∀ j ∈ E, c₀ ≤ ‖gridFourierMap (tuples A k) tupleSum (P X) j‖ := by
    intro j hj
    rw [gridFourierMap_tuples, norm_pow]
    exact pow_le_pow_left₀ (mul_nonneg hη.le hm.le) (mem_filter.mp (hE hj)).2 k
  have hc₀sq : m A ^ (2 * k) ≤ x X ^ (2 * ξ p) * c₀ ^ 2 := by
    have hlow := eta_pow_lower hx1 p k
    have hsq : c₀ ^ 2 = η X (specExp p k) ^ (2 * k) * m A ^ (2 * k) := by
      simp only [c₀]
      rw [← pow_mul, mul_pow, mul_comm k 2]
    have hxx : x X ^ (2 * ξ p) * x X ^ (-(2 * ξ p)) = 1 := by
      rw [← Real.rpow_add hx]
      simp
    rw [hsq]
    calc
      m A ^ (2 * k) = (x X ^ (2 * ξ p) * x X ^ (-(2 * ξ p))) * m A ^ (2 * k) := by
        rw [hxx, one_mul]
      _ ≤ (x X ^ (2 * ξ p) * η X (specExp p k) ^ (2 * k)) * m A ^ (2 * k) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm.le _)
        exact mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hx.le _)
      _ = _ := by ring
  have hprod' : (T.M : ℝ) * (T.N : ℝ) ≤ 2 * x X := by
    unfold Y at hprod
    unfold x
    exact_mod_cast hprod
  have hcoefloss : Bcoef X p ^ 4 * x X ^ (2 * ξ p) = x X ^ (6 * ξ p) := by
    unfold Bcoef
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  let Z (h : ℕ) (α : ℝ) := bilinSum (T.a h) (T.b h) T.M T.N α
  let bound : ℝ := 8 * x X ^ (1 + 6 * ξ p) * v X p
  have hmode (h : ℕ) : gridMean (P X) E (Z h) ≤ bound := by
    have hs := weighted_schur_map (tuples A k) tupleSum ((k * (2 * X) : ℕ) : ℤ) (P X) T.M T.N
      (fun t ht => tupleSum_mem (support_of_failures hA.1) ht)
      (grid_no_wrap_k (by omega) hkX hprod) hM hN E hgrid c₀ (W_TK X A k T p) hc₀
      (by unfold W_TK; positivity) hspec hrow
      (T.a h) (T.b h) (Bcoef X p) (Bcoef X p) (fun i => (hcoeff h i).1) (fun i => (hcoeff h i).2)
    have hW : W_TK X A k T p / c₀ ^ 2 ≤ v X p * (T.N : ℝ) * x X ^ (2 * ξ p) := by
      rw [div_le_iff₀ (pow_pos hc₀ 2)]
      calc
        W_TK X A k T p = v X p * (T.N : ℝ) * m A ^ (2 * k) := rfl
        _ ≤ v X p * (T.N : ℝ) * (x X ^ (2 * ξ p) * c₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hc₀sq (by positivity)
        _ = _ := by ring
    have hBc : 0 ≤ Bcoef X p := Real.rpow_nonneg hx.le _
    calc
      _ ≤ (4 * (T.M : ℝ) * Bcoef X p ^ 2 * Bcoef X p ^ 2 * (P X : ℝ) * W_TK X A k T p /
          c₀ ^ 2) / (P X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP.le
        simpa only [Z, gridPoint] using hs
      _ = 4 * (T.M : ℝ) * Bcoef X p ^ 4 * (W_TK X A k T p / c₀ ^ 2) := by
        field_simp
        try ring
      _ ≤ 4 * (T.M : ℝ) * Bcoef X p ^ 4 * (v X p * (T.N : ℝ) * x X ^ (2 * ξ p)) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 4 * ((T.M : ℝ) * (T.N : ℝ)) * v X p * (Bcoef X p ^ 4 * x X ^ (2 * ξ p)) := by ring
      _ ≤ 4 * (2 * x X) * v X p * (Bcoef X p ^ 4 * x X ^ (2 * ξ p)) := by gcongr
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

private lemma low_piece_family_bound_k {X : ℕ} {p : PSExponents} (hx : 0 < x X)
    (hlarge : 2048 ≤ x X ^ (10 * ξ p)) :
    (x X ^ ξ p) ^ 2 * (8 * x X ^ (1 + 8 * ξ p) * v X p) ≤ x X / 256 := by
  have heq : (x X ^ ξ p) ^ 2 * (8 * x X ^ (1 + 8 * ξ p) * v X p) =
      8 * x X ^ (1 - 10 * ξ p) := by
    rw [v, ← Real.rpow_mul_natCast hx.le]
    calc
      _ = 8 * (x X ^ (ξ p * ((2 : ℕ) : ℝ)) * x X ^ (1 + 8 * ξ p) * x X ^ (-20 * ξ p)) := by
        ring
      _ = 8 * x X ^ (ξ p * ((2 : ℕ) : ℝ) + (1 + 8 * ξ p) + -20 * ξ p) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      _ = _ := by
        congr 2
        push_cast
        ring
  rw [heq, Real.rpow_sub hx, Real.rpow_one]
  have hd : x X / x X ^ (10 * ξ p) ≤ x X / 2048 :=
    div_le_div_of_nonneg_left hx.le (by norm_num) hlarge
  linarith

/-- A massive subshell supplies a single rectangle with many good `2k`-th moment rows. -/
theorem good_piece_k (H : DirichletLZerosOnLine) (p : PSExponents) (k : ℕ) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A E : Finset ℕ), EnergyTargets X A p k → ShellBoundsK X A p k → E ⊆ ℋK X A p k →
      x X / 8 ≤ gridMean (P X) E (F X) →
      ∃ T : Piece, Admissible X (refA X p) T p ∧
        goodCountLower X p ≤ ((𝒢_TK X A k T E p).card : ℝ) := by
  obtain ⟨X₁, hX₁, hpackage⟩ := box_package_k p
  obtain ⟨X₂, _, harc⟩ := ps_arc_bounds_of ps_log_budget_of ps_model_weights_of H p
  have hmargin : 0 < 10 * ξ p := by linarith only [PowerSavingShell.xi_pos p]
  obtain ⟨X₃, _, hlarge⟩ := ps_log_budget_of 2048 _ 0 hmargin
  refine ⟨max X₁ (max X₂ (max X₃ k)), hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX A E hA hShell hE hmass
  simp only [max_le_iff] at hX
  obtain ⟨hX₁', hX₂', hX₃', hkX⟩ := hX
  have hX3 : 3 ≤ X := hX₁.trans hX₁'
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hShellCard : ((ℋK X A p k).card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (shellK_subset_specK X A p k)))
      (Nat.cast_nonneg _)).trans hShell.1
  obtain ⟨l, T, hl, hT, hres⟩ := hpackage X hX₁' (ℋK X A p k) (shellK_subset_grid X A p k)
    (fun j hj => (mem_filter.mp hj).2) hShellCard hShell.2
  let G := (univ : Finset (Fin l)).biUnion fun i => 𝒢_TK X A k (T i) E p
  let bad := E \ G
  have hG : G ⊆ E := biUnion_subset.mpr (fun _ _ => filter_subset _ _)
  have hbadShell : bad ⊆ ℋK X A p k := sdiff_subset.trans hE
  have hbadSpec : bad ⊆ SpecK X A p k := hbadShell.trans (shellK_subset_specK X A p k)
  have hbadRows (i : Fin l) : ∀ j ∈ bad, pieceRowK X A k (T i) j ≤ W_TK X A k (T i) p := by
    intro j hj
    obtain ⟨hjE, hjG⟩ := mem_sdiff.mp hj
    exact le_of_not_ge (fun hjrow => hjG (mem_biUnion.mpr
      ⟨i, mem_univ i, mem_filter.mpr ⟨hjE, hjrow⟩⟩))
  have hresid : gridMean (P X) bad (residual X T) ≤ x X / 256 :=
    (Rows.gridMean_mono (P X) hbadShell (residual X T)).trans hres
  let pieces : ℝ → ℂ := fun α => ∑ i, (T i).val α
  let B : ℝ := 8 * x X ^ (1 + 8 * ξ p) * v X p
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _))
    (Real.rpow_nonneg hx.le _)
  have hpieces : gridMean (P X) bad pieces ≤ x X / 256 := by
    have hsum := Rows.gridMean_weighted_sum_le (P X) bad (univ : Finset (Fin l))
      (fun _ => 1) (fun i => (T i).val) B (fun _ _ => zero_le_one)
      (fun i _ => piece_bad_mass_k hX3 hkX hA (hT i) hbadSpec (hbadRows i))
    have hweight : gridMean (P X) bad pieces ≤ (l : ℝ) ^ 2 * B := by simpa [pieces] using hsum
    calc
      _ ≤ (l : ℝ) ^ 2 * B := hweight
      _ ≤ (x X ^ ξ p) ^ 2 * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg l) hl 2) hB
      _ ≤ _ := low_piece_family_bound_k hx (by simpa using hlarge X hX₃')
  have hFbad : gridMean (P X) bad (F X) ≤ x X / 64 := by
    have hdecomp : F X = fun α => residual X T α + pieces α := by
      funext α
      simp only [residual, pieces, sub_add_cancel]
    calc
      _ ≤ 2 * gridMean (P X) bad (residual X T) + 2 * gridMean (P X) bad pieces := by
        rw [hdecomp]
        exact Rows.gridMean_add_le _ _ _ _
      _ ≤ _ := by linarith only [hresid, hpieces]
  have hF (j : ℕ) : ‖F X (α_k X j)‖ ^ 2 ≤ x X ^ (3 / 2 + 2 * ξ p) := by
    have hu := (harc X hX₂' (α_k X j) (chosenArc X j).val
      ((chosenArc X j).property hX3)).2.2.2.1
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  by_contra hno
  have hcard (i : Fin l) : ((𝒢_TK X A k (T i) E p).card : ℝ) ≤ goodCountLower X p :=
    le_of_not_ge (fun hi => hno ⟨T i, hT i, hi⟩)
  have hgc : 0 ≤ goodCountLower X p :=
    div_nonneg (mul_nonneg hP.le (Real.rpow_nonneg hx.le _)) (by norm_num)
  have hGcard : (G.card : ℝ) ≤ x X ^ ξ p * goodCountLower X p := by
    calc
      _ ≤ ∑ i : Fin l, ((𝒢_TK X A k (T i) E p).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := univ) (t := fun i : Fin l => 𝒢_TK X A k (T i) E p))
      _ ≤ ∑ _ : Fin l, goodCountLower X p := sum_le_sum fun i _ => hcard i
      _ = (l : ℝ) * goodCountLower X p := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hgc
  have hGmass : gridMean (P X) G (F X) ≤ x X / 16 := by
    calc
      _ ≤ (G.card : ℝ) / P X * x X ^ (3 / 2 + 2 * ξ p) :=
        GeneralTargets.gridMean_le_card_mul fun j _ => hF j
      _ ≤ (x X ^ ξ p * goodCountLower X p) / P X * x X ^ (3 / 2 + 2 * ξ p) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGcard hP.le) (by positivity)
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

end Goldbach.EnergyK
