import Goldbach.EnergyKPieces

/-!
# Good `2k`-th moment rows supply common nonzero quotients

The row bound gives `v m^(2k) ≤ N E_k(A) + #fine + #triples/(2Λ)`. The diagonal term is
`N E_k ≤ 2 x^(a-s) · m^(2k) x^(-a) ≤ v m^(2k)/4`: this is where `x^a E_k ≤ m^(2k)` and the
target-independent bound `N ≤ ⌈x^a⌉ x^(-s)` meet. The triples are counted with the divisor bound
through `kX`, since `0 < |Σt - Σt'| ≤ kX`. Double counting over the good grid points gives tuple
triples whose nonzero quotient `h` has `|h| N ≤ kX` and the prescribed witness fraction.
-/

namespace Goldbach.EnergyK

open Finset
open scoped Classical

/-- Divisor bound through `4kX` with the threshold `Dv X p = x^ξ`, for `1 ≤ k ≤ X`. -/
theorem divisor_budget_k (p : PSExponents) : ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ k : ℕ, 1 ≤ k → k ≤ X → ∀ n : ℕ, 1 ≤ n → n ≤ 4 * (k * X) →
      (n.divisors.card : ℝ) ≤ Dv X p := by
  obtain ⟨X₁, hX₁, hdiv⟩ := ps_divisor_budget_of (specExp p 1)
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX k hk hkX n hn hnk
  have hkX' : X₁ ≤ k * X := hX.trans (Nat.le_mul_of_pos_left X hk)
  have h := (hdiv (k * X) hkX' n hn hnk).1
  refine h.trans ?_
  have hx : 1 ≤ x X := PowerSavingShell.one_le_x (by omega)
  have hx0 : 0 ≤ x X := zero_le_one.trans hx
  have hkx : x (k * X) ≤ x X ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    unfold x
    have hle : k * X ≤ X ^ 2 := by nlinarith
    exact_mod_cast hle
  have hξ : 0 ≤ ξ p := (PowerSavingShell.xi_pos p).le
  unfold Dv
  rw [xi_specExp]
  calc
    x (k * X) ^ (ξ p / (((1 : ℕ) : ℝ) + 1)) ≤ (x X ^ (2 : ℝ)) ^ (ξ p / (((1 : ℕ) : ℝ) + 1)) :=
      Real.rpow_le_rpow (by unfold x; positivity) hkx (by positivity)
    _ = x X ^ ξ p := by
      rw [← Real.rpow_mul hx0]
      congr 1
      push_cast
      ring

/-- The diagonal and the far tail each use at most a quarter of a good row's height. -/
theorem fine_rows_k (p : PSExponents) (k : ℕ) (hk : 1 ≤ k) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (j : ℕ), EnergyTargets X A p k → Admissible X (refA X p) T p →
      W_TK X A k T p ≤ pieceRowK X A k T j →
      ((tripleSetMap (tuples A k) tupleSum T.N).card : ℝ) ≤ Dv X p * m A ^ (2 * k) ∧
        v X p * m A ^ (2 * k) / 2 ≤
          ((fineTriplesMap (tuples A k) tupleSum T.N (α_k X j) (fineWidth X T.N p)).card : ℝ) := by
  obtain ⟨X₁, hX₁, hdivs⟩ := divisor_budget_k p
  have hgap : 0 < p.s - 20 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  obtain ⟨X₂, _, hlarge⟩ := ps_log_budget_of 8 (p.s - 20 * ξ p) 0 hgap
  refine ⟨max X₁ (max X₂ k), hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX A T j hA hT hrow
  simp only [max_le_iff] at hX
  obtain ⟨hX₁', hX₂', hkX⟩ := hX
  have hX1 : 1 ≤ X := by omega
  have hx1 : 1 ≤ x X := PowerSavingShell.one_le_x hX1
  have hx : 0 < x X := lt_of_lt_of_le one_pos hx1
  have hDv : 0 < Dv X p := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hΛ : 0 < Λ X p := div_pos (mul_pos (by norm_num) hDv) hv
  have hNr : 0 < (T.N : ℝ) := by exact_mod_cast hT.2.1
  have hm := m_pos_of_targets hA
  have hsupp := support_of_failures hA.1
  let total : ℝ := (tripleSetMap (tuples A k) tupleSum T.N).card
  let fine : ℝ :=
    (fineTriplesMap (tuples A k) tupleSum T.N (α_k X j) (fineWidth X T.N p)).card
  change total ≤ Dv X p * m A ^ (2 * k) ∧ v X p * m A ^ (2 * k) / 2 ≤ fine
  have hshort (h : ℤ) (hlo : 1 ≤ |h|) (hhi : |h| ≤ ((k * (2 * X) : ℕ) : ℤ)) :
      ((Ico T.N (2 * T.N)).filter fun n : ℕ => (n : ℤ) ∣ h).card ≤ ⌊Dv X p⌋₊ := by
    have hpos : 1 ≤ h.natAbs := by
      have hc : (1 : ℤ) ≤ (h.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact hlo
      exact_mod_cast hc
    have hupper : h.natAbs ≤ k * (2 * X) := by
      have hc : (h.natAbs : ℤ) ≤ ((k * (2 * X) : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hhi
      exact_mod_cast hc
    have hupper' : h.natAbs ≤ 4 * (k * X) := by nlinarith [hupper, Nat.zero_le (k * X)]
    refine (card_le_card (t := h.natAbs.divisors) ?_).trans
      (Nat.le_floor (hdivs X hX₁' k hk hkX h.natAbs hpos hupper'))
    intro n hn
    obtain ⟨q, hq⟩ := (mem_filter.mp hn).2
    refine Nat.mem_divisors.mpr ⟨⟨q.natAbs, ?_⟩, by omega⟩
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hq
  have htotal : total ≤ Dv X p * m A ^ (2 * k) := by
    have ht := tripleSetMap_card_le (tuples A k) tupleSum ((k * (2 * X) : ℕ) : ℤ) T.N
      ⌊Dv X p⌋₊ (fun t ht => tupleSum_mem hsupp ht) hshort
    rw [card_tuples] at ht
    have hc : total ≤ (⌊Dv X p⌋₊ : ℝ) * ((A.card : ℝ) ^ k) ^ 2 := by
      change ((tripleSetMap (tuples A k) tupleSum T.N).card : ℝ) ≤ _
      exact_mod_cast ht
    rw [← pow_mul, mul_comm k 2] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hDv.le) (by positivity))
  have hnorm : v X p * m A ^ (2 * k) ≤
      (T.N : ℝ) * (energy k A : ℝ) + fine + total / (2 * Λ X p) := by
    apply le_of_mul_le_mul_left _ hNr
    calc
      _ = W_TK X A k T p := by rw [W_TK]; ring
      _ ≤ pieceRowK X A k T j := hrow
      _ ≤ _ := by
        have hb := weightedRowMap_bound (tuples A k) tupleSum T.M T.N hT.2.1 (Λ X p) hΛ (α_k X j)
        rw [diffCountMap_tuples_zero] at hb
        simpa only [pieceRowK, fine, fineWidth, total] using hb
  have hsmall : 8 * x X ^ (-p.s) ≤ v X p := by
    have hbound : (8 : ℝ) ≤ x X ^ (p.s - 20 * ξ p) := by simpa using hlarge X hX₂'
    have hmul := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hx.le (-p.s))
    rw [← Real.rpow_add hx, show p.s - 20 * ξ p + -p.s = -20 * ξ p by ring] at hmul
    unfold v
    linarith only [hmul]
  have ha0 : 0 ≤ a p := by unfold a c; linarith [p.c_lt]
  have hE : (energy k A : ℝ) * x X ^ a p ≤ m A ^ (2 * k) := by linarith [hA.2.2]
  have hdiag : (T.N : ℝ) * (energy k A : ℝ) ≤ v X p * m A ^ (2 * k) / 4 := by
    have hN1 : (T.N : ℝ) ≤ m (refA X p) * x X ^ (-p.s) := hT.2.2.2.2.1
    have hN2 : (T.N : ℝ) ≤ 2 * x X ^ a p * x X ^ (-p.s) :=
      hN1.trans (mul_le_mul_of_nonneg_right (refA_card_upper hX1 p ha0)
        (Real.rpow_nonneg hx.le _))
    have hmk : 0 ≤ m A ^ (2 * k) := pow_nonneg hm.le _
    calc
      (T.N : ℝ) * (energy k A : ℝ) ≤ (2 * x X ^ a p * x X ^ (-p.s)) * (energy k A : ℝ) :=
        mul_le_mul_of_nonneg_right hN2 (Nat.cast_nonneg _)
      _ = 2 * x X ^ (-p.s) * ((energy k A : ℝ) * x X ^ a p) := by ring
      _ ≤ 2 * x X ^ (-p.s) * m A ^ (2 * k) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ (v X p / 4) * m A ^ (2 * k) := by
        apply mul_le_mul_of_nonneg_right _ hmk
        linarith [hsmall]
      _ = _ := by ring
  have htail : total / (2 * Λ X p) ≤ v X p * m A ^ (2 * k) / 4 := by
    calc
      _ ≤ (Dv X p * m A ^ (2 * k)) / (2 * Λ X p) :=
        div_le_div_of_nonneg_right htotal (by positivity)
      _ = _ := by
        rw [Λ]
        field_simp [hDv.ne', hv.ne']
        try ring
  exact ⟨htotal, by linarith only [hnorm, hdiag, htail]⟩

private lemma sum_fine_card_eq_sum_witnesses_k (X N : ℕ) (A : Finset ℕ) (k : ℕ)
    (Θ : Finset ℕ) (width : ℝ) :
    ∑ j ∈ Θ, ((fineTriplesMap (tuples A k) tupleSum N (α_k X j) width).card : ℝ) =
      ∑ t ∈ tripleSetMap (tuples A k) tupleSum N,
        (witnessCount (P X) Θ (quotMap tupleSum t) width : ℝ) := by
  let close (j : ℕ) (t : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) :=
    torusDist ((quotMap tupleSum t : ℝ) * α_k X j) ≤ width
  change (∑ j ∈ Θ, (((tripleSetMap (tuples A k) tupleSum N).filter (close j)).card : ℝ)) =
    ∑ t ∈ tripleSetMap (tuples A k) tupleSum N, ((Θ.filter (fun j => close j t)).card : ℝ)
  calc
    _ = ∑ j ∈ Θ, ∑ t ∈ tripleSetMap (tuples A k) tupleSum N,
        if close j t then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, close]
    _ = ∑ t ∈ tripleSetMap (tuples A k) tupleSum N, ∑ j ∈ Θ,
        if close j t then (1 : ℝ) else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun t _ => ?_
      rw [card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Double counting over the good points: many triples are fine on the prescribed fraction. -/
theorem commonTriplesK_card_lower {X N k : ℕ} {A Θ : Finset ℕ} {p : PSExponents}
    (hΘ : Θ.Nonempty) (hDv : 0 < Dv X p) (hv : 0 < v X p)
    (htotal : ((tripleSetMap (tuples A k) tupleSum N).card : ℝ) ≤ Dv X p * m A ^ (2 * k))
    (hfine : ∀ j ∈ Θ, v X p * m A ^ (2 * k) / 2 ≤
      ((fineTriplesMap (tuples A k) tupleSum N (α_k X j) (fineWidth X N p)).card : ℝ)) :
    v X p * m A ^ (2 * k) / 4 ≤ ((commonTriplesK X A k N Θ p).card : ℝ) := by
  let triples := tripleSetMap (tuples A k) tupleSum N
  let R : ℝ := Θ.card
  let witnesses (t : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) : ℝ :=
    witnessCount (P X) Θ (quotMap tupleSum t) (fineWidth X N p)
  let isCommon (t : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) : Prop := ω X p * R ≤ witnesses t
  have hR : 0 < R := Nat.cast_pos.mpr (card_pos.mpr hΘ)
  have hω : 0 ≤ ω X p := div_nonneg hv.le (mul_nonneg (by norm_num) hDv.le)
  have hcount : R * (v X p * m A ^ (2 * k) / 2) ≤ ∑ t ∈ triples, witnesses t := by
    calc
      _ = ∑ _ ∈ Θ, v X p * m A ^ (2 * k) / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Θ,
          ((fineTriplesMap (tuples A k) tupleSum N (α_k X j) (fineWidth X N p)).card : ℝ) :=
        sum_le_sum hfine
      _ = _ := sum_fine_card_eq_sum_witnesses_k X N A k Θ (fineWidth X N p)
  have hωDv : ω X p * Dv X p = v X p / 4 := by
    rw [ω]
    field_simp [hDv.ne']
  have hupper : (∑ t ∈ triples, witnesses t) ≤
      ((commonTriplesK X A k N Θ p).card : ℝ) * R + R * (v X p * m A ^ (2 * k) / 4) := by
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
        _ ≤ (Dv X p * m A ^ (2 * k)) * (ω X p * R) :=
          mul_le_mul_of_nonneg_right htotal (mul_nonneg hω hR.le)
        _ = (ω X p * Dv X p) * m A ^ (2 * k) * R := by ring
        _ = _ := by rw [hωDv]; ring
  apply le_of_mul_le_mul_right _ hR
  linarith only [hcount, hupper]

/-- A tuple triple has a nonzero quotient with `|h| N ≤ kX`. -/
lemma quot_bounds_k {X N k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {t : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ} (ht : t ∈ tripleSetMap (tuples A k) tupleSum N) :
    quotMap tupleSum t ≠ 0 ∧ |quotMap tupleSum t| * (N : ℤ) ≤ (k : ℤ) * X := by
  obtain ⟨ht, hne, hdvd⟩ := mem_filter.mp ht
  obtain ⟨hab, hn⟩ := mem_product.mp ht
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have ha' := tupleSum_bounds hA ha
  have hb' := tupleSum_bounds hA hb
  have hn' : (N : ℤ) ≤ t.2 := by exact_mod_cast (mem_Ico.mp hn).1
  have hmul : quotMap tupleSum t * (t.2 : ℤ) = tupleSum t.1.1 - tupleSum t.1.2 :=
    Int.ediv_mul_cancel hdvd
  refine ⟨fun he => hne (sub_eq_zero.mp ?_), ?_⟩
  · simpa only [he, zero_mul] using hmul.symm
  · calc
      |quotMap tupleSum t| * (N : ℤ) ≤ |quotMap tupleSum t| * (t.2 : ℤ) :=
        mul_le_mul_of_nonneg_left hn' (abs_nonneg _)
      _ = |tupleSum t.1.1 - tupleSum t.1.2| := by
        rw [← hmul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      _ ≤ (k : ℤ) * X := by
        rw [abs_le]
        constructor <;> nlinarith [ha'.1, ha'.2, hb'.1, hb'.2]

/-- Many common tuple triples, and every common quotient is nonzero with `|h| N ≤ kX`. -/
theorem common_quotients_k (p : PSExponents) (k : ℕ) (hk : 1 ≤ k) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), EnergyTargets X A p k →
      Admissible X (refA X p) T p → Θ.Nonempty →
      (∀ j ∈ Θ, W_TK X A k T p ≤ pieceRowK X A k T j) →
      v X p * m A ^ (2 * k) / 4 ≤ ((commonTriplesK X A k T.N Θ p).card : ℝ) ∧
      ∀ h ∈ (commonTriplesK X A k T.N Θ p).image (quotMap tupleSum), h ≠ 0 ∧
        |h| * (T.N : ℤ) ≤ (k : ℤ) * X ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ) := by
  obtain ⟨X₁, hX₁, hfine⟩ := fine_rows_k p k hk
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A T Θ hA hT hΘ hrows
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨j, hj⟩ := hΘ
  have htotal := (hfine X hX A T j hA hT (hrows j hj)).1
  refine ⟨commonTriplesK_card_lower ⟨j, hj⟩ (Real.rpow_pos_of_pos hx _)
    (Real.rpow_pos_of_pos hx _) htotal (fun i hi => (hfine X hX A T i hA hT (hrows i hi)).2), ?_⟩
  intro h hh
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hh
  obtain ⟨htT, htGood⟩ := mem_filter.mp ht
  obtain ⟨hzero, hbound⟩ := quot_bounds_k (support_of_failures hA.1) htT
  exact ⟨hzero, hbound, htGood⟩

end Goldbach.EnergyK
