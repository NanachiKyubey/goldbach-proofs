import Goldbach.SemiprimeRows
import Goldbach.SieveRangeLevelsAuxFourier
import Goldbach.SieveRangeClosingAuxCommon
import Goldbach.PowerSavingRankRangeAuxWindow

/-! Off-diagonal fine triples and extraction of one prime-side witness window. -/

namespace Goldbach.Semiprime

open Finset SieveRangeClosing
open scoped Classical

noncomputable section

private lemma triple_count {X N : ℕ} {A : Finset ℕ} {p : SemiprimeParams} (hA : spTargets X p A)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * X → (n.divisors.card : ℝ) ≤ spDiv X p) (hDv : 0 ≤ spDiv X p) :
    ((tripleSet (Aℤ A) N).card : ℝ) ≤ spDiv X p * m A ^ 2 := by
  have hshort (h : ℤ) (hlo : 1 ≤ |h|) (hhi : |h| ≤ D X) :
      ((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ∣ h).card ≤ ⌊spDiv X p⌋₊ := by
    have hpos : 1 ≤ h.natAbs := by
      have hc : (1 : ℤ) ≤ (h.natAbs : ℤ) := by rwa [Int.natCast_natAbs]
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
    _ ≤ (⌊spDiv X p⌋₊ : ℝ) * m A ^ 2 := by
      have ht := tripleSet_card_le (Aℤ A) (D X) N ⌊spDiv X p⌋₊ (targets_support_nonneg hA) hshort
      rw [Aℤ, card_map] at ht
      unfold m
      exact_mod_cast ht
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le hDv) (sq_nonneg _)

private lemma triple_quotient_support {X N : ℕ} {A : Finset ℕ} {p : SemiprimeParams}
    (hA : spTargets X p A) {τ : (ℤ × ℤ) × ℕ} (hτ : τ ∈ tripleSet (Aℤ A) N) :
    1 ≤ (tripleQuot τ).natAbs ∧ (tripleQuot τ).natAbs * N ≤ X := by
  obtain ⟨hτ, hne, hdvd⟩ := mem_filter.mp hτ
  obtain ⟨hab, hn⟩ := mem_product.mp hτ
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have ha' := mem_Icc.mp (targets_support hA ha)
  have hb' := mem_Icc.mp (targets_support hA hb)
  simp only [D, Y, Nat.cast_mul, Nat.cast_ofNat] at ha' hb'
  have hmul : tripleQuot τ * (τ.2 : ℤ) = τ.1.1 - τ.1.2 := Int.ediv_mul_cancel hdvd
  have hq : tripleQuot τ ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp (by simpa only [hz, zero_mul] using hmul.symm))
  have hdiam : (τ.1.1 - τ.1.2).natAbs ≤ X := by
    have hd : |τ.1.1 - τ.1.2| ≤ (X : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    rw [← Int.natCast_natAbs] at hd
    exact_mod_cast hd
  refine ⟨Nat.one_le_iff_ne_zero.mpr (fun hz => hq (Int.natAbs_eq_zero.mp hz)), ?_⟩
  calc
    _ ≤ (tripleQuot τ).natAbs * τ.2 := Nat.mul_le_mul_left _ (mem_Ico.mp hn).1
    _ = (τ.1.1 - τ.1.2).natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hmul
    _ ≤ X := hdiam

/-- On a good row, the diagonal and far triples each contribute at most a quarter of the threshold. -/
theorem fine_rows (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, ∀ A : Finset ℕ, spTargets X p A →
      ∀ b ∈ spRects X p.γ,
        ((tripleSet (Aℤ A) b.2).card : ℝ) ≤ spDiv X p * m A ^ 2 ∧
        (∀ τ ∈ tripleSet (Aℤ A) b.2, 1 ≤ (tripleQuot τ).natAbs ∧ (tripleQuot τ).natAbs * b.2 ≤ X) ∧
        ∀ k ∈ spGood X p A b, spV X p * m A ^ 2 / 2 ≤
          ((fineTriples (Aℤ A) b.2 (α_k X k) (spWidth X p b.2)).card : ℝ) := by
  obtain ⟨Xd, hXd, hdiv⟩ := sr_divisor_budget_of (spLambda p) (lambda_pos p)
  obtain ⟨Xs, _, hZ⟩ := eventually_z_square p
  let gap := p.a - p.γ - spLambda p
  have hgap : 0 < gap := by
    dsimp only [gap]
    linarith only [lambda_le_gap p, lambda_pos p]
  obtain ⟨Xl, _, hlarge⟩ := ps_log_budget_of 16 gap 0 hgap
  refine ⟨max Xd (max Xs Xl), hXd.trans (le_max_left _ _), ?_⟩
  intro X hX A hA b hb
  simp only [max_le_iff] at hX
  obtain ⟨hxd, hxs, hxl⟩ := hX
  have hX3 := hXd.trans hxd
  have hx := x_pos hX3
  have hv : 0 < spV X p := Real.rpow_pos_of_pos hx _
  have hDv : 0 < spDiv X p := Real.rpow_pos_of_pos hx _
  have hΓ : 0 < spGamma X p := by unfold spGamma; positivity
  obtain ⟨_, hN, _, _, hNupper⟩ := rectangle_lengths (hZ X hxs) hb
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hm := target_card_pos hX3 hA
  let total : ℝ := (tripleSet (Aℤ A) b.2).card
  have htotal : total ≤ spDiv X p * m A ^ 2 := triple_count hA (hdiv X hxd) hDv.le
  refine ⟨htotal, fun τ hτ => triple_quotient_support hA hτ, ?_⟩
  have hgrow : (16 : ℝ) ≤ x X ^ gap := by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 16 by norm_num), pow_zero, mul_one] using hlarge X hxl
  have hNsmall : (b.2 : ℝ) ≤ spV X p * m A / 4 := calc
    _ ≤ 4 * x X ^ p.γ := by
      have hN' : (b.2 : ℝ) < 2 * (semiprimeZ p.γ X : ℝ) := by exact_mod_cast hNupper
      have hZ' := (z_bounds (X := X) (by omega) p.γ_pos.le).2
      linarith only [hZ', hN']
    _ ≤ x X ^ p.γ * x X ^ gap / 4 := by
      have h := mul_le_mul_of_nonneg_left hgrow (Real.rpow_nonneg hx.le p.γ)
      linarith only [h]
    _ = x X ^ p.a * spV X p / 4 := by
      rw [spV, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 2
      dsimp only [gap]
      ring
    _ ≤ _ := by
      rw [mul_comm (spV X p) (m A)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (target_card_lower hA) hv.le) (by norm_num)
  have hdiag : (b.2 : ℝ) * m A ≤ spV X p * m A ^ 2 / 4 := calc
    _ ≤ (spV X p * m A / 4) * m A := mul_le_mul_of_nonneg_right hNsmall hm.le
    _ = _ := by ring
  have htail : total / (2 * spGamma X p) ≤ spV X p * m A ^ 2 / 4 := calc
    _ ≤ (spDiv X p * m A ^ 2) / (2 * spGamma X p) := div_le_div_of_nonneg_right htotal (by positivity)
    _ = _ := by
      rw [spGamma]
      field_simp [hv.ne', hDv.ne']
      norm_num
  intro k hk
  let fine : ℝ := (fineTriples (Aℤ A) b.2 (α_k X k) (spWidth X p b.2)).card
  have hnorm : spV X p * m A ^ 2 ≤ (b.2 : ℝ) * m A + fine + total / (2 * spGamma X p) := by
    apply le_of_mul_le_mul_left _ hNr
    calc
      _ = spHeight X p A b.2 := by rw [spHeight]; ring
      _ ≤ srRow X A b k := (mem_filter.mp hk).2
      _ ≤ _ := by
        simpa only [srRow, spWidth, fine, total, Aℤ, card_map, m] using
          weightedRow_bound (Aℤ A) b.1 b.2 hN (spGamma X p) hΓ (α_k X k)
  change spV X p * m A ^ 2 / 2 ≤ fine
  linarith only [hnorm, hdiag, htail]

private lemma torusDist_natAbs (h : ℤ) (α : ℝ) :
    torusDist ((h.natAbs : ℝ) * α) = torusDist ((h : ℝ) * α) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_neg hh, Int.cast_neg, neg_mul, PowerSavingRankRange.torusDist_neg]

private lemma sum_fine_card_mul_eq_sum_witness (X N : ℕ) (Z : Finset ℤ) (G : Finset ℕ)
    (w : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ G, ((fineTriples Z N (α_k X k) w).card : ℝ) * f k =
      ∑ τ ∈ tripleSet Z N, ∑ k ∈ srWitness X G (tripleQuot τ).natAbs w, f k := by
  let near (k : ℕ) (τ : (ℤ × ℤ) × ℕ) := torusDist ((tripleQuot τ : ℝ) * α_k X k) ≤ w
  calc
    _ = ∑ k ∈ G, ∑ τ ∈ tripleSet Z N, if near k τ then f k else 0 := by
      refine sum_congr rfl fun k _ => ?_
      calc
        _ = ∑ _τ ∈ (tripleSet Z N).filter (near k), f k := by
          change (((tripleSet Z N).filter (near k)).card : ℝ) * f k = _
          rw [sum_const, nsmul_eq_mul]
        _ = _ := sum_filter ..
    _ = ∑ τ ∈ tripleSet Z N, ∑ k ∈ G, if near k τ then f k else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun τ _ => ?_
      rw [srWitness, sum_filter]
      simp only [near, torusDist_natAbs]

/-- Double-count the fine incidences with the prime-side square mass as the weight. -/
theorem witness_mass (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, ∀ A : Finset ℕ, spTargets X p A →
      ∀ b ∈ spRects X p.γ, ∀ G : Finset ℕ, G ⊆ spGood X p A b →
        0 < gridMean (P X) G (spF₀ X p) →
        ∃ τ ∈ tripleSet (Aℤ A) b.2,
          let d := (tripleQuot τ).natAbs
          1 ≤ d ∧ d * b.2 ≤ X ∧ spV X p / (2 * spDiv X p) * gridMean (P X) G (spF₀ X p) ≤
            gridMean (P X) (srWitness X G d (spWidth X p b.2)) (spF₀ X p) := by
  obtain ⟨X₁, hX₁, hfine⟩ := fine_rows p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA b hb G hG hmass
  obtain ⟨htotal, hquot, hrows⟩ := hfine X hX A hA b hb
  have hx := x_pos (hX₁.trans hX)
  have hm := target_card_pos (hX₁.trans hX) hA
  have hv : 0 < spV X p := Real.rpow_pos_of_pos hx _
  have hDv : 0 < spDiv X p := Real.rpow_pos_of_pos hx _
  let triples := tripleSet (Aℤ A) b.2
  let weight (k : ℕ) := ‖spF₀ X p (α_k X k)‖ ^ 2
  let mass (E : Finset ℕ) := gridMean (P X) E (spF₀ X p)
  let witnessMass (τ : (ℤ × ℤ) × ℕ) := mass (srWitness X G (tripleQuot τ).natAbs (spWidth X p b.2))
  let lower := spV X p * m A ^ 2 / 2
  have hsum : lower * mass G ≤ ∑ τ ∈ triples, witnessMass τ := calc
    _ = (∑ k ∈ G, lower * weight k) / (P X : ℝ) := by
      simp only [weight, mass, gridMean, α_k, ← mul_sum, mul_div_assoc]
    _ ≤ (∑ k ∈ G,
        ((fineTriples (Aℤ A) b.2 (α_k X k) (spWidth X p b.2)).card : ℝ) * weight k) / (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (hrows k (hG hk)) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [sum_fine_card_mul_eq_sum_witness, sum_div]
      rfl
  have hGmass : 0 < mass G := hmass
  have hpositive : 0 < lower * mass G := by positivity
  have hne : triples.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hsum
    exact (not_le_of_gt hpositive) hsum
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image triples witnessMass hne
  obtain ⟨hd, hspan⟩ := hquot τ hτ
  refine ⟨τ, hτ, hd, hspan, ?_⟩
  change spV X p / (2 * spDiv X p) * mass G ≤ witnessMass τ
  have hnonneg : 0 ≤ witnessMass τ := by
    unfold witnessMass mass gridMean
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < spDiv X p * m A ^ 2 by positivity)
  calc
    _ = lower * mass G := by
      dsimp only [lower]
      field_simp [hDv.ne']
    _ ≤ ∑ υ ∈ triples, witnessMass υ := hsum
    _ ≤ ∑ _υ ∈ triples, witnessMass τ := sum_le_sum hmax
    _ = (triples.card : ℝ) * witnessMass τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right htotal hnonneg

end

end Goldbach.Semiprime
