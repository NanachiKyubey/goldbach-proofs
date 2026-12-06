import Goldbach.DoubleSieve3Defs
import Goldbach.SieveRange4ClosingAuxMass

/-! Module F2 of the double sieve at `17/131`: target cardinality, fine triples and weighted witness
selection for an arbitrary whole factor `Z` (the file `DoubleSieveClosingAuxRows` with `DSParams`
replaced by `DS3Params`, `dsTargets` by `ds3Targets`, `dsRects plus` by `ds3Rects plus`, `dsTheta` by
`ds3Theta`). The good rows enter only through the row condition `srHeight ≤ srRow`. -/

namespace Goldbach.DoubleSieve3Closing

open Finset
open scoped Classical

lemma targets_subset {X : ℕ} {p : DS3Params} {A : Finset ℕ} (hA : ds3Targets X p A) :
    A ⊆ Icc X (Y X) :=
  hA.1.trans ((filter_subset _ _).trans (filter_subset _ _))

lemma target_card_lower {X : ℕ} {p : DS3Params} {A : Finset ℕ} (hA : ds3Targets X p A) :
    x X ^ p.a ≤ m A := by
  unfold m
  rw [hA.2]
  exact Nat.le_ceil _

lemma target_card_pos {X : ℕ} {p : DS3Params} {A : Finset ℕ} (hX : 3 ≤ X)
    (hA : ds3Targets X p A) : 0 < m A :=
  (Real.rpow_pos_of_pos (SieveRangeClosing.x_pos hX) _).trans_le (target_card_lower hA)

lemma targets_support {X : ℕ} {p : DS3Params} {A : Finset ℕ} (hA : ds3Targets X p A) :
    Aℤ A ⊆ Icc (X : ℤ) (D X) := by
  intro j hj
  obtain ⟨n, hn, rfl⟩ := mem_map.mp hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (targets_subset hA hn)
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · change (X : ℤ) ≤ (n : ℤ)
    exact_mod_cast hlo
  · change (n : ℤ) ≤ ((Y X : ℕ) : ℤ)
    exact_mod_cast hhi

lemma targets_support_nonneg {X : ℕ} {p : DS3Params} {A : Finset ℕ} (hA : ds3Targets X p A) :
    Aℤ A ⊆ Icc 0 (D X) :=
  (targets_support hA).trans (Icc_subset_Icc_left (Int.natCast_nonneg _))

lemma r_eq (p : DS3Params) :
    srR p.primeSide = min (p.a - ds3Theta) (1 / 15) / 4 := by
  change (4 / 15 + min (1 / 4 + min (p.a - ds3Theta) (1 / 15) - 1 / 4) (1 / 15) -
    4 / 15) / 4 = _
  rw [add_sub_cancel_left, add_sub_cancel_left, min_eq_left (min_le_right _ _)]

lemma four_mul_r_le_gap (p : DS3Params) : 4 * srR p.primeSide ≤ p.a - ds3Theta := by
  rw [r_eq]
  linarith only [min_le_left (p.a - ds3Theta) (1 / 15 : ℝ)]

lemma r_le_cap (p : DS3Params) : srR p.primeSide ≤ 1 / 60 := by
  rw [r_eq]
  linarith only [min_le_right (p.a - ds3Theta) (1 / 15 : ℝ)]

lemma eps_le (p : DS3Params) : srEps p.primeSide ≤ 1 / 60000 := by
  have h := r_le_cap p
  unfold srEps srLambda
  linarith only [h]

lemma nu_eq (p : DS3Params) : srNu p.primeSide = 1 / 30 := by
  change (4 / 15 : ℝ) / 8 = _
  norm_num

lemma a_gt (p : DS3Params) : (17 / 131 : ℝ) < p.a := p.gap

end Goldbach.DoubleSieve3Closing

namespace Goldbach

open Finset DoubleSieve3Closing
open SieveRangeClosing (x_pos r_pos lambda_pos)
open scoped Classical

noncomputable section

namespace DoubleSieve3Closing

private lemma triple_count {X N : ℕ} {A : Finset ℕ} {p : DS3Params} (hA : ds3Targets X p A)
    {B : ℝ} (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * X → (n.divisors.card : ℝ) ≤ B)
    (hB : 0 ≤ B) : ((tripleSet (Aℤ A) N).card : ℝ) ≤ B * m A ^ 2 := by
  have hshort (h : ℤ) (hlo : 1 ≤ |h|) (hhi : |h| ≤ D X) :
      ((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ∣ h).card ≤ ⌊B⌋₊ := by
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
    _ ≤ (⌊B⌋₊ : ℝ) * m A ^ 2 := by
      have ht := tripleSet_card_le (Aℤ A) (D X) N ⌊B⌋₊ (targets_support_nonneg hA) hshort
      rw [Aℤ, card_map] at ht
      unfold m
      exact_mod_cast ht
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le hB) (sq_nonneg _)

private lemma triple_quotient_support {X N : ℕ} {A : Finset ℕ} {p : DS3Params}
    (hA : ds3Targets X p A) {τ : (ℤ × ℤ) × ℕ} (hτ : τ ∈ tripleSet (Aℤ A) N) :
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

/-- Fine rows: the diagonal and far triples each cost at most one quarter of the threshold of a
row with `srHeight ≤ srRow`. -/
theorem ds3_fine_rows {plus : Bool} (hSizes : ds3RectSizes plus) (p : DS3Params) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ds3Targets X p A → ∀ b ∈ ds3Rects plus X p,
      ((tripleSet (Aℤ A) b.2).card : ℝ) ≤ srDiv X p.primeSide * m A ^ 2 ∧
      (∀ τ ∈ tripleSet (Aℤ A) b.2, 1 ≤ (tripleQuot τ).natAbs ∧ (tripleQuot τ).natAbs * b.2 ≤ X) ∧
      ∀ k : ℕ, srHeight X p.primeSide A b.2 ≤ srRow X A b k → srV X p.primeSide * m A ^ 2 / 2 ≤
        ((fineTriples (Aℤ A) b.2 (α_k X k) (srWidth X p.primeSide b.2)).card : ℝ) := by
  let p₀ := p.primeSide
  obtain ⟨Xd, hXd, hdiv⟩ := sr_divisor_budget_of (srLambda p₀) (lambda_pos p₀)
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  let gap := p.a - (ds3Theta + srR p₀) - srLambda p₀
  have hr : 4 * srR p₀ ≤ p.a - ds3Theta := four_mul_r_le_gap p
  have hgap : 0 < gap := by
    dsimp only [gap, srLambda]
    linarith only [hr, r_pos p₀]
  obtain ⟨Xl, _, hlarge⟩ := ps_log_budget_of 4 gap 0 hgap
  refine ⟨max Xd (max Xs Xl), hXd.trans (le_max_left _ _), ?_⟩
  intro X hX A hA b hb
  simp only [max_le_iff] at hX
  obtain ⟨hxd, hxs, hxl⟩ := hX
  have hX3 := hXd.trans hxd
  have hx := x_pos hX3
  have hv : 0 < srV X p₀ := Real.rpow_pos_of_pos hx _
  have hDv : 0 < srDiv X p₀ := Real.rpow_pos_of_pos hx _
  have hΓ : 0 < srGamma X p₀ := by unfold srGamma; positivity
  obtain ⟨_, hN, _, _, hNupper⟩ := (hsizes X hxs).2 b hb
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hm := target_card_pos hX3 hA
  let total : ℝ := (tripleSet (Aℤ A) b.2).card
  have htotal : total ≤ srDiv X p₀ * m A ^ 2 := triple_count hA (hdiv X hxd) hDv.le
  refine ⟨htotal, fun τ hτ => triple_quotient_support hA hτ, ?_⟩
  have hgrow : (4 : ℝ) ≤ x X ^ gap := by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num), pow_zero, mul_one] using hlarge X hxl
  have hNsmall : (b.2 : ℝ) ≤ srV X p₀ * m A / 4 := calc
    _ ≤ x X ^ (ds3Theta + srR p₀) := hNupper.le
    _ ≤ x X ^ (ds3Theta + srR p₀) * x X ^ gap / 4 := by
      have h := mul_le_mul_of_nonneg_left hgrow (Real.rpow_nonneg hx.le (ds3Theta + srR p₀))
      linarith only [h]
    _ = x X ^ p.a * srV X p₀ / 4 := by
      rw [srV, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 2
      dsimp only [gap]
      ring
    _ ≤ _ := by
      rw [mul_comm (srV X p₀) (m A)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (target_card_lower hA) hv.le) (by norm_num)
  have hdiag : (b.2 : ℝ) * m A ≤ srV X p₀ * m A ^ 2 / 4 := calc
    _ ≤ (srV X p₀ * m A / 4) * m A := mul_le_mul_of_nonneg_right hNsmall hm.le
    _ = _ := by ring
  have htail : total / (2 * srGamma X p₀) ≤ srV X p₀ * m A ^ 2 / 4 := calc
    _ ≤ (srDiv X p₀ * m A ^ 2) / (2 * srGamma X p₀) :=
      div_le_div_of_nonneg_right htotal (by positivity)
    _ = _ := by
      rw [srGamma]
      field_simp [hv.ne', hDv.ne']
      norm_num
  intro k hk
  let fine : ℝ := (fineTriples (Aℤ A) b.2 (α_k X k) (srWidth X p₀ b.2)).card
  have hnorm : srV X p₀ * m A ^ 2 ≤ (b.2 : ℝ) * m A + fine + total / (2 * srGamma X p₀) := by
    apply le_of_mul_le_mul_left _ hNr
    calc
      _ = srHeight X p₀ A b.2 := by rw [srHeight]; ring
      _ ≤ srRow X A b k := hk
      _ ≤ _ := by
        simpa only [srRow, srWidth, fine, total, Aℤ, card_map, m] using
          weightedRow_bound (Aℤ A) b.1 b.2 hN (srGamma X p₀) hΓ (α_k X k)
  change srV X p₀ * m A ^ 2 / 2 ≤ fine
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

/-- Double-count fine incidences with the square weights of any factor `Z` and select a
maximizing triple. -/
theorem ds3_witness_mass {plus : Bool} (hSizes : ds3RectSizes plus) (p : DS3Params) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ds3Targets X p A → ∀ b ∈ ds3Rects plus X p,
      ∀ (Z : ℝ → ℂ) (G : Finset ℕ), (∀ k ∈ G, srHeight X p.primeSide A b.2 ≤ srRow X A b k) →
      0 < gridMean (P X) G Z →
      ∃ τ ∈ tripleSet (Aℤ A) b.2, 1 ≤ (tripleQuot τ).natAbs ∧
        (tripleQuot τ).natAbs * b.2 ≤ X ∧
        srV X p.primeSide / (2 * srDiv X p.primeSide) * gridMean (P X) G Z ≤
          gridMean (P X) (srWitness X G (tripleQuot τ).natAbs (srWidth X p.primeSide b.2)) Z := by
  let p₀ := p.primeSide
  obtain ⟨X₁, hX₁, hfine⟩ := ds3_fine_rows hSizes p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA b hb Z G hG hmass
  obtain ⟨htotal, hquot, hrows⟩ := hfine X hX A hA b hb
  have hx := x_pos (hX₁.trans hX)
  have hm := target_card_pos (hX₁.trans hX) hA
  have hv : 0 < srV X p₀ := Real.rpow_pos_of_pos hx _
  have hDv : 0 < srDiv X p₀ := Real.rpow_pos_of_pos hx _
  let triples := tripleSet (Aℤ A) b.2
  let weight (k : ℕ) := ‖Z (α_k X k)‖ ^ 2
  let mass (E : Finset ℕ) := gridMean (P X) E Z
  let witnessMass (τ : (ℤ × ℤ) × ℕ) :=
    mass (srWitness X G (tripleQuot τ).natAbs (srWidth X p₀ b.2))
  let lower := srV X p₀ * m A ^ 2 / 2
  have hsum : lower * mass G ≤ ∑ τ ∈ triples, witnessMass τ := calc
    _ = (∑ k ∈ G, lower * weight k) / (P X : ℝ) := by
      simp only [weight, mass, gridMean, α_k, ← mul_sum, mul_div_assoc]
    _ ≤ (∑ k ∈ G,
        ((fineTriples (Aℤ A) b.2 (α_k X k) (srWidth X p₀ b.2)).card : ℝ) * weight k) /
          (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (hrows k (hG k hk)) (sq_nonneg _)) (Nat.cast_nonneg _)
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
  change srV X p₀ / (2 * srDiv X p₀) * mass G ≤ witnessMass τ
  apply le_of_mul_le_mul_left _ (show 0 < srDiv X p₀ * m A ^ 2 by positivity)
  calc
    _ = lower * mass G := by
      dsimp only [lower]
      field_simp [hDv.ne']
    _ ≤ ∑ υ ∈ triples, witnessMass υ := hsum
    _ ≤ ∑ _υ ∈ triples, witnessMass τ := sum_le_sum hmax
    _ = (triples.card : ℝ) * witnessMass τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right htotal (Rows.gridMean_nonneg _ _ _)

end DoubleSieve3Closing

end
end Goldbach
