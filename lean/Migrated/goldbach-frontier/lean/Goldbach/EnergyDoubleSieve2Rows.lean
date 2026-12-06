import Goldbach.EnergyDoubleSieve2Defs

/-!
# Fine tuple triples and weighted witness selection for energy targets (double sieve 2)

`EnergyDoubleSieveRows` with `DS2Params`: `EnergySeventh.fine_rows7` and `EnergySeventh.witness_mass7` for
the rectangles `ds2Rects plus` and an arbitrary whole factor `Z` (as `DoubleSieveClosing.ds_fine_rows`); the good rows
enter only through the row condition `height7 ≤ row7`. The triples are pairs of
`k`-tuples of elements of `A` with different sums and a short-block divisor of the difference of
the sums. Their number is at most `D m^(2k)` (divisor bound through `4kX`), the quotient `h` has
`h ≠ 0` and `|h| N ≤ kX`, and the diagonal of a row is `N E_k ≤ v x^a E_k / 4 ≤ v m^(2k) / 4`.
-/

namespace Goldbach

open Finset
open SieveRangeClosing (x_pos r_pos lambda_pos)
open scoped Classical

namespace EnergyDS2

open EnergyK EnergySeventh

noncomputable section

private lemma triple_count7 {X N k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {Bd : ℝ} (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * (k * X) → (n.divisors.card : ℝ) ≤ Bd)
    (hB : 0 ≤ Bd) :
    ((tripleSetMap (tuples A k) tupleSum N).card : ℝ) ≤ Bd * m A ^ (2 * k) := by
  have hshort (h : ℤ) (hlo : 1 ≤ |h|) (hhi : |h| ≤ ((k * (2 * X) : ℕ) : ℤ)) :
      ((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ∣ h).card ≤ ⌊Bd⌋₊ := by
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
      (Nat.le_floor (hdiv h.natAbs hpos hupper'))
    intro n hn
    obtain ⟨q, hq⟩ := (mem_filter.mp hn).2
    refine Nat.mem_divisors.mpr ⟨⟨q.natAbs, ?_⟩, by omega⟩
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hq
  have ht := tripleSetMap_card_le (tuples A k) tupleSum ((k * (2 * X) : ℕ) : ℤ) N
    ⌊Bd⌋₊ (fun t ht => tupleSum_mem hA ht) hshort
  rw [card_tuples] at ht
  have hc : ((tripleSetMap (tuples A k) tupleSum N).card : ℝ) ≤
      (⌊Bd⌋₊ : ℝ) * ((A.card : ℝ) ^ k) ^ 2 := by
    exact_mod_cast ht
  rw [← pow_mul, mul_comm k 2] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hB) (by positivity))

private lemma triple_quotient_support7 {X N k : ℕ} {A : Finset ℕ}
    (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X) {τ : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ}
    (hτ : τ ∈ tripleSetMap (tuples A k) tupleSum N) :
    1 ≤ (quotMap tupleSum τ).natAbs ∧ (quotMap tupleSum τ).natAbs * N ≤ k * X := by
  obtain ⟨hne, hbound⟩ := quot_bounds_k hA hτ
  refine ⟨Int.natAbs_pos.mpr hne, ?_⟩
  have hcast : ((quotMap tupleSum τ).natAbs : ℤ) * (N : ℤ) ≤ (k : ℤ) * (X : ℤ) := by
    rw [Int.natCast_natAbs]
    exact hbound
  exact_mod_cast hcast

/-- The diagonal and far triples each cost at most one quarter of a good row's threshold. -/
theorem ed2_fine_rows {plus : Bool} (hSizes : ds2RectSizes plus) (p : DS2Params) (k : ℕ)
    (hk : 1 ≤ k) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ED2Targets X p k A → ∀ b ∈ ds2Rects plus X p,
      ((tripleSetMap (tuples A k) tupleSum b.2).card : ℝ) ≤
        srDiv X p.primeSide * m A ^ (2 * k) ∧
      (∀ τ ∈ tripleSetMap (tuples A k) tupleSum b.2,
        1 ≤ (quotMap tupleSum τ).natAbs ∧ (quotMap tupleSum τ).natAbs * b.2 ≤ k * X) ∧
      ∀ j : ℕ, height7 X p.primeSide A k b.2 ≤ row7 X A k b j →
        srV X p.primeSide * m A ^ (2 * k) / 2 ≤
        ((fineTriplesMap (tuples A k) tupleSum b.2 (α_k X j)
          (srWidth X p.primeSide b.2)).card : ℝ) := by
  let p₀ := p.primeSide
  obtain ⟨Xd, hXd, hdiv⟩ := divisor_budget7 (srLambda p₀) (lambda_pos p₀) k hk
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  let gap := p.a - (ds2Theta + srR p₀) - srLambda p₀
  have hr : 4 * srR p₀ ≤ p.a - ds2Theta := four_mul_r_le_gap p
  have hgap : 0 < gap := by
    dsimp only [gap, srLambda]
    linarith only [hr, r_pos p₀]
  obtain ⟨Xl, _, hlarge⟩ := ps_log_budget_of 4 gap 0 hgap
  refine ⟨max Xd (max Xs Xl), hXd.trans (le_max_left _ _), ?_⟩
  intro X hX A hA b hb
  simp only [max_le_iff] at hX
  obtain ⟨hxd, hxs, hxl⟩ := hX
  obtain ⟨hkX, hdivX⟩ := hdiv X hxd
  have hX3 := hXd.trans hxd
  have hx := x_pos hX3
  have hv : 0 < srV X p₀ := Real.rpow_pos_of_pos hx _
  have hDv : 0 < srDiv X p₀ := Real.rpow_pos_of_pos hx _
  have hΓ : 0 < srGamma X p₀ := by unfold srGamma; positivity
  obtain ⟨_, hN, _, _, hNupper⟩ := (hsizes X hxs).2 b hb
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hm := m_pos hA.2.1
  have hmk : 0 < m A ^ (2 * k) := pow_pos hm _
  have hsupp := targets_support hA
  let total : ℝ := (tripleSetMap (tuples A k) tupleSum b.2).card
  have htotal : total ≤ srDiv X p₀ * m A ^ (2 * k) := triple_count7 hsupp hdivX hDv.le
  refine ⟨htotal, fun τ hτ => triple_quotient_support7 hsupp hτ, ?_⟩
  have hgrow : (4 : ℝ) ≤ x X ^ gap := by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num), pow_zero, mul_one] using hlarge X hxl
  have hNsmall : (b.2 : ℝ) ≤ srV X p₀ / 4 * x X ^ p.a := calc
    _ ≤ x X ^ (ds2Theta + srR p₀) := hNupper.le
    _ ≤ x X ^ (ds2Theta + srR p₀) * x X ^ gap / 4 := by
      have h := mul_le_mul_of_nonneg_left hgrow (Real.rpow_nonneg hx.le (ds2Theta + srR p₀))
      linarith only [h]
    _ = x X ^ p.a * srV X p₀ / 4 := by
      rw [srV, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 2
      dsimp only [gap]
      ring
    _ = _ := by ring
  have hdiag : (b.2 : ℝ) * (energy k A : ℝ) ≤ srV X p₀ * m A ^ (2 * k) / 4 := calc
    _ ≤ (srV X p₀ / 4 * x X ^ p.a) * (energy k A : ℝ) :=
      mul_le_mul_of_nonneg_right hNsmall (Nat.cast_nonneg _)
    _ = srV X p₀ / 4 * (x X ^ p.a * (energy k A : ℝ)) := by ring
    _ ≤ srV X p₀ / 4 * m A ^ (2 * k) := mul_le_mul_of_nonneg_left hA.2.2 (by positivity)
    _ = _ := by ring
  have hΓv : srGamma X p₀ * srV X p₀ = 2 * srDiv X p₀ := by
    unfold srGamma
    exact div_mul_cancel₀ _ hv.ne'
  have htail : total / (2 * srGamma X p₀) ≤ srV X p₀ * m A ^ (2 * k) / 4 := calc
    _ ≤ (srDiv X p₀ * m A ^ (2 * k)) / (2 * srGamma X p₀) :=
      div_le_div_of_nonneg_right htotal (by positivity)
    _ = _ := by
      rw [div_eq_iff (by positivity)]
      linear_combination (-(m A ^ (2 * k) / 2)) * hΓv
  intro j hj
  let fine : ℝ :=
    (fineTriplesMap (tuples A k) tupleSum b.2 (α_k X j) (srWidth X p₀ b.2)).card
  have hnorm : srV X p₀ * m A ^ (2 * k) ≤
      (b.2 : ℝ) * (energy k A : ℝ) + fine + total / (2 * srGamma X p₀) := by
    apply le_of_mul_le_mul_left _ hNr
    calc
      _ = height7 X p₀ A k b.2 := by rw [height7]; ring
      _ ≤ row7 X A k b j := hj
      _ ≤ _ := by
        have hb' := weightedRowMap_bound (tuples A k) tupleSum b.1 b.2 hN (srGamma X p₀) hΓ
          (α_k X j)
        rw [diffCountMap_tuples_zero] at hb'
        simpa only [row7, srWidth, fine, total] using hb'
  change srV X p₀ * m A ^ (2 * k) / 2 ≤ fine
  linarith only [hnorm, hdiag, htail]

private lemma torusDist_natAbs (h : ℤ) (α : ℝ) :
    torusDist ((h.natAbs : ℝ) * α) = torusDist ((h : ℝ) * α) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_neg hh, Int.cast_neg, neg_mul, PowerSavingRankRange.torusDist_neg]

private lemma sum_fine_card_mul_eq_sum_witness7 {ι : Type*} (X N : ℕ) (S : Finset ι)
    (σ : ι → ℤ) (G : Finset ℕ) (w : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ G, ((fineTriplesMap S σ N (α_k X j) w).card : ℝ) * f j =
      ∑ τ ∈ tripleSetMap S σ N, ∑ j ∈ srWitness X G (quotMap σ τ).natAbs w, f j := by
  let near (j : ℕ) (τ : (ι × ι) × ℕ) := torusDist ((quotMap σ τ : ℝ) * α_k X j) ≤ w
  calc
    _ = ∑ j ∈ G, ∑ τ ∈ tripleSetMap S σ N, if near j τ then f j else 0 := by
      refine sum_congr rfl fun j _ => ?_
      calc
        _ = ∑ _τ ∈ (tripleSetMap S σ N).filter (near j), f j := by
          change (((tripleSetMap S σ N).filter (near j)).card : ℝ) * f j = _
          rw [sum_const, nsmul_eq_mul]
        _ = _ := sum_filter ..
    _ = ∑ τ ∈ tripleSetMap S σ N, ∑ j ∈ G, if near j τ then f j else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun τ _ => ?_
      rw [srWitness, sum_filter]
      simp only [near, torusDist_natAbs]

/-- Double-count fine incidences with prime-side square weights and select a maximizing triple. -/
theorem ed2_witness_mass {plus : Bool} (hSizes : ds2RectSizes plus) (p : DS2Params) (k : ℕ)
    (hk : 1 ≤ k) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ED2Targets X p k A → ∀ b ∈ ds2Rects plus X p,
      ∀ (Z : ℝ → ℂ) (G : Finset ℕ), (∀ j ∈ G, height7 X p.primeSide A k b.2 ≤ row7 X A k b j) →
      0 < gridMean (P X) G Z →
      ∃ τ ∈ tripleSetMap (tuples A k) tupleSum b.2,
        1 ≤ (quotMap tupleSum τ).natAbs ∧ (quotMap tupleSum τ).natAbs * b.2 ≤ k * X ∧
        srV X p.primeSide / (2 * srDiv X p.primeSide) *
            gridMean (P X) G Z ≤
          gridMean (P X) (srWitness X G (quotMap tupleSum τ).natAbs
            (srWidth X p.primeSide b.2)) Z := by
  let p₀ := p.primeSide
  obtain ⟨X₁, hX₁, hfine⟩ := ed2_fine_rows hSizes p k hk
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA b hb Z G hG hmass
  obtain ⟨htotal, hquot, hrows⟩ := hfine X hX A hA b hb
  have hx := x_pos (hX₁.trans hX)
  have hm := m_pos hA.2.1
  have hmk : 0 < m A ^ (2 * k) := pow_pos hm _
  have hv : 0 < srV X p₀ := Real.rpow_pos_of_pos hx _
  have hDv : 0 < srDiv X p₀ := Real.rpow_pos_of_pos hx _
  let triples := tripleSetMap (tuples A k) tupleSum b.2
  let weight (j : ℕ) := ‖Z (α_k X j)‖ ^ 2
  let mass (E : Finset ℕ) := gridMean (P X) E Z
  let witnessMass (τ : ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) :=
    mass (srWitness X G (quotMap tupleSum τ).natAbs (srWidth X p₀ b.2))
  let lower := srV X p₀ * m A ^ (2 * k) / 2
  have hsum : lower * mass G ≤ ∑ τ ∈ triples, witnessMass τ := calc
    _ = (∑ j ∈ G, lower * weight j) / (P X : ℝ) := by
      simp only [weight, mass, gridMean, α_k, ← mul_sum, mul_div_assoc]
    _ ≤ (∑ j ∈ G,
        ((fineTriplesMap (tuples A k) tupleSum b.2 (α_k X j) (srWidth X p₀ b.2)).card : ℝ) *
          weight j) / (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hrows j (hG j hj)) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [sum_fine_card_mul_eq_sum_witness7, sum_div]
      rfl
  have hGmass : 0 < mass G := hmass
  have hlower : 0 < lower := by dsimp only [lower]; positivity
  have hpositive : 0 < lower * mass G := mul_pos hlower hGmass
  have hne : triples.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hsum
    exact (not_le_of_gt hpositive) hsum
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image triples witnessMass hne
  obtain ⟨hd, hspan⟩ := hquot τ hτ
  refine ⟨τ, hτ, hd, hspan, ?_⟩
  change srV X p₀ / (2 * srDiv X p₀) * mass G ≤ witnessMass τ
  apply le_of_mul_le_mul_left _ (mul_pos hDv hmk)
  calc
    _ = lower * mass G := by
      dsimp only [lower]
      field_simp [hDv.ne']
    _ ≤ ∑ υ ∈ triples, witnessMass υ := hsum
    _ ≤ ∑ _υ ∈ triples, witnessMass τ := sum_le_sum hmax
    _ = (triples.card : ℝ) * witnessMass τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right htotal (Rows.gridMean_nonneg _ _ _)

end
end EnergyDS2
end Goldbach
