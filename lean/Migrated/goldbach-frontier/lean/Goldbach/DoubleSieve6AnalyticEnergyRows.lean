import Goldbach.DoubleSieve6AnalyticEnergy
import Goldbach.DoubleSieve6RangeRows
import Batteries.Tactic.OpenPrivate

/-! Fine tuple rows at the actual DS6 short-side bound. -/

namespace Goldbach.DS6

open Finset EnergyK EnergySeventh
open SieveRangeClosing (x_pos lambda_pos)
open scoped Classical

noncomputable section

open private triple_count7 triple_quotient_support7 sum_fine_card_mul_eq_sum_witness7
  from Goldbach.EnergyDoubleSieve4Rows

/-- The diagonal and far triples each cost at most one quarter of a good row's threshold. -/
theorem energy_fine_rows (p : RangeParams) {bs : Boxes} (hSizes : BoxDim bs p) (k : ℕ)
    (hk : 1 ≤ k) :
    sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A → ∀ b ∈ bs X,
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
  obtain ⟨Xs, _, hsizes⟩ := hSizes
  refine ⟨max Xd Xs, hXd.trans (le_max_left _ _), ?_⟩
  intro X hX A hA b hb
  obtain ⟨hxd, hxs⟩ := max_le_iff.mp hX
  obtain ⟨_, hdivX⟩ := hdiv X hxd
  have hX3 := hXd.trans hxd
  have hx := x_pos hX3
  have hv : 0 < srV X p₀ := Real.rpow_pos_of_pos hx _
  have hDv : 0 < srDiv X p₀ := Real.rpow_pos_of_pos hx _
  have hΓ : 0 < srGamma X p₀ := by unfold srGamma; positivity
  obtain ⟨_, hN, _, _, hNupper⟩ := (hsizes X hxs).2 b hb
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hm := m_pos hA.2.1
  have hmk : 0 < m A ^ (2 * k) := pow_pos hm _
  have hsupp : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X :=
    fun n hn => mem_Icc.mp (hA.support hn)
  let total : ℝ := (tripleSetMap (tuples A k) tupleSum b.2).card
  have htotal : total ≤ srDiv X p₀ * m A ^ (2 * k) := triple_count7 hsupp hdivX hDv.le
  refine ⟨htotal, fun τ hτ => triple_quotient_support7 hsupp hτ, ?_⟩
  have hNsmall : (b.2 : ℝ) ≤ srV X p₀ / 4 * x X ^ p.a := calc
    _ ≤ x X ^ (p.a - srLambda p₀) / 4 := hNupper
    _ = _ := by rw [srV, Real.rpow_sub hx, Real.rpow_neg hx.le]; ring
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

/-- Double-count fine incidences with prime-side square weights and select a maximizing triple. -/
theorem energy_witness_mass (p : RangeParams) {bs : Boxes} (hSizes : BoxDim bs p) (k : ℕ)
    (hk : 1 ≤ k) :
    sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A → ∀ b ∈ bs X,
      ∀ (Z : ℝ → ℂ) (G : Finset ℕ), (∀ j ∈ G, height7 X p.primeSide A k b.2 ≤ row7 X A k b j) →
      0 < gridMean (P X) G Z →
      ∃ τ ∈ tripleSetMap (tuples A k) tupleSum b.2,
        1 ≤ (quotMap tupleSum τ).natAbs ∧ (quotMap tupleSum τ).natAbs * b.2 ≤ k * X ∧
        srV X p.primeSide / (2 * srDiv X p.primeSide) *
            gridMean (P X) G Z ≤
          gridMean (P X) (srWitness X G (quotMap tupleSum τ).natAbs
            (srWidth X p.primeSide b.2)) Z := by
  let p₀ := p.primeSide
  obtain ⟨X₁, hX₁, hfine⟩ := energy_fine_rows p hSizes k hk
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

end Goldbach.DS6
