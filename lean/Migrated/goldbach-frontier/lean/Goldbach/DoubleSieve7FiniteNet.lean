import Goldbach.DoubleSieve7FinitePricing

/-! Assemble six composite degrees and the prime atom into the signed net. -/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite Finset MeasureTheory
open scoped Classical

noncomputable section

def Five.chain (tables : Five NatTable) : Chain Table Table :=
  ⟨tables.first.table, [(tables.second.table, tables.third.table),
    (tables.fourth.table, tables.fifth.table)], none⟩

def fiveWitness (t : ℚ) (left right : DS6.Grid) (tables : Five NatTable)
    (slot : Slot) (peak margin : ℚ) : Witness := ⟨t, left, right, tables.chain, slot, peak, margin⟩

def fiveNetLower (prices : Component → Interval) (slot : Slot) (peak : ℚ) : ℝ :=
  let D := fun i => prices (.score i)
  let R := fun i => prices (.residual i)
  (D .first).low - (R .first).upperProduct (D .second) - (R .second).upperProduct (D .third) -
    (R .third).upperProduct (D .fourth) - (R .fourth).upperProduct (D .fifth) -
    (peak : ℝ) * ((prices .rough).high * (match slot with
      | .left => (R .fourth).high
      | .right => (R .fifth).high)) - allowance

theorem fiveNetLower_sound (t : ℚ) (left right : DS6.Grid) (tables : Five NatTable)
    (slot : Slot) (peak margin : ℚ) (prices : Component → Interval)
    (hPrices : ∀ b, (prices b).Contains (typeMean t (tables.function left right b)))
    (hRough : 0 ≤ (prices .rough).high) (hPeak : 0 ≤ peak)
    (hLeft : 0 ≤ (prices (.residual .fifth)).low) (hRight : 0 ≤ (prices (.residual .fourth)).low) :
    fiveNetLower prices slot peak ≤ (fiveWitness t left right tables slot peak margin).net := by
  let μ := typeMean t
  let D1 := tables.function left right (.score .first)
  let D2 := tables.function left right (.score .second)
  let D3 := tables.function left right (.score .third)
  let D4 := tables.function left right (.score .fourth)
  let D5 := tables.function left right (.score .fifth)
  have hp : μ (indicator RoughType.prime) = 1 := by simp [μ, typeMean, indicator]
  let b1 := NetBounds.start μ μ .prime .prime D1 (prices (.score .first)) (prices (.residual .first))
    (hPrices _) (hPrices _) hp
  let b2 := b1.rightStep D2 (prices (.score .second)) (prices (.residual .second)) (hPrices _) (hPrices _)
  let b3 := b2.leftStep D3 (prices (.score .third)) (prices (.residual .third)) (hPrices _) (hPrices _)
  let b4 := b3.rightStep D4 (prices (.score .fourth)) (prices (.residual .fourth)) (hPrices _) (hPrices _)
  let b5 := b4.leftStep D5 (prices (.score .fifth)) (prices (.residual .fifth)) (hPrices _) (hPrices _)
  let w := fiveWitness t left right tables slot peak margin
  have hL : 0 ≤ μ w.state.left := hLeft.trans (hPrices (.residual .fifth)).1
  have hR : 0 ≤ μ w.state.right := hRight.trans (hPrices (.residual .fourth)).1
  exact NetBounds.net_sound (w := w) b5 (hPrices .rough).2 hRough hPeak hL hR

theorem degreeCount {t : ℚ} (ht : (1 / 8 : ℚ) < t ∧ t < 1 / 7) : ⌈(1 / t : ℚ)⌉₊ - 2 = 6 := by
  have hp : 0 < t := (by norm_num : (0 : ℚ) < 1/8).trans ht.1
  have h : ⌈(1 / t : ℚ)⌉₊ = 8 := by
    apply (Nat.ceil_eq_iff (by decide : (8 : ℕ) ≠ 0)).mpr
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
    constructor
    · exact (lt_div_iff₀ hp).2 (by linarith [ht.2])
    · exact (div_le_iff₀ hp).2 (by linarith [ht.1])
  rw [h]

theorem degreeIndices : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide +kernel

def sumSix (prime : Interval) (degrees : ℕ → Interval) : Interval :=
  ⟨prime.low + ∑ n ∈ Finset.Icc 1 6, (degrees n).low,
    prime.high + ∑ n ∈ Finset.Icc 1 6, (degrees n).high⟩

theorem typeMean_of_six {t : ℚ} (ht : (1 / 8 : ℚ) < t ∧ t < 1 / 7) (f : RoughType → ℝ)
    (prime : Interval) (degrees : ℕ → Interval) (hPrime : prime.Contains (f .prime))
    (hDegree : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → (degrees n).Contains
      (∫ x : Fin n → ℝ in sortedSlice t n, f (.composite (n+1) (DS5Plan.closeSlice x)) /
        ∏ i, DS5Plan.closeSlice x i)) :
    (sumSix prime degrees).Contains (typeMean t f) := by
  have hd := typeMean_interval (t := t) f prime degrees hPrime (by
    intro n hn
    rw [degreeCount ht, Finset.mem_Icc] at hn
    exact hDegree n hn.1 hn.2)
  simpa only [degreeCount ht, sumSix] using hd

theorem openType_bound_from_degrees {g : DS6.Grid} {t : ℚ} (hg : DS7.Grid.Valid g t)
    (ht : (1 / 8 : ℚ) < t ∧ t < 1 / 7) (f : RoughType → ℝ) {peak : ℝ}
    (hp : f .prime ≤ peak)
    (h : ∀ k : ℕ, 2 ≤ k → k ≤ 7 → ∀ u : Fin k → ℝ, g.openType (.composite k u) → f (.composite k u) ≤ peak)
    (x : RoughType) (hx : g.openType x) : f x ≤ peak := by
  cases x with
  | prime => exact hp
  | composite k u =>
    have hg' := typeIGrid_valid hg (ht.2.trans (by norm_num : (1/7 : ℚ) < 1/6)).le
    have ⟨h2, h7⟩ := openType_degree hg' ht.1 (openType_typeIGrid hg hx)
    exact h k h2 h7 u hx

end
end Goldbach.DS7.Finite
