import Goldbach.DoubleSieveSignsR
import Goldbach.DoubleSieve4VarianceLabels

/-! # Double sieve 4 · V2: size of the overshoot numerators and of `ds4Psi`

As `DsM1.markValue_abs_le`, `dsPoly_sub_abs_le`, `dsRNum_le`, `dsPsi_le` with the DS4 constants:
`|ds4Poly - 10^8| ≤ 5·10^8 (2^k - 1)` on a list of length `k`, hence `0 ≤ ds4RNum τ k ≤ (1 + 5(2^k - 1))·10^8`,
`0 ≤ ds4Psi τ X 5 ≤ 156 + 5·256 = 1436` and `0 ≤ ds4Psi τ X 2 ≤ 16 + 2·256 = 528`. -/

namespace Goldbach.Ds4V

open Finset
open scoped Classical

noncomputable section

lemma ds4Num_nil (τ : DSTable) : ds4Num τ [] = 0 := by
  have h : ds4Eligible ([] : List ℕ) = false := by decide
  simp [ds4Num, h]

lemma ds4Num_abs_le {τ : DSTable} (hτ : ds4TableOK τ) (cells : List ℕ) :
    |ds4Num τ cells| ≤ 500000000 := by
  unfold ds4Num
  dsimp only
  split_ifs
  · exact hτ _
  · simp

lemma ds4MarkValue_nil (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) :
    ds4MarkValue τ plus v [] = 0 := by
  unfold ds4MarkValue
  simp only [List.map_nil, ds4Num_nil]
  split_ifs <;> simp

lemma ds4MarkValue_abs_le {τ : DSTable} (hτ : ds4TableOK τ) (plus : Bool) (v S : List (ℕ × ℕ)) :
    |ds4MarkValue τ plus v S| ≤ 500000000 := by
  have ha := ds4Num_abs_le hτ (S.map Prod.fst)
  have ha' := abs_le.mp ha
  unfold ds4MarkValue
  dsimp only
  split_ifs
  · exact ha
  · simp
  · rw [abs_le]
    constructor
    · exact (le_min ha'.1 (by norm_num))
    · exact (min_le_left _ _).trans ha'.2
  · rw [abs_le]
    constructor
    · exact ha'.1.trans (le_max_left _ _)
    · exact max_le ha'.2 (by norm_num)

lemma ds4Poly_sub_abs_le {τ : DSTable} (hτ : ds4TableOK τ) (plus : Bool) (v : List (ℕ × ℕ)) :
    |ds4Poly τ plus v - 100000000| ≤ 500000000 * (2 ^ v.length - 1) := by
  have h := DsM1.sublists_sum_abs_le (ds4MarkValue τ plus v) 500000000 (ds4MarkValue_nil τ plus v)
    (ds4MarkValue_abs_le hτ plus v) v
  unfold ds4Poly
  have e : (ds4Q : ℤ) = 100000000 := rfl
  rw [e]
  simpa using h

lemma ds4RNum_nonneg (τ : DSTable) (k : ℕ) (cells : List ℕ) : 0 ≤ ds4RNum τ k cells := by
  unfold ds4RNum
  dsimp only
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma ds4RNum_le {τ : DSTable} (hτ : ds4TableOK τ) (k : ℕ) (cells : List ℕ) :
    ds4RNum τ k cells ≤ 100000000 + 500000000 * (2 ^ k - 1) := by
  have hk : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  unfold ds4RNum
  dsimp only
  split_ifs with h
  · apply max_le _ (by linarith)
    have h1 := ds4Poly_sub_abs_le hτ false ((cells.insertionSort (· ≤ ·)).map fun c => (c, 1))
    rw [List.length_map, h.1] at h1
    have h2 := (abs_le.mp h1).2
    linarith
  · linarith

lemma ds4RNum_le5 {τ : DSTable} (hτ : ds4TableOK τ) (cells : List ℕ) :
    (ds4RNum τ 5 cells : ℝ) ≤ 15600000000 := by
  have h := ds4RNum_le hτ 5 cells
  norm_num at h
  exact_mod_cast h

lemma ds4RNum_le2 {τ : DSTable} (hτ : ds4TableOK τ) (cells : List ℕ) :
    (ds4RNum τ 2 cells : ℝ) ≤ 1600000000 := by
  have h := ds4RNum_le hτ 2 cells
  norm_num at h
  exact_mod_cast h

lemma ds4RNum_nonneg' (τ : DSTable) (k : ℕ) (cells : List ℕ) : (0 : ℝ) ≤ (ds4RNum τ k cells : ℝ) := by
  exact_mod_cast ds4RNum_nonneg τ k cells

/-! ### `Psi5`, `Psi2` and `ds4Psi` -/

lemma Psi5_nonneg (τ : DSTable) (k₁ k₂ k₃ k₄ k₅ : ℕ) : 0 ≤ Psi5 τ k₁ k₂ k₃ k₄ k₅ := by
  unfold Psi5 ds4RMax
  have h3 := ds4RNum_nonneg' τ 5 [k₁ / 2, k₂ / 2, k₃ / 2, k₄ / 2, k₅ / 2]
  positivity

lemma Psi5_le {τ : DSTable} (hτ : ds4TableOK τ) (k₁ k₂ k₃ k₄ k₅ : ℕ) :
    Psi5 τ k₁ k₂ k₃ k₄ k₅ ≤ 1436 := by
  unfold Psi5 ds4RMax
  have h1 := ds4RNum_le5 hτ [k₁ / 2, k₂ / 2, k₃ / 2, k₄ / 2, k₅ / 2]
  have h2 : ((k₁ % 2 + k₂ % 2 + k₃ % 2 + k₄ % 2 + k₅ % 2 : ℕ) : ℝ) ≤ 5 := by
    have : k₁ % 2 + k₂ % 2 + k₃ % 2 + k₄ % 2 + k₅ % 2 ≤ 5 := by omega
    exact_mod_cast this
  linarith

lemma Psi2_nonneg (τ : DSTable) (k₁ k₂ : ℕ) : 0 ≤ Psi2 τ k₁ k₂ := by
  unfold Psi2 ds4RMax
  have h3 := ds4RNum_nonneg' τ 2 [k₁ / 2, k₂ / 2]
  positivity

lemma Psi2_le {τ : DSTable} (hτ : ds4TableOK τ) (k₁ k₂ : ℕ) : Psi2 τ k₁ k₂ ≤ 528 := by
  unfold Psi2 ds4RMax
  have h1 := ds4RNum_le2 hτ [k₁ / 2, k₂ / 2]
  have h2 : ((k₁ % 2 + k₂ % 2 : ℕ) : ℝ) ≤ 2 := by
    have : k₁ % 2 + k₂ % 2 ≤ 2 := by omega
    exact_mod_cast this
  linarith

lemma ds4Psi_nonneg (τ : DSTable) (X k : ℕ) (ts : List ℝ) : 0 ≤ ds4Psi τ X k ts := by
  unfold ds4Psi ds4RMax
  have h1 := ds4RNum_nonneg' τ k (ts.map (ds4CellX X))
  have h2 : (0 : ℝ) ≤ ((ts.countP fun t => decide (ds4Thin X t) : ℕ) : ℝ) := Nat.cast_nonneg _
  positivity

lemma ds4Psi_le5 {τ : DSTable} (hτ : ds4TableOK τ) (X : ℕ) (ts : List ℝ) (hl : ts.length = 5) :
    ds4Psi τ X 5 ts ≤ 1436 := by
  unfold ds4Psi ds4RMax
  have h1 := ds4RNum_le5 hτ (ts.map (ds4CellX X))
  have h2 : ((ts.countP fun t => decide (ds4Thin X t) : ℕ) : ℝ) ≤ 5 := by
    have := List.countP_le_length (p := fun t => decide (ds4Thin X t)) (l := ts)
    rw [hl] at this
    exact_mod_cast this
  linarith

lemma ds4Psi_le2 {τ : DSTable} (hτ : ds4TableOK τ) (X : ℕ) (ts : List ℝ) (hl : ts.length = 2) :
    ds4Psi τ X 2 ts ≤ 528 := by
  unfold ds4Psi ds4RMax
  have h1 := ds4RNum_le2 hτ (ts.map (ds4CellX X))
  have h2 : ((ts.countP fun t => decide (ds4Thin X t) : ℕ) : ℝ) ≤ 2 := by
    have := List.countP_le_length (p := fun t => decide (ds4Thin X t)) (l := ts)
    rw [hl] at this
    exact_mod_cast this
  linarith

end

end Goldbach.Ds4V
