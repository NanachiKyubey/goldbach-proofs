import Goldbach.DoubleSieve3Defs
import Goldbach.DoubleSieveProfileVar

/-! # DS3 · A2r: profile regularity, shared part

Constants of the DS3 profile (`17/131`, `524` cells, thin charge `256`) for the two profiles
`ds3Rho5` and `ds3Rho2`:

* `zR2`, the lower end of the integrals, `log Z ≥ (17/131) log x`;
* size of the overshoot numerator and of `ds3Psi` (`≤ 1436` on five factors, `≤ 528` on two);
* measurability of cells and thin bits;
* the rank of the last factor (`≤ 2·524 + 3 = 1051` values) and the generic window variation
  (`window_sum_gen`: variation constant `2·1051 + 1 = 2103`);
* `hh t = 1/(t log t)` and its integral.

All declarations live in `Goldbach.Ds3Reg`. The generic helpers `DsA1.step_le`, `DsA1.bv_of_rank`,
`DsA1.window_var_le`, `DsA1.ii_of_bdd`, `DsA1.N4_*`, `DsM1.sublists_sum_abs_le`, `DsM1.dsRw_*` are
imported from the proved `2/15` chain. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace Ds3Reg

/-- Lower end of the integrals. -/
def zR2 (X : ℕ) : ℝ := (sr2Z X ds3Theta : ℝ)

lemma zR2_facts {X : ℕ} (hX : 16 ≤ X) :
    2 ≤ zR2 X ∧ zR2 X ≤ x X ∧ 1 < x X ∧ 17 / 131 * Real.log (x X) ≤ Real.log (zR2 X) := by
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx1 : 1 < x X := by linarith
  have hv1 : 1 < x X ^ ds3Theta := Real.one_lt_rpow hx1 (by norm_num [ds3Theta])
  have hvx : x X ^ ds3Theta ≤ x X := by
    calc x X ^ ds3Theta ≤ x X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [ds3Theta])
      _ = x X := Real.rpow_one _
  have hge : x X ^ ds3Theta ≤ zR2 X := Nat.le_ceil _
  refine ⟨?_, ?_, hx1, ?_⟩
  · have : 1 < sr2Z X ds3Theta := Nat.lt_ceil.mpr (by exact_mod_cast hv1)
    unfold zR2
    exact_mod_cast this
  · unfold zR2 sr2Z
    have : ⌈x X ^ ds3Theta⌉₊ ≤ X := Nat.ceil_le.mpr (by simpa [x] using hvx)
    unfold x
    exact_mod_cast this
  · have h := Real.log_le_log (by positivity) hge
    rw [Real.log_rpow (by linarith)] at h
    simpa [ds3Theta] using h

lemma log_ge {X : ℕ} (hZ : 2 ≤ zR2 X) {t : ℝ} (ht : zR2 X ≤ t) :
    Real.log (zR2 X) ≤ Real.log t :=
  Real.log_le_log (by linarith) ht

lemma logZ_pos {X : ℕ} (hZ : 2 ≤ zR2 X) : 0 < Real.log (zR2 X) := Real.log_pos (by linarith)

/-! ### Size of the overshoot numerator and of `ds3Psi` -/

lemma ds3Num_nil (τ : DSTable) : ds3Num τ [] = 0 := by
  have h : ds3Eligible [] = false := by decide
  simp [ds3Num, h]

lemma ds3Num_abs_le {τ : DSTable} (hτ : ds3TableOK τ) (cells : List ℕ) :
    |ds3Num τ cells| ≤ 500000000 := by
  unfold ds3Num
  dsimp only
  split_ifs
  · exact hτ _
  · simp

lemma ds3MarkValue_nil (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) :
    ds3MarkValue τ plus v [] = 0 := by
  unfold ds3MarkValue
  simp only [List.map_nil, ds3Num_nil]
  split_ifs <;> simp

lemma ds3MarkValue_abs_le {τ : DSTable} (hτ : ds3TableOK τ) (plus : Bool) (v S : List (ℕ × ℕ)) :
    |ds3MarkValue τ plus v S| ≤ 500000000 := by
  have ha := ds3Num_abs_le hτ (S.map Prod.fst)
  have ha' := abs_le.mp ha
  unfold ds3MarkValue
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

lemma ds3Poly_sub_abs_le {τ : DSTable} (hτ : ds3TableOK τ) (plus : Bool) (v : List (ℕ × ℕ)) :
    |ds3Poly τ plus v - 100000000| ≤ 500000000 * (2 ^ v.length - 1) := by
  have h := DsM1.sublists_sum_abs_le (ds3MarkValue τ plus v) 500000000 (ds3MarkValue_nil τ plus v)
    (ds3MarkValue_abs_le hτ plus v) v
  unfold ds3Poly
  have e : (ds3Q : ℤ) = 100000000 := rfl
  rw [e]
  simpa using h

lemma ds3RNum_nonneg (τ : DSTable) (k : ℕ) (cells : List ℕ) : 0 ≤ ds3RNum τ k cells := by
  unfold ds3RNum
  dsimp only
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma ds3RNum_le {τ : DSTable} (hτ : ds3TableOK τ) (k : ℕ) (cells : List ℕ) :
    ds3RNum τ k cells ≤ 100000000 + 500000000 * (2 ^ k - 1) := by
  unfold ds3RNum
  dsimp only
  have h2k : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  split_ifs with h
  · apply max_le _ (by linarith)
    have h1 := ds3Poly_sub_abs_le hτ false
      ((cells.insertionSort (· ≤ ·)).map fun c => (c, 1))
    rw [List.length_map, h.1] at h1
    have h2 := (abs_le.mp h1).2
    linarith
  · linarith

lemma ds3Psi_nonneg (τ : DSTable) (X k : ℕ) (ts : List ℝ) : 0 ≤ ds3Psi τ X k ts := by
  unfold ds3Psi ds3RMax
  have := ds3RNum_nonneg τ k (ts.map (ds3CellX X))
  have h2 : (0 : ℝ) ≤ ((ts.countP fun t => decide (ds3Thin X t) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ (ds3RNum τ k (ts.map (ds3CellX X)) : ℝ) := by exact_mod_cast this
  positivity

lemma ds3Psi_le {τ : DSTable} (hτ : ds3TableOK τ) (X k : ℕ) (ts : List ℝ) (hl : ts.length = k)
    (B : ℝ) (hB : ((100000000 + 500000000 * (2 ^ k - 1) : ℤ) : ℝ) / 100000000 + 256 * k ≤ B) :
    ds3Psi τ X k ts ≤ B := by
  unfold ds3Psi ds3RMax
  have h1 : (ds3RNum τ k (ts.map (ds3CellX X)) : ℝ) ≤
      ((100000000 + 500000000 * (2 ^ k - 1) : ℤ) : ℝ) := by
    exact_mod_cast ds3RNum_le hτ k _
  have h2 : ((ts.countP fun t => decide (ds3Thin X t) : ℕ) : ℝ) ≤ k := by
    have := List.countP_le_length (p := fun t => decide (ds3Thin X t)) (l := ts)
    rw [hl] at this
    exact_mod_cast this
  have h3 : (ds3RNum τ k (ts.map (ds3CellX X)) : ℝ) / 100000000 ≤
      ((100000000 + 500000000 * (2 ^ k - 1) : ℤ) : ℝ) / 100000000 :=
    div_le_div_of_nonneg_right h1 (by norm_num)
  linarith

lemma ds3Psi_le5 {τ : DSTable} (hτ : ds3TableOK τ) (X : ℕ) (ts : List ℝ) (hl : ts.length = 5) :
    ds3Psi τ X 5 ts ≤ 1436 :=
  ds3Psi_le hτ X 5 ts hl 1436 (by norm_num)

lemma ds3Psi_le2 {τ : DSTable} (hτ : ds3TableOK τ) (X : ℕ) (ts : List ℝ) (hl : ts.length = 2) :
    ds3Psi τ X 2 ts ≤ 528 :=
  ds3Psi_le hτ X 2 ts hl 528 (by norm_num)

end Ds3Reg

end

end Goldbach
