import Goldbach.DoubleSieve6PiecesSingleStopped
import Goldbach.DoubleSieve6Range

/-! Discrete layer cake for the common trapezoids. Their values on integer
inputs are multiples of 1/X, giving an exact finite average of sharp cuts. -/

namespace Goldbach.DS6.Pieces

open Finset
open scoped Classical

noncomputable section

private def slotEndpoints : Slot → ℕ → ℕ × ℕ
  | .left, X => (250 * X, 500 * X)
  | .right, X => (500 * X, 1000 * X)

def rampSlice (slot : Slot) (X j : ℕ) : ℝ × ℝ :=
  (((slotEndpoints slot X).1 + j - 1 : ℕ) / (1000 : ℝ),
    ((slotEndpoints slot X).2 - j : ℕ) / (1000 : ℝ))

private def heightCount (slot : Slot) (X n : ℕ) : ℕ :=
  min X (min (1000 * n - (slotEndpoints slot X).1) ((slotEndpoints slot X).2 - 1000 * n))

private theorem cast_sub_max (a b : ℕ) :
    ((a - b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have h' := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h'))]

private theorem cutoff_eq_count (slot : Slot) {X : ℕ} (hX : 0 < X) (n : ℕ) :
    commonCutoff slot X n = (heightCount slot X n : ℝ) / X := by
  let a := (slotEndpoints slot X).1
  let b := (slotEndpoints slot X).2
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have he : commonCutoff slot X n = trapezoid ((a : ℝ) / 1000) ((b : ℝ) / 1000)
      ((X : ℝ) / 1000) n := by
    cases slot <;> simp only [commonCutoff, a, b, slotEndpoints, x, Nat.cast_mul, Nat.cast_ofNat] <;>
      congr 1 <;> ring
  have hleft : ((n : ℝ) - (a : ℝ) / 1000) / ((X : ℝ) / 1000) =
      (1000 * n - a) / (X : ℝ) := by field_simp
  have hright : ((b : ℝ) / 1000 - (n : ℝ)) / ((X : ℝ) / 1000) =
      (b - 1000 * n) / (X : ℝ) := by field_simp
  have he₁ : (1 : ℝ) = (X : ℝ) / X := (div_self hx.ne').symm
  rw [he, trapezoid, hleft, hright, he₁]
  change max 0 (min ((X : ℝ) / X) (min ((1000 * n - a) / (X : ℝ))
    ((b - 1000 * n) / (X : ℝ)))) =
    ((min X (min (1000 * n - a) (b - 1000 * n)) : ℕ) : ℝ) / X
  have hi : 0 ≤ (X : ℝ)⁻¹ := inv_nonneg.mpr hx.le
  simp only [Nat.cast_min, cast_sub_max, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
  rw [← min_mul_of_nonneg _ _ hi, ← min_mul_of_nonneg _ _ hi]
  conv_lhs => rw [← zero_mul ((X : ℝ)⁻¹), ← max_mul_of_nonneg _ _ hi]
  rw [max_min_distrib_left, max_min_distrib_left, max_eq_right hx.le]

private theorem slice_membership (slot : Slot) {X j n : ℕ} (hj : j ∈ Icc 1 X) :
    j ≤ heightCount slot X n ↔ (n : ℝ) ∈ Set.Ioc (rampSlice slot X j).1 (rampSlice slot X j).2 := by
  have h₁ := (mem_Icc.mp hj).1
  have h₂ := (mem_Icc.mp hj).2
  simp only [heightCount, le_min_iff, rampSlice, Set.mem_Ioc, h₂, true_and]
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1000), le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  norm_cast
  rw [mul_comm n 1000]
  omega

theorem rampSlice_support (slot : Slot) {X j : ℕ} (hj : j ∈ Icc 1 X) :
    x X / 8 ≤ (rampSlice slot X j).1 ∧ (rampSlice slot X j).1 ≤ (rampSlice slot X j).2 ∧
      (rampSlice slot X j).2 ≤ 2 * x X := by
  have h₁ := (mem_Icc.mp hj).1
  have h₂ := (mem_Icc.mp hj).2
  cases slot <;> simp only [rampSlice, slotEndpoints, x]
  · have hl : 250 * X ≤ 250 * X + j - 1 := by omega
    have hm : 250 * X + j - 1 ≤ 500 * X - j := by omega
    have hh : 500 * X - j ≤ 500 * X := Nat.sub_le _ _
    constructor
    · have h : (250 * X : ℕ) ≤ ((250 * X + j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hl
      push_cast at h
      linarith
    · exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by norm_num),
        by have h : ((500 * X - j : ℕ) : ℝ) ≤ (500 * X : ℕ) := Nat.cast_le.mpr hh
           push_cast at h
           linarith⟩
  · have hl : 500 * X ≤ 500 * X + j - 1 := by omega
    have hm : 500 * X + j - 1 ≤ 1000 * X - j := by omega
    have hh : 1000 * X - j ≤ 1000 * X := Nat.sub_le _ _
    constructor
    · have h : (500 * X : ℕ) ≤ ((500 * X + j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hl
      push_cast at h
      linarith
    · exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by norm_num),
        by have h : ((1000 * X - j : ℕ) : ℝ) ≤ (1000 * X : ℕ) := Nat.cast_le.mpr hh
           push_cast at h
           linarith⟩

theorem commonCutoff_layers (slot : Slot) {X : ℕ} (hX : 0 < X) (n : ℕ) :
    commonCutoff slot X n =
      (∑ j ∈ Icc 1 X, if (n : ℝ) ∈ Set.Ioc (rampSlice slot X j).1 (rampSlice slot X j).2
        then (1 : ℝ) else 0) / X := by
  rw [cutoff_eq_count slot hX]
  congr 1
  have hcap : heightCount slot X n ≤ X := min_le_left _ _
  have hset : (Icc 1 X).filter (fun j => (n : ℝ) ∈
      Set.Ioc (rampSlice slot X j).1 (rampSlice slot X j).2) = Icc 1 (heightCount slot X n) := by
    ext j
    constructor
    · intro h
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,
        (slice_membership slot (mem_filter.mp h).1).mpr (mem_filter.mp h).2⟩
    · intro h
      have hj := mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hcap⟩
      exact mem_filter.mpr ⟨hj, (slice_membership slot hj).mp (mem_Icc.mp h).2⟩
  rw [← sum_filter, hset, sum_const, nsmul_eq_mul, mul_one]
  simp [Nat.card_Icc]

def rampWeight (g : Grid) (D : Table) (t : ℝ) (slot : Slot) : DSWeight :=
  fun X n => commonCutoff slot X n * if 1 < n ∧ Squarefree n then
    Real.log (x X) * srPhi (sr2Z (Y X) t) n * D.score g (arithmeticType n) else 0

theorem rampWeight_layers (g : Grid) (D : Table) (t : ℝ) (slot : Slot) {X n : ℕ} (hX : 0 < X) :
    rampWeight g D t slot X n =
      (∑ j ∈ Icc 1 X, sharpWeight g D t (fun _ => rampSlice slot X j) X n) / X := by
  rw [rampWeight, commonCutoff_layers slot hX, div_mul_eq_mul_div, sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have he : (1 : ℝ) < n ↔ 1 < n := by exact_mod_cast (Iff.rfl : (1 < n) ↔ 1 < n)
  by_cases h : (n : ℝ) ∈ Set.Ioc (rampSlice slot X j).1 (rampSlice slot X j).2
  · simp only [if_pos h, one_mul, sharpWeight, outputTest, he, h.1, h.2, and_true]
  · have hf : ¬ (outputTest (rampSlice slot X j) n ∧ Squarefree n) := fun hh => h hh.1.2
    simp only [h, if_false, zero_mul, sharpWeight, if_neg hf]

end

end Goldbach.DS6.Pieces
