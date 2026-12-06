import Goldbach.DoubleSieve6Chambers

/-! The sorted slice is one simplex, with vertices given by adjacent gaps. -/

namespace Goldbach.DS6.Finite

open Finset Set DS5Chambers
open scoped Classical

noncomputable section

/-- Vertex `j` sets the first `j` coordinates to the roughness threshold
and makes all the remaining coordinates equal. -/
def rootCoordinates (k : ℕ) (t : ℝ) (j i : Fin k) : ℝ :=
  t + if j ≤ i then (1 - (k : ℝ) * t) / (k - j.val : ℕ) else 0

private theorem sum_const_tail {k : ℕ} (j : Fin k) (a : ℝ) :
    (∑ i : Fin k, if j ≤ i then a else 0) = (k - j.val : ℕ) * a := by
  rw [← sum_filter]
  have h : univ.filter (fun i : Fin k => j ≤ i) = Finset.Ici j := by ext i; simp
  rw [h, sum_const, nsmul_eq_mul, Fin.card_Ici]

theorem rootCoordinates_sum {k : ℕ} (t : ℝ) (j : Fin k) : ∑ i, rootCoordinates k t j i = 1 := by
  simp only [rootCoordinates, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_const_tail, mul_div_cancel₀ _ (by exact_mod_cast (Nat.sub_pos_of_lt j.isLt).ne')]
  ring

private theorem root_rough {k : ℕ} {t : ℝ} (ht : (k : ℝ) * t ≤ 1) (j i : Fin k) :
    t ≤ rootCoordinates k t j i := by
  unfold rootCoordinates
  split
  · have h : 0 ≤ (1 - (k : ℝ) * t) / (k - j.val : ℕ) := div_nonneg (sub_nonneg.mpr ht) (by positivity)
    linarith
  · linarith

private theorem root_mono {k : ℕ} {t : ℝ} (ht : (k : ℝ) * t ≤ 1) (j : Fin k) :
    Monotone (rootCoordinates k t j) := by
  intro i l hil
  by_cases hi : j ≤ i
  · simp [rootCoordinates, hi, hi.trans hil]
  · simpa [rootCoordinates, hi] using root_rough ht j l

/-- The gap decomposition covers the whole closed sorted slice. -/
theorem sortedSlice_eq_root {n : ℕ} (t : ℚ) (ht : ((n + 1 : ℕ) : ℝ) * (t : ℝ) < 1) :
    sortedSlice t n = simplexHull (fun j (i : Fin n) => rootCoordinates (n + 1) (t : ℝ) j i.castSucc) := by
  ext x
  let k := n + 1
  let u := DS5Plan.closeSlice x
  let a : ℝ := 1 - (k : ℝ) * (t : ℝ)
  have ha : 0 < a := sub_pos.mpr ht
  have hsum : ∑ i, u i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp [u, DS5Plan.closeSlice]
  constructor
  · intro hx
    obtain ⟨hmono, hrough⟩ : Monotone u ∧ ∀ i, (t : ℝ) ≤ u i := hx
    let f (i : ℕ) : ℝ := if hi : i = 0 then (t : ℝ) else if hj : i - 1 < k then u ⟨i - 1, hj⟩ else (t : ℝ)
    have hf₀ : f 0 = (t : ℝ) := by simp [f]
    have hf₁ (i : Fin k) : f (i.val + 1) = u i := by simp [f, i.isLt]
    let gap (i : Fin k) := f (i.val + 1) - f i.val
    have hgap (i : Fin k) : 0 ≤ gap i := by
      rw [show gap i = u i - f i.val by simp [gap, hf₁], sub_nonneg]
      by_cases hi : i.val = 0
      · simpa [hi, hf₀] using hrough i
      · have hprev : i.val - 1 < k := (Nat.sub_le ..).trans_lt i.isLt
        rw [show f i.val = u ⟨i.val - 1, hprev⟩ by simp [f, hi, hprev]]
        exact hmono (show (⟨i.val - 1, hprev⟩ : Fin k) ≤ i from Nat.sub_le ..)
    have hpref (i : Fin k) : (∑ j : Fin k, if j ≤ i then gap j else 0) = u i - t := by
      rw [← sum_filter]
      convert sum_prefix_differences f (Nat.succ_le_of_lt i.isLt) using 1
      · simp only [gap, Fin.le_def, Nat.lt_succ_iff]
      · rw [hf₁, hf₀]
    have htot : (∑ j : Fin k, (k - j.val : ℕ) * gap j) = a := by
      calc
        _ = ∑ j : Fin k, ∑ i : Fin k, if j ≤ i then gap j else 0 := by
          simp_rw [sum_const_tail]
        _ = ∑ i : Fin k, (u i - (t : ℝ)) := by rw [sum_comm]; simp only [hpref]
        _ = a := by rw [sum_sub_distrib, show (∑ i : Fin k, u i) = 1 from hsum]; simp [a]
    let w : Fin k → ℝ := fun j => (k - j.val : ℕ) * gap j / a
    have hw (j : Fin k) : 0 ≤ w j := div_nonneg (mul_nonneg (by positivity) (hgap j)) ha.le
    have hsw : ∑ j, w j = 1 := by rw [show (∑ j, w j) = (∑ j, (k - j.val : ℕ) * gap j) / a by simp [w, sum_div], htot, div_self ha.ne']
    have hcomb (i : Fin k) : u i = ∑ j, w j * rootCoordinates k (t : ℝ) j i := by
      simp only [rootCoordinates, mul_add, sum_add_distrib, ← sum_mul, hsw, one_mul]
      have he (j : Fin k) :
          w j * (if j ≤ i then (1 - (k : ℝ) * (t : ℝ)) / (k - j.val : ℕ) else 0) =
          if j ≤ i then gap j else 0 := by
        by_cases hj : j ≤ i
        · have hd : (↑(k - j.val : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt j.isLt).ne'
          simp only [if_pos hj, w, ← show a = 1 - (k : ℝ) * (t : ℝ) from rfl]
          field_simp
        · simp [hj]
      -- The factors inside the sum retain their own vertex index.
      simp_rw [he, hpref]
      ring
    exact ⟨w, hw, hsw, fun i => by simpa [u, DS5Plan.closeSlice, k] using hcomb i.castSucc⟩
  · intro hx
    obtain ⟨w, hw, hsumw, hx⟩ := hx
    let v (i : Fin k) : ℝ := ∑ j, w j * rootCoordinates k (t : ℝ) j i
    have hsumv : ∑ i, v i = 1 := by
      simp only [v]
      rw [sum_comm]
      simp_rw [← mul_sum, rootCoordinates_sum, mul_one]
      exact hsumw
    have he : u = v := by
      have hx' : x = fun i => v i.castSucc := funext hx
      simpa only [u, hx'] using closeSlice_recover hsumv
    change Monotone u ∧ ∀ i, (t : ℝ) ≤ u i
    rw [he]
    constructor
    · intro i l hle
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (root_mono ht.le j hle) (hw j)
    · intro i
      calc
        (t : ℝ) = ∑ j : Fin k, w j * (t : ℝ) := by rw [← sum_mul, hsumw, one_mul]
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (root_rough ht.le j i) (hw j)

end
end Goldbach.DS6.Finite
