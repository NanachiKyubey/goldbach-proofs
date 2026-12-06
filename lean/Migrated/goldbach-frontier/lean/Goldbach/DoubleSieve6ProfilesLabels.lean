import Goldbach.DoubleSieve6ProfilesCells
import Mathlib.Data.Fin.Tuple.Sort

/-! The half-open one-dimensional mesh and canonical sorted cell labels. -/

namespace Goldbach.DS6

noncomputable section

def sortedCell {J k : ℕ} (j : FineCell J k) : FineCell J k :=
  j ∘ Tuple.sort j

theorem sortedCell_eq_of_monotone {J k : ℕ} {j : FineCell J k} (hj : Monotone j) :
    sortedCell j = j := by
  rw [sortedCell, Tuple.sort_eq_refl_iff_monotone.mpr hj]
  rfl

theorem sortedCell_perm {J k : ℕ} (j : FineCell J k) (σ : Equiv.Perm (Fin k)) :
    sortedCell (j ∘ σ) = sortedCell j :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

theorem fineCellOf_mono {J k : ℕ} {u : Fin k → ℝ} (hu : Monotone u) :
    Monotone (fineCellOf J u) := by
  intro i j hij
  exact min_le_min (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (hu hij) (Nat.cast_nonneg J))) le_rfl

theorem fineCellOf_perm {J k : ℕ} (u : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    fineCellOf J (u ∘ σ) = fineCellOf J u ∘ σ := rfl

theorem fineBand_unique {J : ℕ} (hJ : 0 < J) {a b : Fin (J + 1)} {v : ℝ}
    (ha : v ∈ Set.Ico (fineLo J a) (fineHi J a))
    (hb : v ∈ Set.Ico (fineLo J b) (fineHi J b)) : a = b := by
  have h {c d : Fin (J + 1)} (hcd : c < d) : fineHi J c ≤ fineLo J d := by
    have hc : c.val + 1 ≤ d.val := hcd
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg J)
  rcases lt_trichotomy a b with hab | he | hba
  · exact ((ha.2.trans_le ((h hab).trans hb.1)).false).elim
  · exact he
  · exact ((hb.2.trans_le ((h hba).trans ha.1)).false).elim

theorem fineCell_eq_of_mem {J k : ℕ} (hJ : 0 < J) {u : Fin k → ℝ} {j : FineCell J k}
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (h : ∀ i, u i ∈ Set.Ico (fineLo J (j i)) (fineHi J (j i))) : fineCellOf J u = j := by
  funext i
  exact fineBand_unique hJ (fineCellOf_bounds hJ u i (hu i)) (h i)

end

end Goldbach.DS6
