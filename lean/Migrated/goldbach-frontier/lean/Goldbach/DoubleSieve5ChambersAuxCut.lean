import Goldbach.DoubleSieve5ChambersAuxOrder

/-! A split at a crossing edge, including points of the shared face. -/

namespace Goldbach.DS5Chambers

open Finset Set
open scoped Classical

noncomputable section

def simplexHull {k d : ℕ} (v : Fin k → Fin d → ℝ) : Set (Fin d → ℝ) :=
  {u | ∃ w : Fin k → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    ∀ l, u l = ∑ j, w j * v j l}

def edgePoint {k d : ℕ} (v : Fin k → Fin d → ℝ) (i j : Fin k) (t : ℝ) : Fin d → ℝ :=
  fun l => (1 - t) * v i l + t * v j l

private theorem sum_update_sub {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    (f : ι → A) (i : ι) (a : A) :
    (∑ j, Function.update f i a j) = (∑ j, f j) - f i + a := by
  rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, ← sum_erase_add _ f (mem_univ i)]
  abel

private theorem mem_edge_left {k d : ℕ} {v : Fin k → Fin d → ℝ}
    {i j : Fin k} (hij : i ≠ j) {t : ℝ} (ht : 0 < t)
    {u : Fin d → ℝ} {w : Fin k → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    (hu : ∀ l, u l = ∑ a, w a * v a l)
    (hc : (1 - t) * w j ≤ t * w i) :
    u ∈ simplexHull (Function.update v j (edgePoint v i j t)) := by
  let δ := w j / t
  let a := w i - (1 - t) * δ
  let w' := Function.update (Function.update w i a) j δ
  have hδ : t * δ = w j := by dsimp [δ]; field_simp
  have hδ0 : 0 ≤ δ := div_nonneg (hw j) ht.le
  have ha : 0 ≤ a := by
    dsimp only [a]
    apply sub_nonneg.mpr
    apply (mul_le_mul_iff_left₀ ht).mp
    calc
      ((1 - t) * δ) * t = (1 - t) * (t * δ) := by ring
      _ ≤ w i * t := by rw [hδ, mul_comm (w i)]; exact hc
  refine ⟨w', ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = j
    · subst l
      simpa [w'] using hδ0
    · by_cases hl' : l = i
      · subst l
        simpa [w', Function.update_of_ne hl] using ha
      · simpa [w', Function.update_of_ne hl, Function.update_of_ne hl'] using hw l
  · rw [show (∑ l, w' l) = _ from sum_update_sub _ _ _]
    rw [sum_update_sub, Function.update_of_ne hij.symm, hsum]
    dsimp [a]
    linarith
  · intro l
    rw [hu]
    have he (p : Fin k) :
        w' p * Function.update v j (edgePoint v i j t) p l =
          Function.update (Function.update (fun p => w p * v p l) i (a * v i l)) j
            (δ * edgePoint v i j t l) p := by
      by_cases h : p = j
      · subst p
        simp [w']
      · by_cases h' : p = i
        · subst p
          simp [w', Function.update_of_ne h]
        · simp [w', Function.update_of_ne h, Function.update_of_ne h']
    simp_rw [he, sum_update_sub, Function.update_of_ne hij.symm]
    dsimp [edgePoint, a]
    linear_combination -v j l * hδ

/-- Replacing either endpoint by the same interior edge point covers the
parent simplex. The proof uses nonnegative barycentric weights, so it also
applies on the shared face. -/
theorem simplexHull_split_cover {k d : ℕ} (v : Fin k → Fin d → ℝ)
    {i j : Fin k} (hij : i ≠ j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    simplexHull v ⊆
      simplexHull (Function.update v j (edgePoint v i j t)) ∪
        simplexHull (Function.update v i (edgePoint v i j t)) := by
  intro u hu
  obtain ⟨w, hw, hsum, hue⟩ := hu
  by_cases h : (1 - t) * w j ≤ t * w i
  · exact Or.inl (mem_edge_left hij ht.1 hw hsum hue h)
  · right
    have ht' : 0 < 1 - t := sub_pos.mpr ht.2
    have he : edgePoint v j i (1 - t) = edgePoint v i j t := by
      funext l
      simp only [edgePoint]
      ring
    rw [← he]
    exact mem_edge_left hij.symm ht' hw hsum hue (by linarith)

end

end Goldbach.DS5Chambers
