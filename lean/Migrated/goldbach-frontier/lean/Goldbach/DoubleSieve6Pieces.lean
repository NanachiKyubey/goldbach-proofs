import Goldbach.DoubleSieve6PiecesAssembly
import Goldbach.DoubleSieve6PiecesFrozenIdentity
import Goldbach.DoubleSieve6PiecesRampBranch
import Goldbach.DoubleSieve6PiecesSplits

/-! Admissibility of the exact DS6 columns on every sharp support at one
record selected from the grid version of Theorem 1B. -/

namespace Goldbach.DS6.Pieces

noncomputable section

theorem choose_sharp_admissible (hgrid : DS5Plan.typeI2Grid) (H : DirichletLZerosOnLine)
    {t : ℚ} {a : ℝ} (ht : 1 / 8 < (t : ℝ)) (ha : (t : ℝ) < a) (ha' : a < 1 / 6) :
    ∃ p : RangeParams, p.t = (t : ℝ) ∧ p.a = a ∧
      ∀ (g : Grid) (D : Table) (I : ℕ → ℝ × ℝ),
        g.Valid t → D.Valid → SharpSupport I → Admissible (sharpWeight g D p.t I) p := by
  obtain ⟨p, δ, C, hpt, hpa, hδ, hC, hr, _, hsave, hgrid'⟩ := choose_record hgrid H ht ha ha'
  have hrp : 64 * p.r ≤ p.a - p.t := by rwa [hpa, hpt]
  have hgrid'' : GridSaving p ((p.a - p.t) / 8) δ C := by rwa [hpa, hpt]
  refine ⟨p, hpt, hpa, fun g D I hV hD hI => ?_⟩
  obtain ⟨β, hβ, _⟩ := movingWalls_lt_one g
  obtain ⟨ξ, hξ, _, _, hbudget⟩ := choose_mesh p hδ hsave hβ
  obtain ⟨M⟩ := choose_output_mesh I hξ hI
  have href := M.freezingReference hξ (fun X hX => ⟨(hI X hX).1, (hI X hX).2.2⟩)
  apply admissible_of_frozen g hV D hD p hpt.symm hrp I hI M.reference hξ href
  obtain ⟨d, B, hd, hB, X₁, hX₁, hthin⟩ :=
    frozenFourier_thin hI M g hV D hD p hpt.symm hrp hC hbudget hgrid''
  obtain ⟨X₂, _, heq⟩ := frozenFourier_eq M hI g D p
  refine ⟨d, B, hd, hB, max X₁ X₂, by omega, fun X hX A hA => ?_⟩
  rw [funext (heq X (by omega))]
  exact hthin X (by omega) A hA

/-- The same record handles both slots and every table at the chosen
cutoff. The whole-factor window is supplied at that record. -/
theorem choose_ramp_branches (hgrid : DS5Plan.typeI2Grid) (H : DirichletLZerosOnLine)
    {t : ℚ} {a : ℝ} (ht : 1 / 8 < (t : ℝ)) (ha : (t : ℝ) < a) (ha' : a < 1 / 6) :
    ∃ p : RangeParams, p.t = (t : ℝ) ∧ p.a = a ∧
      ∀ (b : Branch) (g : Grid) (D : Table), g.Valid t → D.Valid →
        b.decomposed = rampWeight g D p.t b.slot →
        WholeOK (b.wholeTransform p.primeSide) b.stepTransform p → branchBound b p.primeSide a := by
  obtain ⟨p, hpt, hpa, hsharp⟩ := choose_sharp_admissible hgrid H ht ha ha'
  refine ⟨p, hpt, hpa, fun b g D hg hD hweight hWhole => ?_⟩
  rw [← hpa]
  exact branchBound_of_sharp b p g D hweight hWhole (fun I hI => hsharp g D I hg hD hI)

def constantTable : Table := ⟨1, [(.constant, 1)]⟩

theorem constantTable_valid : constantTable.Valid := by norm_num [Table.Valid, constantTable]

theorem constantTable_score (g : Grid) (s : RoughType) : constantTable.score g s = 1 := by
  cases s <;> simp [constantTable, Table.score, Table.coeff]

end

end Goldbach.DS6.Pieces
