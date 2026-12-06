import Goldbach.DoubleSieve7GapGeometry
import Goldbach.DoubleSieve6ScoreList

/-! Use the DS6 geometry at the roughness gate and price the original quarter grid. -/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite
open private eval_score_of_walls from Goldbach.DoubleSieve7GapGeometry

theorem openType_typeIGrid {g : DS6.Grid} {t : ℚ} (hg : DS7.Grid.Valid g t)
    {x : RoughType} (hx : g.openType x) : (typeIGrid g).openType x := by
  cases x with
  | prime => trivial
  | composite k u =>
    have hrough : g.rough ∈ g.primeKnots := by
      have h := hg.first_prime
      cases hp : g.primeKnots with
      | nil => simp [hp] at h
      | cons a l => simp_all
    obtain ⟨hk, hm, hs, hr, hP, hG⟩ := hx
    refine ⟨hk, hm, hs, hr, fun i b hb => hP i b ?_, hG⟩
    simp only [typeIGrid, List.mem_cons] at hb ⊢
    exact Or.inr (hb.elim (fun h => h ▸ hrough) id)

theorem pointScore_sound {g : DS6.Grid} {t : ℚ} (hg : DS7.Grid.Valid g t)
    (hShort : g.shortLimit ∈ g.primeKnots) (D : NatTable) {k : ℕ}
    (p : Point k) (u : Fin k → ℝ) (h : Comparisons (typeIGrid g) p.below u) :
    ((evalPoint g D p).value : ℝ) / (2 * D.scale) = D.table.score g (.composite k u) := by
  rw [evalPoint_eq]
  apply eval_score_of_walls g hg.typeI_wall hg.aggregate_walls hg.side_walls
  refine ⟨fun i b hb => h.singleton i b ?_, fun s hs b hb => h.proper s hs b hb⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.mem_cons_of_mem _ hShort
  · exact List.mem_cons_of_mem _ hb

end Goldbach.DS7.Finite
