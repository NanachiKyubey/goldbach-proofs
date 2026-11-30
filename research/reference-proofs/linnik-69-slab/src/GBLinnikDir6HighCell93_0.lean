import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High93_0
def row : Array (ℕ×ℕ) := #[(0,366089752862),(0,367092239708),(0,368097471728),(0,369105456439),(0,370116201378),(0,371129714105),(0,372146002198),(0,373165073257),(0,374186934903),(0,375211594778),(0,376239060544),(0,377269339885),(0,378302440505),(0,379338370131),(0,380377136509),(0,381418747406),(0,382463210613),(2,547675089875),(2,549173847324),(2,550676706244),(2,552183677860),(2,553694773427),(2,555210004229),(2,556729381584)]
def nums : Array ℕ := #[4073764926918540694536094563522386667915588762032086,274346993193250091770750151399109914,261421893413002709694321352981597427346741577288079983066554430397218978]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(91:ℚ)*((certified93_0.layers[j.val]!).hs direction).c)
      certified93_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified93_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 89 =
      List.ofFn (fun i : Fin 93 => t j * GBLinnikShortDirection.wfQ 93 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified93_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 89⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=93) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified93_0.layers[j.val]!) direction)).toReal ≤
      (certified93_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 4073764926918540694536094563522386667915588762032086 by simp only [U,h]; decide]
    exact highMoment_0_93
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 261421893413002709694321352981597427346741577288079983066554430397218978 by simp only [U,h]; decide]
    exact highMoment_2_93
end High93_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High93_0.probability
