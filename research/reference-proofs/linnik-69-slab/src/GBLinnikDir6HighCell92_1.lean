import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High92_1
def row : Array (ℕ×ℕ) := #[(0,361896052183),(0,362888652709),(0,363883975718),(0,364875743069),(0,365876516226),(0,366880034281),(0,367886304764),(0,368888980479),(0,369900761056),(0,370915316721),(0,371932655088),(0,372946359149),(0,373969268214),(0,374994982891),(0,376017033340),(0,377048364582),(2,537817019099),(2,539296113289),(2,540767488086),(2,542254696600),(2,543734143372),(2,545217626554),(2,546717073755),(2,548208695340)]
def nums : Array ℕ := #[1099369358925558342619912163476547690877660763907286,111404260787840612731349900078301624,42800999333852299042378115065807046262925838551493667310641734232309760]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(90:ℚ)*((certified92_1.layers[j.val]!).hs direction).c)
      certified92_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified92_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 88 =
      List.ofFn (fun i : Fin 92 => t j * GBLinnikShortDirection.wfQ 92 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified92_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 88⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=92) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified92_1.layers[j.val]!) direction)).toReal ≤
      (certified92_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 1099369358925558342619912163476547690877660763907286 by simp only [U,h]; decide]
    exact highMoment_0_92
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 42800999333852299042378115065807046262925838551493667310641734232309760 by simp only [U,h]; decide]
    exact highMoment_2_92
end High92_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High92_1.probability
