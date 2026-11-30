import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High96_0
def row : Array (ℕ×ℕ) := #[(1,282033795156),(0,381933421128),(0,382979367003),(0,384028177259),(0,385079859740),(0,386134422312),(0,387191872863),(0,388252219300),(0,389315469555),(0,390381631579),(0,391450713348),(0,392522722856),(0,393597668122),(0,394675557185),(0,395756398108),(0,396840198973),(0,397926967887),(0,399016712978),(0,400109442396),(2,579690482935),(2,581276290001),(2,582866435215),(2,584460930447),(2,586059787596)]
def nums : Array ℕ := #[207278078419011158100909764380229447389704954163584793,4097278304674640880162132611762780793,59567194569891333847727839334629274960846327129838104850539390123752139861]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(94:ℚ)*((certified96_0.layers[j.val]!).hs direction).c)
      certified96_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified96_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 92 =
      List.ofFn (fun i : Fin 96 => t j * GBLinnikShortDirection.wfQ 96 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified96_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 92⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=96) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified96_0.layers[j.val]!) direction)).toReal ≤
      (certified96_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 207278078419011158100909764380229447389704954163584793 by simp only [U,h]; decide]
    exact highMoment_0_96
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 4097278304674640880162132611762780793 by simp only [U,h]; decide]
    exact highMoment_1_96
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 59567194569891333847727839334629274960846327129838104850539390123752139861 by simp only [U,h]; decide]
    exact highMoment_2_96
end High96_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High96_0.probability
