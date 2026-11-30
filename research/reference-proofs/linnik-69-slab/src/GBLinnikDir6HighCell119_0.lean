import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High119_0
def row : Array (ℕ×ℕ) := #[(1,353096027732),(1,354060110224),(1,355032990888),(1,356002362005),(1,356980579557),(1,357955268309),(1,358938852026),(1,359918887585),(1,360907866903),(1,361893278599),(1,362881380834),(0,528857309217),(0,530316069311),(0,531766944334),(0,533221788761),(0,534680613450),(0,536143429292),(0,537610247206),(0,539081078140),(0,540555933075),(0,542034823018),(0,543517759010),(0,545016957383),(0,546508052103),(0,548003226261)]
def nums : Array ℕ := #[2512893993979439508839067111437083902099803410576850999742440682827,4117755211054653474872369307955579991343071238,70873422013124815538869364578662767867159596367203355862547564033689089423287900648700251593]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(117:ℚ)*((certified119_0.layers[j.val]!).hs direction).c)
      certified119_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified119_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 115 =
      List.ofFn (fun i : Fin 119 => t j * GBLinnikShortDirection.wfQ 119 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified119_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 115⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=119) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified119_0.layers[j.val]!) direction)).toReal ≤
      (certified119_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 2512893993979439508839067111437083902099803410576850999742440682827 by simp only [U,h]; decide]
    exact highMoment_0_119
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 4117755211054653474872369307955579991343071238 by simp only [U,h]; decide]
    exact highMoment_1_119
end High119_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High119_0.probability
