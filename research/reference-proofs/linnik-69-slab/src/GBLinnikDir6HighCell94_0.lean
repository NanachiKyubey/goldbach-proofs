import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High94_0
def row : Array (ℕ×ℕ) := #[(0,370916452651),(0,371930234628),(0,372946787454),(0,373966118705),(0,374994839339),(0,376019768286),(0,377047498550),(0,378084695565),(0,379118069650),(0,380154268134),(0,381193298737),(0,382241900181),(0,383286636661),(0,384334228595),(0,385391470231),(0,386444815058),(0,387501038867),(0,388560149527),(2,558590347462),(2,560110836231),(2,561647977867),(2,563189337961),(2,564734928090),(2,566272142473)]
def nums : Array ℕ := #[15095530144597084377410187637989338309522710346474701,675613963254390932233904177394868337,1596725202605384567586010270679060907932454215511984940470900019915041939]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(92:ℚ)*((certified94_0.layers[j.val]!).hs direction).c)
      certified94_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified94_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 90 =
      List.ofFn (fun i : Fin 94 => t j * GBLinnikShortDirection.wfQ 94 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified94_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 90⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=94) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified94_0.layers[j.val]!) direction)).toReal ≤
      (certified94_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 15095530144597084377410187637989338309522710346474701 by simp only [U,h]; decide]
    exact highMoment_0_94
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 1596725202605384567586010270679060907932454215511984940470900019915041939 by simp only [U,h]; decide]
    exact highMoment_2_94
end High94_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High94_0.probability
