import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High94_1
def row : Array (ℕ×ℕ) := #[(0,371498221431),(0,372513593487),(0,373531740740),(0,374552670773),(0,375583004917),(0,376609541428),(0,377638883650),(0,378671039250),(0,379712702364),(0,380750526087),(0,381791186371),(0,382841432507),(0,383887807618),(0,384937042662),(0,385989145455),(0,387050939502),(0,388108819959),(2,557931093964),(2,559462253618),(2,560997615314),(2,562524656692),(2,564068422702),(2,565616425350),(2,567168676263)]
def nums : Array ℕ := #[15095530144597084377410187637989338309522710346474701,675613963254390932233904177394868337,1596725202605384567586010270679060907932454215511984940470900019915041939]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(92:ℚ)*((certified94_1.layers[j.val]!).hs direction).c)
      certified94_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified94_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 90 =
      List.ofFn (fun i : Fin 94 => t j * GBLinnikShortDirection.wfQ 94 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified94_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 90⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=94) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified94_1.layers[j.val]!) direction)).toReal ≤
      (certified94_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 15095530144597084377410187637989338309522710346474701 by simp only [U,h]; decide]
    exact highMoment_0_94
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 1596725202605384567586010270679060907932454215511984940470900019915041939 by simp only [U,h]; decide]
    exact highMoment_2_94
end High94_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High94_1.probability
