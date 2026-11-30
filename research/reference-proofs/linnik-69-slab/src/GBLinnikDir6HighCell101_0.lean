import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High101_0
def row : Array (ℕ×ℕ) := #[(1,296344065448),(1,297155179031),(1,297972891460),(0,410011768017),(0,411132089813),(0,412255472790),(0,413389758654),(0,414519310517),(0,415651948784),(0,416795579762),(0,417934437738),(0,419076407545),(0,420229460630),(0,421377701389),(0,422529079617),(0,423683603886),(0,424849333281),(0,426010197443),(0,427174233567),(0,428349567132),(0,429519995382),(0,430693621726),(2,636307081739),(2,638048696901)]
def nums : Array ℕ := #[144816120257446473968699532379576144710022936662526307354,371097229843583650336004590853947748714,506351876899438352424193381745124329174025617398391905511486305029457310851584]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(99:ℚ)*((certified101_0.layers[j.val]!).hs direction).c)
      certified101_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified101_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 97 =
      List.ofFn (fun i : Fin 101 => t j * GBLinnikShortDirection.wfQ 101 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified101_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 97⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=101) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified101_0.layers[j.val]!) direction)).toReal ≤
      (certified101_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 144816120257446473968699532379576144710022936662526307354 by simp only [U,h]; decide]
    exact highMoment_0_101
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 371097229843583650336004590853947748714 by simp only [U,h]; decide]
    exact highMoment_1_101
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 506351876899438352424193381745124329174025617398391905511486305029457310851584 by simp only [U,h]; decide]
    exact highMoment_2_101
end High101_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High101_0.probability
