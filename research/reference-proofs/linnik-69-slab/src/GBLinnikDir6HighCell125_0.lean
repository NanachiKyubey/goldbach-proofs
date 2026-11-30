import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High125_0
def row : Array (ℕ×ℕ) := #[(1,374644230828),(1,375671664706),(1,376695038555),(1,377728096621),(1,378763987771),(1,379802719775),(1,380837347104),(1,381881765142),(1,382929047418),(1,383979201788),(1,385032236129),(1,386081109276),(1,387139907941),(1,388201610282),(0,576705704523),(0,578282831365),(0,579864271203),(0,581450035831),(0,583040137076),(0,584634586798),(0,586233396889),(0,587850418853),(0,589458023334),(0,591070024158),(0,592686433348)]
def nums : Array ℕ := #[6505717948596161457392763721643601857913778879202102070499859759608099,918441711331139598763311037966160676536225018451,3679890509603798470599221467210518462176552962197466186412080304372864474405849337566942778621952]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(123:ℚ)*((certified125_0.layers[j.val]!).hs direction).c)
      certified125_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified125_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 121 =
      List.ofFn (fun i : Fin 125 => t j * GBLinnikShortDirection.wfQ 125 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified125_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 121⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=125) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified125_0.layers[j.val]!) direction)).toReal ≤
      (certified125_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 6505717948596161457392763721643601857913778879202102070499859759608099 by simp only [U,h]; decide]
    exact highMoment_0_125
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 918441711331139598763311037966160676536225018451 by simp only [U,h]; decide]
    exact highMoment_1_125
end High125_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High125_0.probability
