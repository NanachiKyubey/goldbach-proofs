import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High134_0
def row : Array (ℕ×ℕ) := #[(1,408307688938),(1,409429265576),(1,410553923063),(1,411673603553),(1,412804425991),(1,413930244150),(1,415067265333),(1,416199254806),(1,417342508714),(1,418480703329),(1,419630224127),(1,420782902534),(1,421930479940),(1,423089476898),(1,424243344894),(1,425408695040),(1,426568888109),(1,427740626267),(1,428907179080),(0,655757933633),(0,657549735632),(0,659346433575),(0,661148040840),(0,662954570842),(0,664782832972),(0,666599294730)]
def nums : Array ℕ := #[856994305797325627687149977423750130048794254788200164839528089102035243269,3059414001925830348410228233696065161173506373739407,43537932716127790372377039950653000130859604156251929932535042682407145912400444544025225266515685670912]
def t (j : Fin 26) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 26) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 26, cmp (U j) row[j.val]!.2
      (t j*(132:ℚ)*((certified134_0.layers[j.val]!).hs direction).c)
      certified134_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 26, 0<t j ∧ 0≤certified134_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 130 =
      List.ofFn (fun i : Fin 134 => t j * GBLinnikShortDirection.wfQ 134 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 26, 0<t k ∧ 0≤certified134_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 130⟩

private theorem choice : ∀ j : Fin 26, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=134) (j : Fin 26) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified134_0.layers[j.val]!) direction)).toReal ≤
      (certified134_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 856994305797325627687149977423750130048794254788200164839528089102035243269 by simp only [U,h]; decide]
    exact highMoment_0_134
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 3059414001925830348410228233696065161173506373739407 by simp only [U,h]; decide]
    exact highMoment_1_134
end High134_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High134_0.probability
