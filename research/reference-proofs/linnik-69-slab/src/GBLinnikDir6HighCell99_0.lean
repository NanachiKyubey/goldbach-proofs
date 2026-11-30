import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High99_0
def row : Array (ℕ×ℕ) := #[(1,290538019498),(1,291333933462),(0,398326505140),(0,399415127314),(0,400506724681),(0,401601305372),(0,402706354280),(0,403806946536),(0,404910546699),(0,406024701339),(0,407134362602),(0,408247056558),(0,409362791495),(0,410489196963),(0,411611059646),(0,412735988368),(0,413871675547),(0,415002782509),(0,416136980774),(0,417274278792),(0,418422453562),(2,613361815080),(2,615050011754),(2,616728366495)]
def nums : Array ℕ := #[10546572101473131706357709993392989188132274818943293505,61191455775305299196278435827656884491,13572937005090676495646182181552926042952045947288555074353978960580168592064]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(97:ℚ)*((certified99_0.layers[j.val]!).hs direction).c)
      certified99_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified99_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 95 =
      List.ofFn (fun i : Fin 99 => t j * GBLinnikShortDirection.wfQ 99 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified99_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 95⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=99) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified99_0.layers[j.val]!) direction)).toReal ≤
      (certified99_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 10546572101473131706357709993392989188132274818943293505 by simp only [U,h]; decide]
    exact highMoment_0_99
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 61191455775305299196278435827656884491 by simp only [U,h]; decide]
    exact highMoment_1_99
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 13572937005090676495646182181552926042952045947288555074353978960580168592064 by simp only [U,h]; decide]
    exact highMoment_2_99
end High99_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High99_0.probability
