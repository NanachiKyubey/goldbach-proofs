import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High127_0
def row : Array (ℕ×ℕ) := #[(1,382110276349),(1,383161029063),(1,384207542291),(1,385256913821),(1,386316319372),(1,387371450525),(1,388429463518),(1,389497593161),(1,390561413207),(1,391628138824),(1,392705064401),(1,393777644892),(1,394860481326),(1,395938948826),(1,397020361903),(0,593585590299),(0,595206828173),(0,596832494073),(0,598476918949),(0,600111516325),(0,601750578214),(0,603408553659),(0,605056620622),(0,606709188887),(0,608366270750)]
def nums : Array ℕ := #[89331040239474749899615467080219413246878256031596779076510417147016040,5569915740924788687422222813977332505087013860212,137283843627493834214480186289507267492155727427117875284209270924743009272931827192192645224678143]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(125:ℚ)*((certified127_0.layers[j.val]!).hs direction).c)
      certified127_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified127_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 123 =
      List.ofFn (fun i : Fin 127 => t j * GBLinnikShortDirection.wfQ 127 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified127_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 123⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=127) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified127_0.layers[j.val]!) direction)).toReal ≤
      (certified127_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 89331040239474749899615467080219413246878256031596779076510417147016040 by simp only [U,h]; decide]
    exact highMoment_0_127
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 5569915740924788687422222813977332505087013860212 by simp only [U,h]; decide]
    exact highMoment_1_127
end High127_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High127_0.probability
