import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High135_0
def row : Array (ℕ×ℕ) := #[(1,412356927495),(1,413490056591),(1,414618113901),(1,415757456585),(1,416891699671),(1,418037290017),(1,419177752800),(1,420329625065),(1,421476341651),(1,422634530284),(1,423787534966),(1,424952074602),(1,426111401861),(1,427282327328),(1,428448011835),(1,429625358148),(1,430797434763),(1,431981237132),(1,433159740906),(0,664372090366),(0,666184242002),(0,668001336490),(0,669840439246),(0,671667506435),(0,673516702678),(0,675353797301)]
def nums : Array ℕ := #[3175642715225096839560100351606160043029444020798707974820876195408753014574,7534193463958932754757545150534659005457967937539049,265925950614150417519125445535516356722850102306902390118034302302727939312878471328411896507487316738723]
def t (j : Fin 26) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 26) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 26, cmp (U j) row[j.val]!.2
      (t j*(133:ℚ)*((certified135_0.layers[j.val]!).hs direction).c)
      certified135_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 26, 0<t j ∧ 0≤certified135_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 131 =
      List.ofFn (fun i : Fin 135 => t j * GBLinnikShortDirection.wfQ 135 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 26, 0<t k ∧ 0≤certified135_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 131⟩

private theorem choice : ∀ j : Fin 26, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=135) (j : Fin 26) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified135_0.layers[j.val]!) direction)).toReal ≤
      (certified135_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 3175642715225096839560100351606160043029444020798707974820876195408753014574 by simp only [U,h]; decide]
    exact highMoment_0_135
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 7534193463958932754757545150534659005457967937539049 by simp only [U,h]; decide]
    exact highMoment_1_135
end High135_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High135_0.probability
