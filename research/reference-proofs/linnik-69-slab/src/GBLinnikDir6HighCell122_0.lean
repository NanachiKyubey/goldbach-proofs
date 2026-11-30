import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High122_0
def row : Array (ℕ×ℕ) := #[(1,363712123776),(1,364704704905),(1,365706508908),(1,366704532774),(1,367711830085),(1,368715326531),(1,369728147273),(1,370737146309),(1,371755520769),(1,372770052567),(1,373794011198),(1,374820782532),(1,375843679520),(0,553023414911),(0,554537051096),(0,556054830134),(0,557576763363),(0,559102862155),(0,560633137909),(0,562167602059),(0,563706266067),(0,565249141431),(0,566796239675),(0,568347572358),(0,569903151069)]
def nums : Array ℕ := #[127859970382822868561922065168710025508976377662261745222483404928195,61497300171421430719144556575193001052971374558,16149486694186608841415419365165324404864431388469918058922842954442783676983230814283477803927]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(120:ℚ)*((certified122_0.layers[j.val]!).hs direction).c)
      certified122_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified122_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 118 =
      List.ofFn (fun i : Fin 122 => t j * GBLinnikShortDirection.wfQ 122 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified122_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 118⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=122) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified122_0.layers[j.val]!) direction)).toReal ≤
      (certified122_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 127859970382822868561922065168710025508976377662261745222483404928195 by simp only [U,h]; decide]
    exact highMoment_0_122
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 61497300171421430719144556575193001052971374558 by simp only [U,h]; decide]
    exact highMoment_1_122
end High122_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High122_0.probability
