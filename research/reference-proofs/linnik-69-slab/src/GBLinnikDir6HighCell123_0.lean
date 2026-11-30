import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High123_0
def row : Array (ℕ×ℕ) := #[(1,367316757999),(1,368327541251),(1,369334472326),(1,370344156142),(1,371356600223),(1,372378500324),(1,373396505881),(1,374417294453),(1,375440873650),(1,376474012866),(1,377503214704),(1,378535230166),(1,379570066945),(0,560299292715),(0,561832628047),(0,563370159560),(0,564911898737),(0,566457857094),(0,568008046177),(0,569562477563),(0,571121162862),(0,572684113716),(0,574251341797),(0,575822858812),(0,577398676497)]
def nums : Array ℕ := #[473792429620481455941329029402454844628293245392038780904817530031715,151444867731067214518442178666088725515922495316,98639459410230215366925652021096149024365575887654304514571507963016410073361700456491206796792]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(121:ℚ)*((certified123_0.layers[j.val]!).hs direction).c)
      certified123_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified123_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 119 =
      List.ofFn (fun i : Fin 123 => t j * GBLinnikShortDirection.wfQ 123 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified123_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 119⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=123) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified123_0.layers[j.val]!) direction)).toReal ≤
      (certified123_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 473792429620481455941329029402454844628293245392038780904817530031715 by simp only [U,h]; decide]
    exact highMoment_0_123
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 151444867731067214518442178666088725515922495316 by simp only [U,h]; decide]
    exact highMoment_1_123
end High123_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High123_0.probability
