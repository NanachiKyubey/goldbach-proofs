import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High128_0
def row : Array (ℕ×ℕ) := #[(1,385898050706),(1,386960482964),(1,388018583022),(1,389079576335),(1,390143470816),(1,391210274397),(1,392287331963),(1,393359997692),(1,394435596505),(1,395514136423),(1,396595625487),(1,397687509691),(1,398774941601),(1,399865346971),(1,400958733932),(0,601392478673),(0,603033654111),(0,604679308251),(0,606344076450),(0,607998764596),(0,609657968318),(0,611336443478),(0,613004755589),(0,614692444930),(0,616369915431)]
def nums : Array ℕ := #[331021342555237460700763702362422523431952306178641697829072016118409089,13716621022223688422177785803237476294035429307599,838516900923210298729199441892613994879696047287536074825247799720048976721000096152089198256247329]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(126:ℚ)*((certified128_0.layers[j.val]!).hs direction).c)
      certified128_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified128_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 124 =
      List.ofFn (fun i : Fin 128 => t j * GBLinnikShortDirection.wfQ 128 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified128_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 124⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=128) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified128_0.layers[j.val]!) direction)).toReal ≤
      (certified128_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 331021342555237460700763702362422523431952306178641697829072016118409089 by simp only [U,h]; decide]
    exact highMoment_0_128
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 13716621022223688422177785803237476294035429307599 by simp only [U,h]; decide]
    exact highMoment_1_128
end High128_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High128_0.probability
