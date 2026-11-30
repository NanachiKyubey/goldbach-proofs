import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High120_0
def row : Array (ℕ×ℕ) := #[(1,356598995703),(1,357574712607),(1,358553099242),(1,359534162913),(1,360524225697),(1,361510682713),(1,362499838848),(1,363491701485),(1,364486278032),(1,365483575913),(1,366483602574),(1,367486365482),(0,537288466208),(0,538758829279),(0,540233216199),(0,541711637980),(0,543194105663),(0,544680630321),(0,546171223056),(0,547665895001),(0,549164657320),(0,550667521205),(0,552174497883),(0,553698104257),(0,555213374537)]
def nums : Array ℕ := #[9311671023965632192219076888618711316623500680384180945212781332694,10140492134257739571584608543938487253946564417,432887534892575089129212640202156847426489219235141624824311304792374144267704112204165719258]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(118:ℚ)*((certified120_0.layers[j.val]!).hs direction).c)
      certified120_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified120_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 116 =
      List.ofFn (fun i : Fin 120 => t j * GBLinnikShortDirection.wfQ 120 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified120_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 116⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=120) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified120_0.layers[j.val]!) direction)).toReal ≤
      (certified120_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 9311671023965632192219076888618711316623500680384180945212781332694 by simp only [U,h]; decide]
    exact highMoment_0_120
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 10140492134257739571584608543938487253946564417 by simp only [U,h]; decide]
    exact highMoment_1_120
end High120_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High120_0.probability
