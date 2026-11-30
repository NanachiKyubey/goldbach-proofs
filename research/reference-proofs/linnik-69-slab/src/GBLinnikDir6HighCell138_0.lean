import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High138_0
def row : Array (ℕ×ℕ) := #[(1,424734067049),(1,425901776670),(1,427064075200),(1,428238190648),(1,429406865320),(1,430587421736),(1,431762507530),(1,432949540248),(1,434131072332),(1,435315828853),(1,436512630619),(1,437703886483),(1,438907253669),(1,440105044530),(1,441315013154),(1,442519374861),(1,443735981137),(1,444946949738),(1,446161223107),(1,447387841816),(1,448608776452),(0,694683996581),(0,696585360621),(0,698491928733),(0,700403715160),(0,702320734184)]
def nums : Array ℕ := #[161581932039520896993124057453019825474954134638932000406197504847729835386295,112520673659886787030604496941987372933862491314347181,60595430452992102264648166387532027469848791730439547824135024887671232389599730642382927213436604825705873]
def t (j : Fin 26) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 26) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 26, cmp (U j) row[j.val]!.2
      (t j*(136:ℚ)*((certified138_0.layers[j.val]!).hs direction).c)
      certified138_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 26, 0<t j ∧ 0≤certified138_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 134 =
      List.ofFn (fun i : Fin 138 => t j * GBLinnikShortDirection.wfQ 138 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 26, 0<t k ∧ 0≤certified138_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 134⟩

private theorem choice : ∀ j : Fin 26, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=138) (j : Fin 26) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified138_0.layers[j.val]!) direction)).toReal ≤
      (certified138_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 161581932039520896993124057453019825474954134638932000406197504847729835386295 by simp only [U,h]; decide]
    exact highMoment_0_138
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 112520673659886787030604496941987372933862491314347181 by simp only [U,h]; decide]
    exact highMoment_1_138
end High138_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High138_0.probability
