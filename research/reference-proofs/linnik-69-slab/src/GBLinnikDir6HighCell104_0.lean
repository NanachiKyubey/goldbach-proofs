import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High104_0
def row : Array (ℕ×ℕ) := #[(1,304440444319),(1,305275893318),(1,306109000248),(1,306949028117),(1,307791361201),(0,427597570955),(0,428767914088),(0,429941460474),(0,431118218880),(0,432298198097),(0,433481406941),(0,434667854251),(0,435857548891),(0,437050499750),(0,438246715739),(0,439446205795),(0,440648978879),(0,441855043978),(0,443073060325),(0,444285760183),(0,445501779225),(0,446721126536),(0,447943811224),(0,449169842425),(2,671413957840)]
def nums : Array ℕ := #[7368441235064692973455613270224979319694659686531020434986,5542211698272530287885528648421822236015,115377570248230112336532914760466654858891532984940134173184568107892821402663963]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(102:ℚ)*((certified104_0.layers[j.val]!).hs direction).c)
      certified104_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified104_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 100 =
      List.ofFn (fun i : Fin 104 => t j * GBLinnikShortDirection.wfQ 104 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified104_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 100⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=104) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified104_0.layers[j.val]!) direction)).toReal ≤
      (certified104_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 7368441235064692973455613270224979319694659686531020434986 by simp only [U,h]; decide]
    exact highMoment_0_104
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 5542211698272530287885528648421822236015 by simp only [U,h]; decide]
    exact highMoment_1_104
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 115377570248230112336532914760466654858891532984940134173184568107892821402663963 by simp only [U,h]; decide]
    exact highMoment_2_104
end High104_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High104_0.probability
