import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High137_0
def row : Array (ℕ×ℕ) := #[(1,420569718245),(1,421725916337),(1,422876818820),(1,424030862151),(1,425196575355),(1,426356949369),(1,427529057274),(1,428695796701),(1,429874334386),(1,431047474143),(1,432232476880),(1,433412052078),(1,434603555331),(1,435789601272),(1,436978883967),(1,438180192882),(1,439375999572),(1,440583898454),(1,441786264928),(1,443000789927),(0,683810204852),(0,685685744430),(0,687548661818),(0,689434455154),(0,691325420803),(0,693221572951)]
def nums : Array ℕ := #[43605278600861695707575467910553806306802719282360137881791317328827198544310,45691330512054530280267950891214139754115208979520909,9920801438054638037908511776572854476356580624718756063400656471606614295429623513145849328511061946583616]
def t (j : Fin 26) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 26) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 26, cmp (U j) row[j.val]!.2
      (t j*(135:ℚ)*((certified137_0.layers[j.val]!).hs direction).c)
      certified137_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 26, 0<t j ∧ 0≤certified137_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 133 =
      List.ofFn (fun i : Fin 137 => t j * GBLinnikShortDirection.wfQ 137 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 26, 0<t k ∧ 0≤certified137_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 133⟩

private theorem choice : ∀ j : Fin 26, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=137) (j : Fin 26) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified137_0.layers[j.val]!) direction)).toReal ≤
      (certified137_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 43605278600861695707575467910553806306802719282360137881791317328827198544310 by simp only [U,h]; decide]
    exact highMoment_0_137
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 45691330512054530280267950891214139754115208979520909 by simp only [U,h]; decide]
    exact highMoment_1_137
end High137_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High137_0.probability
