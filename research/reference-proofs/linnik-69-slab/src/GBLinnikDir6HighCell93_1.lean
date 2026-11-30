import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High93_1
def row : Array (ℕ×ℕ) := #[(0,366664091505),(0,367668151099),(0,368674960174),(0,369684526258),(0,370696856901),(0,371711959673),(0,372729842166),(0,373750511991),(0,374773976782),(0,375800244191),(0,376829321893),(0,377861217584),(0,378895938981),(0,379933493821),(0,380973889864),(0,382017134889),(0,383063236698),(2,548532748154),(2,550033852654),(2,551539065049),(2,553048396580),(2,554561858519),(2,556079462171),(2,557613508012)]
def nums : Array ℕ := #[4073764926918540694536094563522386667915588762032086,274346993193250091770750151399109914,261421893413002709694321352981597427346741577288079983066554430397218978]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(91:ℚ)*((certified93_1.layers[j.val]!).hs direction).c)
      certified93_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified93_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 89 =
      List.ofFn (fun i : Fin 93 => t j * GBLinnikShortDirection.wfQ 93 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified93_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 89⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=93) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified93_1.layers[j.val]!) direction)).toReal ≤
      (certified93_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 4073764926918540694536094563522386667915588762032086 by simp only [U,h]; decide]
    exact highMoment_0_93
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 261421893413002709694321352981597427346741577288079983066554430397218978 by simp only [U,h]; decide]
    exact highMoment_2_93
end High93_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High93_1.probability
