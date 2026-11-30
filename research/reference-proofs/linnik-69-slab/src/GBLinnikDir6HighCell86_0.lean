import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High86_0
def row : Array (ℕ×ℕ) := #[(0,334027223950),(0,334941463165),(0,335858204672),(0,336777455318),(0,337699221972),(0,338623511520),(0,339550330867),(0,340485161256),(0,341417075975),(0,342351541364),(0,343288564403),(0,344228152093),(0,345170311454),(2,480942814126),(2,482265493953),(2,483581973419),(2,484911911412),(2,486235615019),(2,487562932048),(2,488903818398),(2,490238419040),(2,491586663464),(2,492928587686),(2,494274175069)]
def nums : Array ℕ := #[424650085450495609832528162196090972410585370760,499472506993797220859442612055857,824384060354943672922391087172156268645719943311117664164441319068]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(84:ℚ)*((certified86_0.layers[j.val]!).hs direction).c)
      certified86_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified86_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 82 =
      List.ofFn (fun i : Fin 86 => t j * GBLinnikShortDirection.wfQ 86 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified86_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 82⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=86) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified86_0.layers[j.val]!) direction)).toReal ≤
      (certified86_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 424650085450495609832528162196090972410585370760 by simp only [U,h]; decide]
    exact highMoment_0_86
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 824384060354943672922391087172156268645719943311117664164441319068 by simp only [U,h]; decide]
    exact highMoment_2_86
end High86_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High86_0.probability
