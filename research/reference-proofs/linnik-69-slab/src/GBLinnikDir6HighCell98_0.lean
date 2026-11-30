import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High98_0
def row : Array (ℕ×ℕ) := #[(1,287672285879),(1,288460434949),(0,393146055762),(0,394216671570),(0,395297466406),(0,396381224376),(0,397467953607),(0,398557662242),(0,399643014944),(0,400738686786),(0,401837362550),(0,402939050473),(0,404043758812),(0,405144051259),(0,406254804886),(0,407368603786),(0,408485456305),(0,409605370818),(0,410720808653),(0,411846851666),(2,601383711562),(2,603021852670),(2,604678514609),(2,606339727842)]
def nums : Array ℕ := #[2846155467603756603049705737515586823698575769586113725,24848051522552106959416565158906614252,2222208363808141000902686328247018476284566517864701129730693506899837675974]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(96:ℚ)*((certified98_0.layers[j.val]!).hs direction).c)
      certified98_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified98_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 94 =
      List.ofFn (fun i : Fin 98 => t j * GBLinnikShortDirection.wfQ 98 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified98_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 94⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=98) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified98_0.layers[j.val]!) direction)).toReal ≤
      (certified98_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 2846155467603756603049705737515586823698575769586113725 by simp only [U,h]; decide]
    exact highMoment_0_98
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 24848051522552106959416565158906614252 by simp only [U,h]; decide]
    exact highMoment_1_98
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 2222208363808141000902686328247018476284566517864701129730693506899837675974 by simp only [U,h]; decide]
    exact highMoment_2_98
end High98_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High98_0.probability
