import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High131_0
def row : Array (ℕ×ℕ) := #[(1,397493637698),(1,398583556877),(1,399668811485),(1,400764694944),(1,401863583293),(1,402965484771),(1,404070407639),(1,405170601725),(1,406281570977),(1,407395586484),(1,408512656598),(1,409632789695),(1,410748128913),(1,411874391627),(1,413003742530),(1,414136190090),(1,415271742797),(0,628848158805),(0,630558466387),(0,632289037486),(0,634024358146),(0,635764441403),(0,637493559520),(0,639243164019),(0,640997570317)]
def nums : Array ℕ := #[16842901087712317731887010156727631838702663614863266644767729031943976638,204853168677238072864034468008088681836175352485163,191068664216817113391644437828292989956378444639038425658205141268409610768423239859713470265756660558]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(129:ℚ)*((certified131_0.layers[j.val]!).hs direction).c)
      certified131_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified131_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 127 =
      List.ofFn (fun i : Fin 131 => t j * GBLinnikShortDirection.wfQ 131 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified131_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 127⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=131) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified131_0.layers[j.val]!) direction)).toReal ≤
      (certified131_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 16842901087712317731887010156727631838702663614863266644767729031943976638 by simp only [U,h]; decide]
    exact highMoment_0_131
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 204853168677238072864034468008088681836175352485163 by simp only [U,h]; decide]
    exact highMoment_1_131
end High131_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High131_0.probability
