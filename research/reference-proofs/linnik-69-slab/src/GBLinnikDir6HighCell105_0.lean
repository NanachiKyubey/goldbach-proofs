import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High105_0
def row : Array (ℕ×ℕ) := #[(1,307466418603),(1,308309027397),(1,309153945353),(1,310001178799),(1,310850734080),(1,311702617559),(0,434417001062),(0,435600506218),(0,436795846936),(0,437994467815),(0,439187719252),(0,440392903719),(0,441601395358),(0,442813203246),(0,444019582618),(0,445238026305),(0,446459813550),(0,447676127575),(0,448904605266),(0,450136454049),(0,451362784540),(0,452601378865),(0,453843372044),(0,455079801487),(0,456328595758)]
def nums : Array ℕ := #[27304147259413986723183713281692112059939507945221350020284,13648395056122018340568397243902153970928,704711445541938925432602846048537224958224403308459352101281073639047972091263460]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(103:ℚ)*((certified105_0.layers[j.val]!).hs direction).c)
      certified105_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified105_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 101 =
      List.ofFn (fun i : Fin 105 => t j * GBLinnikShortDirection.wfQ 105 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified105_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 101⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=105) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified105_0.layers[j.val]!) direction)).toReal ≤
      (certified105_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 27304147259413986723183713281692112059939507945221350020284 by simp only [U,h]; decide]
    exact highMoment_0_105
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 13648395056122018340568397243902153970928 by simp only [U,h]; decide]
    exact highMoment_1_105
end High105_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High105_0.probability
