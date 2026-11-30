import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High90_0
def row : Array (ℕ×ℕ) := #[(0,351995108691),(0,352956904968),(0,353921329270),(0,354894366481),(0,355864084730),(0,356836452650),(0,357817504420),(0,358795209891),(0,359775586858),(0,360764719201),(0,361750477682),(0,362738929664),(0,363736209135),(0,364730086957),(0,365726680464),(2,517618119061),(2,519032109095),(2,520449961760),(2,521871687608),(2,523308450112),(2,524737984562),(2,526171424107),(2,527620024195),(2,529061336677)]
def nums : Array ℕ := #[80064345911177030192969500044550610315254553595950,18369824569424832576149574323003227,1147303584670562403030946247198542048083808922212375075212104985821793]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(88:ℚ)*((certified90_0.layers[j.val]!).hs direction).c)
      certified90_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified90_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 86 =
      List.ofFn (fun i : Fin 90 => t j * GBLinnikShortDirection.wfQ 90 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified90_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 86⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=90) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified90_0.layers[j.val]!) direction)).toReal ≤
      (certified90_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 80064345911177030192969500044550610315254553595950 by simp only [U,h]; decide]
    exact highMoment_0_90
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 1147303584670562403030946247198542048083808922212375075212104985821793 by simp only [U,h]; decide]
    exact highMoment_2_90
end High90_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High90_0.probability
