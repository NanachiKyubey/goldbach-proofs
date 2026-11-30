import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High90_1
def row : Array (ℕ×ℕ) := #[(0,352546930121),(0,353510234203),(0,354482141188),(0,355450733067),(0,356421971540),(0,357401883775),(0,358378453599),(0,359357691815),(0,360345675237),(0,361330288717),(0,362317592569),(0,363313713657),(0,364306437046),(0,365301872966),(0,366306198747),(2,518424062586),(2,519851333450),(2,521271424010),(2,522695393867),(2,524123253616),(2,525566214896),(2,527001916937),(2,528441540921),(2,529896390857)]
def nums : Array ℕ := #[80064345911177030192969500044550610315254553595950,18369824569424832576149574323003227,1147303584670562403030946247198542048083808922212375075212104985821793]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(88:ℚ)*((certified90_1.layers[j.val]!).hs direction).c)
      certified90_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified90_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 86 =
      List.ofFn (fun i : Fin 90 => t j * GBLinnikShortDirection.wfQ 90 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified90_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 86⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=90) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified90_1.layers[j.val]!) direction)).toReal ≤
      (certified90_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 80064345911177030192969500044550610315254553595950 by simp only [U,h]; decide]
    exact highMoment_0_90
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 1147303584670562403030946247198542048083808922212375075212104985821793 by simp only [U,h]; decide]
    exact highMoment_2_90
end High90_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High90_1.probability
