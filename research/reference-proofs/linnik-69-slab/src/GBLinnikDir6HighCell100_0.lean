import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High100_0
def row : Array (ℕ×ℕ) := #[(1,293425680490),(1,294229243004),(1,295035006119),(0,404679810291),(0,405789601826),(0,406894804319),(0,408010670240),(0,409129596306),(0,410251590908),(0,411368946008),(0,412497081789),(0,413628311364),(0,414762643216),(0,415892284550),(0,417032825108),(0,418176493479),(0,419323298238),(0,420473247989),(0,421618442641),(0,422774686582),(0,423934101399),(2,623871823360),(2,625591826124),(2,627301682113)]
def nums : Array ℕ := #[39080858664860128241422483654957042755160837619739773872,150691673261356628638370682121405094916,82901628398567622522449923140316553453513135147778007596697410453470554619904]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(98:ℚ)*((certified100_0.layers[j.val]!).hs direction).c)
      certified100_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified100_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 96 =
      List.ofFn (fun i : Fin 100 => t j * GBLinnikShortDirection.wfQ 100 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified100_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 96⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=100) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified100_0.layers[j.val]!) direction)).toReal ≤
      (certified100_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 39080858664860128241422483654957042755160837619739773872 by simp only [U,h]; decide]
    exact highMoment_0_100
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 150691673261356628638370682121405094916 by simp only [U,h]; decide]
    exact highMoment_1_100
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 82901628398567622522449923140316553453513135147778007596697410453470554619904 by simp only [U,h]; decide]
    exact highMoment_2_100
end High100_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High100_0.probability
