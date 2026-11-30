import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High89_0
def row : Array (ℕ×ℕ) := #[(0,347413500061),(0,348363577634),(0,349316253401),(0,350277367356),(0,351235276796),(0,352195805847),(0,353158961673),(0,354124751457),(0,355099095586),(0,356070191087),(0,357043942260),(0,358020356366),(0,358999440689),(0,359987197111),(0,360971660186),(2,508883808913),(2,510279624022),(2,511679267705),(2,513082750465),(2,514490082832),(2,515890405277),(2,517305438748),(2,518724353507),(2,520147160201)]
def nums : Array ℕ := #[21606630655827105649921235118669296002919058188711,7459447047355622071176303023081394,187841203753914829496454529850566701593435895760001542811300175559977]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(87:ℚ)*((certified89_0.layers[j.val]!).hs direction).c)
      certified89_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified89_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 85 =
      List.ofFn (fun i : Fin 89 => t j * GBLinnikShortDirection.wfQ 89 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified89_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 85⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=89) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified89_0.layers[j.val]!) direction)).toReal ≤
      (certified89_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 21606630655827105649921235118669296002919058188711 by simp only [U,h]; decide]
    exact highMoment_0_89
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 187841203753914829496454529850566701593435895760001542811300175559977 by simp only [U,h]; decide]
    exact highMoment_2_89
end High89_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High89_0.probability
