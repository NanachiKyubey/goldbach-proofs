import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High89_1
def row : Array (ℕ×ℕ) := #[(0,347963533673),(0,348915115432),(0,349869299498),(0,350826092988),(0,351785503037),(0,352753410923),(0,353718091641),(0,354685410487),(0,355655374677),(0,356627991444),(0,357609223025),(0,358587183015),(0,359567817448),(0,360551133638),(2,508294421741),(2,509688620223),(2,511086642845),(2,512488500096),(2,513883374699),(2,515292903094),(2,516706297678),(2,518123569056),(2,519544727861),(2,520958807876)]
def nums : Array ℕ := #[21606630655827105649921235118669296002919058188711,7459447047355622071176303023081394,187841203753914829496454529850566701593435895760001542811300175559977]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(87:ℚ)*((certified89_1.layers[j.val]!).hs direction).c)
      certified89_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified89_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 85 =
      List.ofFn (fun i : Fin 89 => t j * GBLinnikShortDirection.wfQ 89 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified89_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 85⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=89) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified89_1.layers[j.val]!) direction)).toReal ≤
      (certified89_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 21606630655827105649921235118669296002919058188711 by simp only [U,h]; decide]
    exact highMoment_0_89
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 187841203753914829496454529850566701593435895760001542811300175559977 by simp only [U,h]; decide]
    exact highMoment_2_89
end High89_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High89_1.probability
