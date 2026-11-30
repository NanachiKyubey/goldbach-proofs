import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High97_0
def row : Array (ℕ×ℕ) := #[(1,284840441858),(0,386966715194),(0,388030678477),(0,389090491994),(0,390153200140),(0,391225924649),(0,392294465222),(0,393373077130),(0,394447482138),(0,395524821629),(0,396612315388),(0,397695567605),(0,398781778469),(0,399878227216),(0,400970399495),(0,402072865846),(0,403171032259),(0,404272198052),(0,405383742684),(2,589624957994),(2,591241521680),(2,592862517468),(2,594487957510),(2,596117853991)]
def nums : Array ℕ := #[768079135083526027483564137066649884284563536218843258,10090063474654815268741285686009121023,363827800571661833002483208054036173183463683358533338848215892301091312412]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(95:ℚ)*((certified97_0.layers[j.val]!).hs direction).c)
      certified97_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified97_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 93 =
      List.ofFn (fun i : Fin 97 => t j * GBLinnikShortDirection.wfQ 97 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified97_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 93⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=97) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified97_0.layers[j.val]!) direction)).toReal ≤
      (certified97_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 768079135083526027483564137066649884284563536218843258 by simp only [U,h]; decide]
    exact highMoment_0_97
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 10090063474654815268741285686009121023 by simp only [U,h]; decide]
    exact highMoment_1_97
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 363827800571661833002483208054036173183463683358533338848215892301091312412 by simp only [U,h]; decide]
    exact highMoment_2_97
end High97_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High97_0.probability
