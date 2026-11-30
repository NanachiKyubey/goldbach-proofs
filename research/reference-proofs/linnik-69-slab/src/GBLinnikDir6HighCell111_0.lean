import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High111_0
def row : Array (ℕ×ℕ) := #[(1,326260129457),(1,327153465247),(1,328049247088),(1,328947481677),(1,329848175730),(1,330751335982),(1,331656969185),(1,332565082110),(0,472454174148),(0,473747200026),(0,475053675768),(0,476353816036),(0,477657514563),(0,478964781090),(0,480275625380),(0,481590057226),(0,482908086446),(0,484229722886),(0,485554976417),(0,486883856939),(0,488216374379),(0,489552538690),(0,490892359854),(0,492235847877),(0,493583012796)]
def nums : Array ℕ := #[70688277794656901146220449373702197404228213353772124387117394,3044195290768369476345527300764277848700605,36589266419635033833587837015275809972487446700640793697689196537815483029218033116309]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(109:ℚ)*((certified111_0.layers[j.val]!).hs direction).c)
      certified111_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified111_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 107 =
      List.ofFn (fun i : Fin 111 => t j * GBLinnikShortDirection.wfQ 111 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified111_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 107⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=111) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified111_0.layers[j.val]!) direction)).toReal ≤
      (certified111_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 70688277794656901146220449373702197404228213353772124387117394 by simp only [U,h]; decide]
    exact highMoment_0_111
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 3044195290768369476345527300764277848700605 by simp only [U,h]; decide]
    exact highMoment_1_111
end High111_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High111_0.probability
