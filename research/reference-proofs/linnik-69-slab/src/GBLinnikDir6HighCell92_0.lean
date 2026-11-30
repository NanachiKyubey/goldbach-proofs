import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High92_0
def row : Array (ℕ×ℕ) := #[(0,361329182145),(0,362320227873),(0,363313991819),(0,364304205675),(0,365303411232),(0,366305357388),(0,367310051660),(0,368311156795),(0,369321352529),(0,370334319006),(0,371350063824),(0,372362180030),(0,373383486822),(0,374407594831),(0,375428044351),(0,376457760127),(2,536973644474),(2,538450419230),(2,539919486699),(2,541404363056),(2,542881489842),(2,544362646709),(2,545859742560),(2,547349025067)]
def nums : Array ℕ := #[1099369358925558342619912163476547690877660763907286,111404260787840612731349900078301624,42800999333852299042378115065807046262925838551493667310641734232309760]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(90:ℚ)*((certified92_0.layers[j.val]!).hs direction).c)
      certified92_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified92_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 88 =
      List.ofFn (fun i : Fin 92 => t j * GBLinnikShortDirection.wfQ 92 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified92_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 88⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=92) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified92_0.layers[j.val]!) direction)).toReal ≤
      (certified92_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 1099369358925558342619912163476547690877660763907286 by simp only [U,h]; decide]
    exact highMoment_0_92
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 42800999333852299042378115065807046262925838551493667310641734232309760 by simp only [U,h]; decide]
    exact highMoment_2_92
end High92_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High92_0.probability
