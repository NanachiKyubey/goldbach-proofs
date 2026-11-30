import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High103_0
def row : Array (ℕ×ℕ) := #[(1,301442773988),(1,302270938978),(1,303096835099),(1,303924987819),(1,304759972288),(0,422038778339),(0,423190747880),(0,424354065309),(0,425512354507),(0,426682053847),(0,427846697371),(0,429014519830),(0,430193846341),(0,431368075425),(0,432553871672),(0,433734542526),(0,434926844002),(0,436113991967),(0,437312834358),(0,438506494967),(0,439703413715),(0,440912123138),(0,442115608132),(0,443330948484),(2,660108949848)]
def nums : Array ℕ := #[1988486622885563625257820074054189013363989973185660099052,2250529139220567261425206402877907933260,18889984046686601531944483779351139852586403300136884523539373686531566017371609]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(101:ℚ)*((certified103_0.layers[j.val]!).hs direction).c)
      certified103_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified103_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 99 =
      List.ofFn (fun i : Fin 103 => t j * GBLinnikShortDirection.wfQ 103 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified103_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 99⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=103) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified103_0.layers[j.val]!) direction)).toReal ≤
      (certified103_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 1988486622885563625257820074054189013363989973185660099052 by simp only [U,h]; decide]
    exact highMoment_0_103
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 2250529139220567261425206402877907933260 by simp only [U,h]; decide]
    exact highMoment_1_103
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 18889984046686601531944483779351139852586403300136884523539373686531566017371609 by simp only [U,h]; decide]
    exact highMoment_2_103
end High103_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High103_0.probability
