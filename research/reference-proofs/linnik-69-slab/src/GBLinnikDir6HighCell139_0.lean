import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High139_0
def row : Array (ℕ×ℕ) := #[(1,428943406512),(1,430122624908),(1,431296314216),(1,432482001045),(1,433662128458),(1,434854319202),(1,436040920035),(1,437230758784),(1,438432760134),(1,439629125573),(1,440837720329),(1,442040648259),(1,443255872590),(1,444465399009),(1,445687289278),(1,446903450382),(1,448132043156),(1,449354875337),(1,450590207381),(1,451819747233),(1,453052642170),(0,703806125400),(0,705728134292),(0,707673948804),(0,709606520250),(0,711544369315)]
def nums : Array ℕ := #[598751394228201241776301080432655448767955322572765155002419985629757183270145,277096374034159684581561508122361155149854460567873764,370111906367059488557362289750864951168375511556132330802150138756039599938824149337016812738667386512656336]
def t (j : Fin 26) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 26) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 26, cmp (U j) row[j.val]!.2
      (t j*(137:ℚ)*((certified139_0.layers[j.val]!).hs direction).c)
      certified139_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 26, 0<t j ∧ 0≤certified139_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 135 =
      List.ofFn (fun i : Fin 139 => t j * GBLinnikShortDirection.wfQ 139 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 26, 0<t k ∧ 0≤certified139_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 135⟩

private theorem choice : ∀ j : Fin 26, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=139) (j : Fin 26) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified139_0.layers[j.val]!) direction)).toReal ≤
      (certified139_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 598751394228201241776301080432655448767955322572765155002419985629757183270145 by simp only [U,h]; decide]
    exact highMoment_0_139
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 277096374034159684581561508122361155149854460567873764 by simp only [U,h]; decide]
    exact highMoment_1_139
end High139_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High139_0.probability
