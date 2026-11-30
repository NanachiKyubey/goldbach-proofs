import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High116_0
def row : Array (ℕ×ℕ) := #[(1,342783690354),(1,343724667463),(1,344668227652),(1,345608529619),(1,346557261207),(1,347502716716),(1,348456648046),(1,349413198017),(1,350366444911),(1,351328237475),(0,507134370215),(0,508530583317),(0,509919513667),(0,511312237550),(0,512719952915),(0,514120325532),(0,515524522934),(0,516943835320),(0,518355744467),(0,519771509909),(0,521202514854),(0,522626055572),(0,524053484352),(0,525496278183),(0,526931546294)]
def nums : Array ℕ := #[49387147070255587034279502537747734989325201449657977730238513152,275717931719071725481547699915809278230133367,311034790274517188138757353490190079818601592473429756520616549509567115683202694389956608]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(114:ℚ)*((certified116_0.layers[j.val]!).hs direction).c)
      certified116_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified116_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 112 =
      List.ofFn (fun i : Fin 116 => t j * GBLinnikShortDirection.wfQ 116 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified116_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 112⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=116) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified116_0.layers[j.val]!) direction)).toReal ≤
      (certified116_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 49387147070255587034279502537747734989325201449657977730238513152 by simp only [U,h]; decide]
    exact highMoment_0_116
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 275717931719071725481547699915809278230133367 by simp only [U,h]; decide]
    exact highMoment_1_116
end High116_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High116_0.probability
