import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High121_0
def row : Array (ℕ×ℕ) := #[(1,360137517517),(1,361124899792),(1,362114989156),(1,363107793028),(1,364096887365),(1,365095124971),(1,366096099426),(1,367099818234),(1,368106288919),(1,369108999003),(1,370120978221),(1,371135731964),(0,544353888070),(0,545843795586),(0,547337781009),(0,548835855500),(0,550338030251),(0,551844316484),(0,553354725454),(0,554869268442),(0,556387956766),(0,557910801769),(0,559437814830),(0,560969007357),(0,562504390788)]
def nums : Array ℕ := #[34504926095915936606230647468807188117024376915496381072071164035093,24972242332775092635831991043799653371851832350,2644032898558584715678770403809368701965882862845844204867732154505657302695236798608171564994]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(119:ℚ)*((certified121_0.layers[j.val]!).hs direction).c)
      certified121_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified121_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 117 =
      List.ofFn (fun i : Fin 121 => t j * GBLinnikShortDirection.wfQ 121 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified121_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 117⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=121) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified121_0.layers[j.val]!) direction)).toReal ≤
      (certified121_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 34504926095915936606230647468807188117024376915496381072071164035093 by simp only [U,h]; decide]
    exact highMoment_0_121
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 24972242332775092635831991043799653371851832350 by simp only [U,h]; decide]
    exact highMoment_1_121
end High121_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High121_0.probability
