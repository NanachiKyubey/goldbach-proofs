import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High115_0
def row : Array (ℕ×ℕ) := #[(1,339418046080),(1,340347308639),(1,341279115344),(1,342213473160),(1,343150389070),(1,344089870080),(1,345031923212),(1,345976555507),(1,346923774027),(1,347873585853),(0,500557977937),(0,501923980154),(0,503293710135),(0,504678093570),(0,506055339413),(0,507447319116),(0,508832122063),(0,510231739715),(0,511624141232),(0,513020342555),(0,514431480524),(0,515835342961),(0,517254224003),(0,518665789591),(0,520092456194)]
def nums : Array ℕ := #[13327864305478805865060199122583921166775795546906490764358456524,111960930108822559732482959342569465162670853,50923433396015006221477677503635059937733251513784195334939536973806340201278174442098404]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(113:ℚ)*((certified115_0.layers[j.val]!).hs direction).c)
      certified115_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified115_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 111 =
      List.ofFn (fun i : Fin 115 => t j * GBLinnikShortDirection.wfQ 115 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified115_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 111⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=115) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified115_0.layers[j.val]!) direction)).toReal ≤
      (certified115_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 13327864305478805865060199122583921166775795546906490764358456524 by simp only [U,h]; decide]
    exact highMoment_0_115
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 111960930108822559732482959342569465162670853 by simp only [U,h]; decide]
    exact highMoment_1_115
end High115_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High115_0.probability
