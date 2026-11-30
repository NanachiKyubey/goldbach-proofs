import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High133_0
def row : Array (ℕ×ℕ) := #[(1,405411303381),(1,406524380873),(1,407632587756),(1,408751763898),(1,409874012796),(1,410991350952),(1,412119748750),(1,413243208901),(1,414377789290),(1,415515484729),(1,416648201835),(1,417792130807),(1,418931054170),(1,420081250830),(1,421234605414),(1,422382913144),(1,423542587060),(0,645477261098),(0,647243821429),(0,649015216532),(0,650791459639),(0,652572564019),(0,654358542974),(0,656149409847),(0,657945178016)]
def nums : Array ℕ := #[231272635459849717323440153466215263293576111070113570680591312082496115952,1242337894249153180748014908067240193075621329308182,7128119262269174109600123097702272297032596494897698340698402002912647528738215180091852214359860183040]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(131:ℚ)*((certified133_0.layers[j.val]!).hs direction).c)
      certified133_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified133_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 129 =
      List.ofFn (fun i : Fin 133 => t j * GBLinnikShortDirection.wfQ 133 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified133_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 129⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=133) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified133_0.layers[j.val]!) direction)).toReal ≤
      (certified133_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 231272635459849717323440153466215263293576111070113570680591312082496115952 by simp only [U,h]; decide]
    exact highMoment_0_133
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 1242337894249153180748014908067240193075621329308182 by simp only [U,h]; decide]
    exact highMoment_1_133
end High133_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High133_0.probability
