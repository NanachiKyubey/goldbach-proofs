import GBLinnikDir6HighCasePilot

open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def hiTilt (b : ℕ) : ℚ := if b=0 then 49/20 else if b=1 then 19/10 else 31/10

def pilotRow : Array (ℕ×ℕ) := #[(0, 334027223950),(0, 334941463165),(0, 335858204672),(0, 336777455318),(0, 337699221972),(0, 338623511520),(0, 339550330867),(0, 340485161256),(0, 341417075975),(0, 342351541364),(0, 343288564403),(0, 344228152093),(0, 345170311454),(2, 480942814126),(2, 482265493953),(2, 483581973419),(2, 484911911412),(2, 486235615019),(2, 487562932048),(2, 488903818398),(2, 490238419040),(2, 491586663464),(2, 492928587686),(2, 494274175069)]
def pilotMom : Array ℕ := #[424649923976570555170984653295060742392895772854,499472342247661424500324729210823,824383730600590741675028121616582367575160654429316097855811181900]
def pilotTilt (j : Fin 24) : ℚ := hiTilt pilotRow[j.val]!.1
def pilotU (j : Fin 24) : ℕ := pilotMom[pilotRow[j.val]!.1]!

private theorem checked_pilotRow (j : Fin 24) :
    cmp (pilotU j) pilotRow[j.val]!.2
      (pilotTilt j*(84:ℚ)*((certified86_0.layers[j.val]!).hs direction).c)
      certified86_0.eps[j.val]! := by
  have h : ∀ j : Fin 24, cmp (pilotU j) pilotRow[j.val]!.2
      (pilotTilt j*(84:ℚ)*((certified86_0.layers[j.val]!).hs direction).c)
      certified86_0.eps[j.val]! := by decide +kernel
  exact h j

private theorem pilot_shape (j : Fin 24) :
    0<pilotTilt j ∧ 0≤certified86_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (pilotTilt j) 82 =
      List.ofFn (fun i : Fin 86 => pilotTilt j * GBLinnikShortDirection.wfQ 86 (i.val+1)) := by
  have h : ∀ j : Fin 24, 0<pilotTilt j ∧ 0≤certified86_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (pilotTilt j) 82 =
      List.ofFn (fun i : Fin 86 => pilotTilt j * GBLinnikShortDirection.wfQ 86 (i.val+1)) := by decide +kernel
  exact h j

theorem high_actual_cell86 (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=86) (j : Fin 24)
    (hMoment : moment p q (pilotTilt j) 82 ≤ (pilotU j:ℝ)) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified86_0.layers[j.val]!) direction)).toReal ≤
      (certified86_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := pilot_shape j
  exact high_probability _ A M (by decide) hL ht he hP hMoment (checked_pilotRow j)

end GBLinnikDir6
#print axioms GBLinnikDir6.high_actual_cell86
