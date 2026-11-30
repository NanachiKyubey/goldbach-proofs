import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High87_1
def row : Array (ℕ×ℕ) := #[(0,338967982066),(0,339895744235),(0,340826045709),(0,341758893436),(0,342694294386),(0,343632255547),(0,344572783927),(0,345515886552),(0,346461570467),(0,347409842739),(0,348360710450),(0,349314180706),(0,350270260629),(2,489969332874),(2,491312672602),(2,492649553582),(2,494000241621),(2,495354632816),(2,496712737320),(2,498074565314),(2,499440127006),(2,500799123107),(2,502172154668),(2,503548950643)]
def nums : Array ℕ := #[1573559149085526919768790819252012176126665070075,1230013629981979165625143193772870,5035197105729496970448579890289999576258632192763698528685415641359]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(85:ℚ)*((certified87_1.layers[j.val]!).hs direction).c)
      certified87_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified87_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 83 =
      List.ofFn (fun i : Fin 87 => t j * GBLinnikShortDirection.wfQ 87 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified87_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 83⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=87) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified87_1.layers[j.val]!) direction)).toReal ≤
      (certified87_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 1573559149085526919768790819252012176126665070075 by simp only [U,h]; decide]
    exact highMoment_0_87
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 5035197105729496970448579890289999576258632192763698528685415641359 by simp only [U,h]; decide]
    exact highMoment_2_87
end High87_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High87_1.probability
