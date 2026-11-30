import GBLinnikHighQ1PilotMomentData
import GBLinnikHighQ1Actual
import GBLinnikPolygonCasesAll
namespace GBLinnikHighQ1

open GBLinnikHighQ1Actual GBLinnikPolygon.Batch GBLinnikWeilExpCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def a111 : Array ℕ :=  #[214907375460,215495998782,216086234322,216678086496,217271559730,217864617677,218461340777,219059698279,219659694659,220261334408,220864622025,221469562025,222076158933,222684417288,223294341639,223905936551,224519206598,225132047505,225748675825,226366993067,226987003857,227608712833,228232124647,228857243963,229484075458]

def cmpInt (U A : ℕ) (x e : ℚ) : Prop :=
  0≤x ∧ (A:ℚ)/10^11 ≤ qSum (x/128) 24 ∧
  (U:ℤ)*1411*(10^11:ℤ)^128*(e.den:ℤ) ≤ 220*e.num*(A:ℤ)^128

instance (U A : ℕ) (x e : ℚ) : Decidable (cmpInt U A x e) := by
  unfold cmpInt
  infer_instance

theorem cmp_of_int {U A : ℕ} {x e : ℚ} (h : cmpInt U A x e) : cmp U A x e := by
  obtain ⟨hx,hA,hE⟩ := h
  refine ⟨hx,hA,?_⟩
  have he : (0:ℚ)<(e.den:ℚ) := by exact_mod_cast e.den_pos
  have hh : (U:ℚ)*1411*(10^11:ℚ)^128*(e.den:ℚ) ≤ 220*(e.num:ℚ)*(A:ℚ)^128 := by
    exact_mod_cast hE
  calc
    _ ≤ (220*(e.num:ℚ)*(A:ℚ)^128)/(e.den:ℚ) := (le_div_iff₀ he).2 hh
    _ = 220*((e.num:ℚ)/(e.den:ℚ))*(A:ℚ)^128 := by ring
    _ = _ := by rw [Rat.num_div_den]

theorem scalar111 (j : Fin 25) : 0≤certified111_0.eps[j.val]! ∧
    cmp M111 a111[j.val]! ((11/10:ℚ)*109*(layer111_0[j.val]!.hs direction).c) certified111_0.eps[j.val]! := by
  have h : ∀ j : Fin 25, 0≤certified111_0.eps[j.val]! ∧
      cmpInt M111 a111[j.val]! ((11/10:ℚ)*109*(layer111_0[j.val]!.hs direction).c) certified111_0.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmp_of_int (h j).2⟩

end GBLinnikHighQ1
