import GBLinnikHighQ3ScalarData
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikWeilExpCertificate

def cmpI (U A : ℕ) (x e : ℚ) : Prop :=
  0≤x ∧ (A:ℚ)/10^11≤qSum (x/128) 24 ∧
  (U:ℤ)*1411*(10^11:ℤ)^128*(e.den:ℤ) ≤ 80*e.num*(A:ℤ)^128

instance (U A : ℕ) (x e : ℚ) : Decidable (cmpI U A x e) := by unfold cmpI; infer_instance

theorem cmpI_sound {U A : ℕ} {x e : ℚ} (h : cmpI U A x e) : cmp U A x e := by
  obtain ⟨hx,hA,hI⟩ := h
  refine ⟨hx,hA,?_⟩
  have hden : (0:ℚ)<(e.den:ℚ) := by exact_mod_cast e.den_pos
  have hR : (U:ℚ)*1411*(10^11:ℚ)^128*(e.den:ℚ) ≤ 80*(e.num:ℚ)*(A:ℚ)^128 := by
    exact_mod_cast hI
  calc
    (U:ℚ)*1411*(10^11:ℚ)^128 ≤ (80*(e.num:ℚ)*(A:ℚ)^128)/(e.den:ℚ) :=
      (le_div_iff₀ hden).mpr hR
    _ = 80*((e.num:ℚ)/(e.den:ℚ))*(A:ℚ)^128 := by ring
    _ = 80*e*(A:ℚ)^128 := by rw [Rat.num_div_den]

end GBLinnikHighQ3
