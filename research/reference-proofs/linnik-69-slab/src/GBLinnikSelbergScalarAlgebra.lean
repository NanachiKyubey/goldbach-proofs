import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace GBLinnikSelbergScalarAlgebra

theorem compare {L Lu F Fl G Gl S Su z C Cl : ℝ}
    (hL : 0≤L) (hLu : L≤Lu) (hFl : 0<Fl) (hFbound : Fl≤F)
    (hGl : 0<Gl) (hG : Gl≤G) (hCl : 0<Cl) (hC : Cl≤C)
    (hS : 0≤S) (hs : S≤Su) (hz : 0≤z) :
    (L/(C*G))*(1+(S+z*L*G)/F) ≤ Lu/(Cl*Gl)*(1+Su/Fl) + z*Lu^2/(Cl*Fl) := by
  have hCp : 0<C := hCl.trans_le hC
  have hGp : 0<G := hGl.trans_le hG
  have hFp : 0<F := hFl.trans_le hFbound
  have hLp : 0≤Lu := hL.trans hLu
  have hSu : 0≤Su := hS.trans hs
  have hd₁ : Cl*Gl≤C*G := mul_le_mul hC hG hGl.le hCp.le
  have hd₂ : Cl*Fl≤C*F := mul_le_mul hC hFbound hFl.le hCp.le
  have hleft : L/(C*G)≤Lu/(Cl*Gl) := div_le_div₀ hLp hLu (mul_pos hCl hGl) hd₁
  have hmiddle : 1+S/F≤1+Su/Fl :=
    add_le_add_right (div_le_div₀ hSu hs hFl hFbound) _
  have hright : z*L^2/(C*F) ≤ z*Lu^2/(Cl*Fl) :=
    div_le_div₀ (mul_nonneg hz (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLu 2) hz)
      (mul_pos hCl hFl) hd₂
  have hsplit : (L/(C*G))*(1+(S+z*L*G)/F) =
      L/(C*G)*(1+S/F)+z*L^2/(C*F) := by field_simp; ring
  rw [hsplit]
  exact add_le_add (mul_le_mul hleft hmiddle
    (add_nonneg zero_le_one (div_nonneg hS hFp.le))
    (div_nonneg hLp (mul_pos hCl hGl).le)) hright

end GBLinnikSelbergScalarAlgebra
#print axioms GBLinnikSelbergScalarAlgebra.compare
