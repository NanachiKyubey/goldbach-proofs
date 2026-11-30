import GBLinnikShortQ1Core

namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch GBLinnikTransfer

/-- Compare the two non-normalized integer products, avoiding rational
    intermediate GCDs with the 256th power of a fixed-point numerator. -/
def IntOK {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) (U : ℕ) : Prop :=
  let e := b.eps[j]! * probabilityWeightQ dir
  let x := tiltOf q * ((L-2:ℕ):ℚ) * (b.layers[j]!.hs dir).c
  let z : ℤ := ⌊axisExpPoly (x/256)*10^16⌋
  0≤e ∧ 0≤x ∧
  (U:ℤ)*(e.den:ℤ)*((10^16:ℤ)^256) ≤ e.num*z^256

instance {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) (U : ℕ) :
    Decidable (IntOK b L j q U) := by unfold IntOK; infer_instance

private theorem ratFromInt (e : ℚ) (d u n : ℕ) (z : ℤ) (hd : 0<d)
    (h : (u:ℤ)*(e.den:ℤ)*(d:ℤ)^n ≤ e.num*z^n) :
    (u:ℚ) ≤ e*((z:ℚ)/(d:ℚ))^n := by
  rw [← Rat.num_div_den e, div_pow, div_mul_div_comm]
  have hdR : (0:ℚ)<d := by exact_mod_cast hd
  have heR : (0:ℚ)<e.den := by exact_mod_cast e.den_pos
  apply (le_div_iff₀ (mul_pos heR (pow_pos hdR _))).mpr
  have hc : (u:ℚ)*(e.den:ℚ)*(d:ℚ)^n ≤ (e.num:ℚ)*(z:ℚ)^n := by exact_mod_cast h
  simpa only [mul_assoc] using hc

theorem intOK_sound {i : Fin 104} {b : CertifiedCase i} {L j : ℕ} {q : Fin 4} {U : ℕ}
    (h : IntOK b L j q U) : ScalarOK b L j q U := by
  unfold IntOK at h
  unfold ScalarOK
  refine ⟨h.1,h.2.1,?_⟩
  unfold GBLinnikShortQ0Scalar.expLo GBLinnikShortQ0Scalar.baseLo
  apply ratFromInt _ (10^16) _ _ _ (by decide)
  push_cast
  exact h.2.2

end GBLinnikShortQ1Core
#print axioms GBLinnikShortQ1Core.intOK_sound
