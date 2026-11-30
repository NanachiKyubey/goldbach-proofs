import GBLinnikPureDir7Scalar
import GBLinnikPureDir7Coeff

open GBLinnikWeilExpCertificate
namespace GBLinnikPureDir7.Wide

theorem coefficient_from_exact (k m a e s : ℕ) (ε z x : ℚ)
    (hε : 0≤ε) (he : (e:ℚ)/10^k ≤ ε*rateQ^s)
    (hz : x+(7/20:ℚ)*(s:ℚ)≤z)
    (hx : 0≤x) (hA : (a:ℚ)/10^8 ≤ qSum (x/128) 24)
    (hm : (m*1411)*((10^8:ℕ)^128)*(10^k:ℕ) ≤ a^128*e) :
    (m:ℝ)*Real.exp (-(z:ℝ)) ≤ (ε:ℝ)*(1/1411) := by
  have hε' := (Rat.cast_nonneg (K:=ℝ)).mpr hε
  have he' := (Rat.cast_le (K:=ℝ)).mpr he
  have hz' := (Rat.cast_le (K:=ℝ)).mpr hz
  push_cast at he' hz'
  have h0 : (m:ℝ)*1411 ≤ ((a:ℝ)/((10^8:ℕ):ℝ))^128 * ((e:ℝ)/((10^k:ℕ):ℝ)) := by
    rw [div_pow,div_mul_div_comm]
    apply (le_div_iff₀ (by positivity)).mpr
    have hc := (Nat.cast_le (α:=ℝ)).mpr hm
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] at hc ⊢
    exact hc
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h0
  -- The scalar budget lemma works for any choice of e after its cast.
  have hh := coefficient_from_scalars m a s (ε:ℝ) (z:ℝ) (x:ℝ)
    ((e:ℝ)/10^k) hε' he' hz' (exp_scaled hx hA) h0
  exact hh

end GBLinnikPureDir7.Wide
#print axioms GBLinnikPureDir7.Wide.coefficient_from_exact
