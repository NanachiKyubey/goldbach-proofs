import GBLinnikDir14Recipe
import GBLinnikPureDir7FP

namespace GBLinnikDir14.Compaction
open GBLinnikPureDir7.FP (ceilDiv le_mul_ceilDiv)

/-- The entire numeric sequence M(K) is obtained from this 3-integer recipe. -/
def fromPower (beta num den n : ℕ) : ℕ :=
  ceilDiv (beta*num^n) (den^n)

theorem cap_from_power (beta num den n : ℕ) (hd : 0<den) :
    ((num:ℝ)/den)^n*beta ≤ fromPower beta num den n := by
  apply GBLinnikDir14.cap_of_pow hd
  exact (le_mul_ceilDiv (beta*num^n) (den^n) (pow_pos hd _)).trans_eq (mul_comm _ _)

/-- For fixed lower exponential witness A, choose the least e that pays M.
It may replace any larger certified e without weakening its coverage. -/
def requiredScale (M A : ℕ) : ℕ :=
  ceilDiv ((M*1411)*((10^8:ℕ)^128)*(10^45:ℕ)) (A^128)

theorem requiredScale_spec {M A : ℕ} (hA : 0<A) :
    (M*1411)*((10^8:ℕ)^128)*(10^45:ℕ) ≤ A^128*requiredScale M A :=
  le_mul_ceilDiv _ _ (pow_pos hA _)

theorem requiredScale_le {M A e : ℕ} (hA : 0<A)
    (h : (M*1411)*((10^8:ℕ)^128)*(10^45:ℕ) ≤ A^128*e) :
    requiredScale M A ≤ e := by
  have hp : 0<A^128 := pow_pos hA _
  unfold requiredScale ceilDiv
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul,mul_comm e]
  omega

end GBLinnikDir14.Compaction
#print axioms GBLinnikDir14.Compaction.requiredScale_spec
