import GoldbachBridge.LocalDispersion

namespace GoldbachBridge.RoughReflection
open Finset ArithmeticFunction

/-- d times the indicator that d divides m, including the zero-at-zero convention. -/
def divisorHit (m : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d ∣ m then (d : ℤ) else 0, by simp⟩

/-- The arithmetic divisor formula for the Ramanujan sum c_v(m). -/
noncomputable def divisorRamanujan (m : ℕ) : ArithmeticFunction ℤ :=
  divisorHit m * moebius

theorem ramanujan_over_divisors (m d : ℕ) :
    ∑ v ∈ d.divisors, divisorRamanujan m v = if d ∣ m then (d : ℤ) else 0 := by
  rw [← coe_mul_zeta_apply]
  unfold divisorRamanujan
  rw [mul_assoc, moebius_mul_coe_zeta, mul_one]
  rfl

theorem ramanujan_prime (m p : ℕ) (hp : p.Prime) :
    divisorRamanujan m p = (if p ∣ m then (p : ℤ) else 0) - 1 := by
  have he := ramanujan_over_divisors m p
  have h1 := ramanujan_over_divisors m 1
  simp at h1
  rw [Nat.Prime.divisors hp, Finset.sum_insert (by simp [hp.ne_one.symm]),
    Finset.sum_singleton] at he
  omega

/-- Exact finite change of coordinates from clipped divisor indicators to
primitive conductors. The weight can be Möbius or any real coefficient. -/
theorem clipped_ramanujan_transform (S U : Finset ℕ) (a : ℕ → ℝ) (m : ℕ)
    (hpos : ∀ d ∈ S, 0 < d) (hsub : ∀ d ∈ S, d.divisors ⊆ U) :
    (∑ d ∈ S, if d ∣ m then a d else 0) =
    ∑ v ∈ U, (divisorRamanujan m v : ℝ) *
      ∑ d ∈ S, if v ∣ d then a d / (d : ℝ) else 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hfilter : U.filter (· ∣ d) = d.divisors := by
    ext v
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, (hpos d hd).ne'⟩, fun h =>
      ⟨hsub d hd (Nat.mem_divisors.mpr h), h.1⟩⟩
  have hv : (∑ v ∈ U, if v ∣ d then (divisorRamanujan m v : ℝ) else 0) =
      if d ∣ m then (d : ℝ) else 0 := by
    rw [← Finset.sum_filter, hfilter, ← Int.cast_sum, ramanujan_over_divisors]
    split_ifs <;> simp
  calc
    _ = (∑ v ∈ U, if v ∣ d then (divisorRamanujan m v : ℝ) else 0) * (a d / d) := by
      rw [hv]
      have hne : (d : ℝ) ≠ 0 := by exact_mod_cast (hpos d hd).ne'
      split_ifs <;> simp [hne, mul_div_cancel₀]
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp

/-- Integer identity behind the single reciprocal phase modulo rV.
The CRT root t is common to the two sampled congruences. -/
theorem reciprocal_phase_congruence {N r s U V t z : ℤ}
    (h₁ : r*t-N = U*z) (h₂ : V ∣ s*t-N) :
    r*V ∣ s*U*z+N*(s-r) := by
  obtain ⟨w, hw⟩ := h₂
  refine ⟨w, ?_⟩
  linear_combination r*hw - s*h₁

end GoldbachBridge.RoughReflection
