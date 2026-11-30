import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace GBLinnikSlabs

def baseN : ℕ := (2^13-2)*2^61 + 4*10^18
def slab (N : ℕ) : ℕ := Nat.log 2 (101*N/800)

theorem minSlab {N : ℕ} (hN : baseN < N) : 71 ≤ slab N := by
  apply Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
  apply (Nat.le_div_iff_mul_le (by decide : 0 < (800 : ℕ))).2
  have h₀ : (2 : ℕ)^71 * 800 ≤ 101 * baseN := by decide
  exact h₀.trans (Nat.mul_le_mul_left 101 hN.le)

theorem slabEndpoints (N L : ℕ) (hL : slab N = L) (hN : baseN < N) :
    800 * 2^L ≤ 101 * N ∧ 101 * N < 800 * 2^(L+1) := by
  have h₀ : (1 : ℕ) ≤ 101*N/800 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (800 : ℕ))).2
    exact (by decide : 1*800 ≤ 101*baseN).trans (Nat.mul_le_mul_left 101 hN.le)
  have H := Nat.pow_log_le_self 2 (show 101*N/800 ≠ 0 by omega)
  have G := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (101*N/800)
  change 2^(slab N) ≤ 101*N/800 at H
  change 101*N/800 < 2^(slab N+1) at G
  rw [hL] at H G
  constructor
  · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0 < (800 : ℕ))).1 H
  · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by decide : 0 < (800 : ℕ))).1 G

theorem finiteSlabs {N : ℕ} (hN : baseN < N) (hL : slab N ≤ 139) :
    slab N ∈ Finset.Icc 71 139 := Finset.mem_Icc.mpr ⟨minSlab hN,hL⟩

end GBLinnikSlabs
#print axioms GBLinnikSlabs.finiteSlabs
#print axioms GBLinnikSlabs.slabEndpoints
