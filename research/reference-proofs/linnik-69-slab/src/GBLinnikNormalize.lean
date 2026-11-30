import GBLinnikSlabs
import GBLinnikBad
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

open Finset
namespace GBLinnikNormalize
open GBLinnikSlabs GBLinnikBad

theorem log_le_effective {N L : ℕ} (hN : baseN < N) (hL : slab N = L) :
    Real.log N ≤ ((L-2 : ℕ) : ℝ) := by
  have hl : 71 ≤ L := hL ▸ minSlab hN
  have hn : 0 < N := by omega
  have hu := (slabEndpoints N L hL hN).2
  have hn2 : N ≤ 2^(L+4) := by
    rw [show L+4 = (L+1)+3 by omega,pow_add]
    norm_num
    omega
  have hpow : (N : ℝ) ≤ (2 : ℝ)^(L+4) := by exact_mod_cast hn2
  have hlog := Real.log_le_log (by exact_mod_cast hn) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 0.7 :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (L+4))
  have hsub : ((L - 2 : ℕ) : ℝ) = (L : ℝ)-2 := Nat.cast_sub (by omega)
  have hlr : (71 : ℝ) ≤ L := by exact_mod_cast hl
  push_cast at hmul hlog
  rw [hsub]
  linarith only [hlog,hmul,hlr]

theorem ratio_power {N L j : ℕ} (hN : baseN < N) (hL : slab N = L) (hj : 2 ≤ j) :
    Real.log N ^ 2 / (((L-2 : ℕ) : ℝ) ^ j) ≤ 1/(69 : ℝ)^(j-2) := by
  have hl : 71 ≤ L := hL ▸ minSlab hN
  have h69 : (69 : ℝ) ≤ ((L-2 : ℕ) : ℝ) := by
    exact_mod_cast (show 69 ≤ L-2 by omega)
  have hnp : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hz := Real.log_nonneg hnp
  have h := pow_le_pow_left₀ hz (log_le_effective hN hL) 2
  let A : ℝ := ((L-2 : ℕ) : ℝ)
  have hA : 0 < A := by dsimp [A]; linarith
  have hp : (69 : ℝ)^(j-2) ≤ A^(j-2) := pow_le_pow_left₀ (by norm_num) h69 _
  calc
    _ ≤ A^2 / A^j := div_le_div_of_nonneg_right h (pow_nonneg hA.le _)
    _ = 1 / A^(j-2) := by
      rw [show j = (j-2)+2 by omega, pow_add]
      field_simp [hA.ne']
      congr 1
    _ ≤ _ := (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)).mpr hp

end GBLinnikNormalize
#print axioms GBLinnikNormalize.ratio_power
