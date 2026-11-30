import GBLinnikMGlobPointwise
import Mathlib.Data.Nat.Log

open Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar

/-- Exact integer comparison underlying the frozen dyadic slab scale. -/
lemma N_lt_of_dyadic_log {N : ℕ} (h : Nat.log 2 (101*N/800) ≤ 139) :
    N < 2^143 := by
  have hl : Nat.log 2 (101*N/800) < 140 := by omega
  have h₁ : 101*N/800 < 2^140 := by
    by_cases hn : 101*N/800 = 0
    · simp [hn]
    · exact (Nat.log_lt_iff_lt_pow (by decide) hn).mp hl
  have h₂ : 101*N < 2^140*800 := (Nat.div_lt_iff_lt_mul (by decide)).mp h₁
  have h₃ : (2^140*800:ℕ) ≤ 101*2^143 := by decide
  exact Nat.lt_of_mul_lt_mul_left (h₂.trans_le h₃)

lemma slab_Y_le {N : ℕ} (hN : N ≤ 2^143) : Yof N ≤ (2:ℝ)^144 := by
  have hc : (N:ℝ) ≤ (2:ℝ)^143 := by exact_mod_cast hN
  unfold Yof
  exact (div_le_self (Nat.cast_nonneg _) (by norm_num)).trans
    (hc.trans (by norm_num))

lemma dirichlet_modulus_cap {N q : ℕ} (hN : N≤2^143) (hq : (q:ℝ)≤QD (Yof N)) :
    q ≤ 2^74 := by
  have hs := Real.sqrt_le_sqrt (slab_Y_le hN)
  have hs' : √((2:ℝ)^144) = (2:ℝ)^72 := by
    rw [show (2:ℝ)^144 = ((2:ℝ)^72)^2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hs'] at hs
  have hQD : QD (Yof N) ≤ (2:ℝ)^74 := by
    unfold QD
    have h := mul_le_mul_of_nonneg_left hs (show 0≤cD by norm_num [cD])
    refine h.trans ?_
    norm_num [cD]
  exact_mod_cast hq.trans hQD

lemma global_modulus_cap {N q : ℕ} (hN : N≤2^143) (hq : (q:ℝ)≤Qglob N) :
    q ≤ 2^50 := by
  have hc : (N:ℝ) ≤ (2:ℝ)^144 := by
    have h : (N:ℝ)≤(2:ℝ)^143 := by exact_mod_cast hN
    exact h.trans (by norm_num)
  have he : ((2:ℝ)^144)^(1/4:ℝ)=(2:ℝ)^36 := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg N) hc (by norm_num : (0:ℝ)≤1/4)
  rw [he] at hp
  have hG : Qglob N ≤ (2:ℝ)^50 := by
    unfold Qglob
    exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans (by norm_num)
  exact_mod_cast hq.trans hG

theorem large_q_slab {N q : ℕ} [NeZero q] {β : ℝ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143)
    (hq : Qglob N ≤ q) (hqD : (q:ℝ)≤QD (Yof N)) :
    ‖pole q (Yof N) β‖ ≤ ((299/40:ℝ)/(25*(6/5:ℝ)^(1/4:ℝ)*Real.log (Yof N))) *
      ((Yof N)^(3/4:ℝ)*Real.log (Yof N)) :=
  large_q_normalized hN hq (dirichlet_modulus_cap hmax hqD)

theorem shoulder_slab {N q : ℕ} [NeZero q] {β : ℝ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143)
    (hqG : (q:ℝ)≤Qglob N) (hβ : 1/((q:ℝ)*QD (Yof N)) ≤ |β|) :
    ‖pole q (Yof N) β‖ ≤
      ((7:ℝ)*cD/(2*π*(Yof N)^(1/4:ℝ)*Real.log (Yof N))) *
      ((Yof N)^(3/4:ℝ)*Real.log (Yof N)) :=
  shoulder_normalized hN hβ (global_modulus_cap hmax hqG)

#print axioms large_q_slab
#print axioms shoulder_slab
end GBLinnikMGlobPointwise
