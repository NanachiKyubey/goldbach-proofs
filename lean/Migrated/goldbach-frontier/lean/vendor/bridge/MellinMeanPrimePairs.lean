import MellinGoldbachWeights

namespace GoldbachBridge.GRHTransfer

open Finset Filter ArithmeticFunction
open scoped Classical

/-- The prime-power correction fits below any fixed share of the mean row budget. -/
theorem mellin_prime_power_error_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, Chebyshev.psi ((2*X:ℕ):ℝ) - Chebyshev.theta ((2*X:ℕ):ℝ) ≤
      c*(X:ℝ)/Real.log X := by
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := (|D|+1)*Real.sqrt 2
  have hA : 0 < A := by dsimp [A]; positivity
  have small := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
    (div_pos hc hA)
  filter_upwards [eventually_ge_atTop (2:ℕ),(tendsto_natCast_atTop_atTop (R := ℝ)).eventually small]
    with X hX hs
  have hx : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hl := Real.log_pos hx
  change ‖Real.log (X:ℝ)‖ ≤ (c/A)*‖(X:ℝ)^(1/2:ℝ)‖ at hs
  rw [← Real.sqrt_eq_rpow,Real.norm_of_nonneg hl.le,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
  apply (le_div_iff₀ hl).mpr
  have he : Chebyshev.psi ((2*X:ℕ):ℝ)-Chebyshev.theta ((2*X:ℕ):ℝ) ≤ A*Real.sqrt X := calc
    _ ≤ _ := hD _
    _ ≤ (|D|+1)*Real.sqrt ((2*X:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (Real.sqrt_nonneg _)
    _ = _ := by simp [A,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),mul_assoc]
  calc
    _ ≤ (A*Real.sqrt X)*Real.log X := mul_le_mul_of_nonneg_right he hl.le
    _ ≤ (A*Real.sqrt X)*((c/A)*Real.sqrt X) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = c*(X:ℝ) := by
      have hsx := Real.sq_sqrt (Nat.cast_nonneg X : 0 ≤ (X:ℝ))
      calc
        _ = c*(Real.sqrt X)^2 := by field_simp
        _ = _ := by rw [hsx]

/-- Uniform in the width, a lower bound for the summed Mangoldt rows gives the
corresponding mean lower bound for the number of central prime pairs. -/
theorem mellin_prime_pair_mean_of_mangoldt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, H ≤ X →
      c*(X:ℝ)*H/Real.log X ≤
        ∑ p ∈ mellinCentralPrimes X, ∑ q ∈ Ioc (X-p) (X-p+H), vonMangoldt q →
      (c/4)*(X:ℝ)*H/(Real.log X)^2 ≤
        ∑ Y ∈ Ioc X (X+H), (((mellinCentralPrimes X).filter fun p => (Y-p).Prime).card:ℝ) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),mellin_prime_power_error_eventually (half_pos hc)]
    with X hX herr
  intro H hHX hm
  have hxr : (2:ℝ)≤X := by exact_mod_cast hX
  have hx : (0:ℝ)<X := by linarith
  have hl : 0<Real.log X := Real.log_pos (by linarith)
  have hlog : Real.log (2*(X:ℝ)) ≤ 2*Real.log X := by
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hxr]
  have hP : ∀ p ∈ mellinCentralPrimes X, p ≤ X := by
    intro p hp
    have hb := (mellin_mem_central_primes hp).2.2
    exact_mod_cast (show (p:ℝ) ≤ X by linarith)
  let R := ∑ Y ∈ Ioc X (X+H), (((mellinCentralPrimes X).filter fun p => (Y-p).Prime).card:ℝ)
  have hR : 0 ≤ R := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h := hm.trans (mellin_rows_to_prime_pairs _ hHX hP)
  change _ ≤ R*Real.log (2*↑X) + _ at h
  have hb := h.trans (add_le_add (mul_le_mul_of_nonneg_left hlog hR)
    (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg H)))
  have ha : c*(X:ℝ)*H/Real.log X ≤ R*(2*Real.log X) + (H:ℝ)*((c/2)*X/Real.log X) := hb
  apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
  change _ ≤ R * _
  have he := (div_le_iff₀ hl).mp ha
  field_simp at he
  nlinarith only [he]

end GoldbachBridge.GRHTransfer
