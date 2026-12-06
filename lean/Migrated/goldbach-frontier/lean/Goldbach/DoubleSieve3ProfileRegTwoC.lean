import Goldbach.DoubleSieve3ProfileRegTwoB

/-! # DS3 · A2r: `ds3_rho_regular2` (two-fold twin of `RegFiveC`)

With `Δ(y) = ds3Cont2 y - ds3Cont2 (y-1) = ∫_Z^x Dn y`:
`0 ≤ Δ ≤ (528 / log Z) I` and `Σ |Δ(m+2) - Δ(m+1)| ≤ (2103 · 528 / log Z) I`, where
`I = ∫_Z^x dt/(t log t) = log (log x / log Z) ≤ 131/17`; the trapezoid is `1024/x`-Lipschitz.
Multiplying by `log x / 2` (`log x ≤ (131/17) log Z`) gives constants independent of `X`. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace Ds3Reg2

open Ds3Reg

lemma rho_eq (τ : DSTable) (hτ : ds3TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    (n : ℕ) :
    ds3Rho2 τ X n = Real.log (x X) / 2 * dsRw X n * ∫ t in zR2 X..x X, Dn τ X n t := by
  unfold ds3Rho2
  rw [ds3Cont2_sub τ hτ hZ hZx]

end Ds3Reg2

open Ds3Reg Ds3Reg2

/-- Profile regularity of the two-prime part `ds3Rho2`. -/
theorem ds3_rho_regular2_of : ds3_rho_regular2 := by
  refine ⟨10 ^ 10, by norm_num, fun τ hτ => ⟨16, by norm_num, fun X hX => ?_⟩⟩
  obtain ⟨hZ, hZx, hx, -⟩ := zR2_facts hX
  obtain ⟨hI0, hI, hr⟩ := I_bounds hX
  have hx0 : 0 < x X := by linarith
  set I := ∫ t in zR2 X..x X, ilg t with hIdef
  set c := Real.log (x X) / 2 with hcdef
  have hc0 : 0 ≤ c := div_nonneg (Real.log_nonneg hx.le) (by norm_num)
  have l := logZ_pos hZ
  set B := 528 / Real.log (zR2 X) * I with hB
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (div_nonneg (by norm_num) l.le) hI0
  have hcB : c * B ≤ 528 / 2 * (131 / 17) * (131 / 17) := by
    have e : c * B = 528 / 2 * (Real.log (x X) / Real.log (zR2 X)) * I := by
      rw [hcdef, hB]; ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hI hI0 (by norm_num)
  -- size of `ρ`
  have hsize : ∀ n : ℕ, 0 ≤ ds3Rho2 τ X n ∧ ds3Rho2 τ X n ≤ c * B := by
    intro n
    by_cases hw : dsRw X n = 0
    · unfold ds3Rho2; rw [hw]; simp only [mul_zero, zero_mul, le_refl, true_and]
      positivity
    · obtain ⟨h1, -⟩ := DsM1.dsRw_support (by omega) hw
      have hx16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
      have hn : (1 : ℝ) ≤ n := by
        have : (3 : ℝ) < n := by linarith
        linarith
      obtain ⟨d0, d1⟩ := delta_bounds hτ hZ hZx hn
      rw [rho_eq τ hτ hZ hZx]
      have w0 := DsM1.dsRw_nonneg X n
      have w1 := DsM1.dsRw_le_one X n
      constructor
      · positivity
      · calc c * dsRw X n * (∫ t in zR2 X..x X, Dn τ X n t) ≤ c * 1 * B := by gcongr
          _ = c * B := by ring
  refine ⟨fun n => ⟨(hsize n).1, (hsize n).2.trans (hcB.trans (by norm_num)), fun h => ?_⟩, ?_⟩
  · have hw : dsRw X n ≠ 0 := by
      intro h0; apply h; unfold ds3Rho2; rw [h0]; ring
    obtain ⟨h1, h2⟩ := DsM1.dsRw_support (by omega) hw
    have hx16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
    constructor
    · by_contra hle
      have : n ≤ X / 8 := not_lt.mp hle
      have h8 : (n : ℝ) * 8 ≤ x X := by
        have : n * 8 ≤ X := by omega
        unfold x
        exact_mod_cast this
      linarith
    · by_contra hle
      have : X + 1 ≤ n := by omega
      have h8 : x X + 1 ≤ (n : ℝ) := by
        unfold x
        exact_mod_cast this
      linarith
  · -- variation
    rw [sum_Icc_one_eq (fun n => |ds3Rho2 τ X (n + 1) - ds3Rho2 τ X n|)]
    have hstep : ∀ m : ℕ, |ds3Rho2 τ X (m + 1 + 1) - ds3Rho2 τ X (m + 1)| ≤
        c * (1024 / x X * B) + c * |(∫ t in zR2 X..x X, Dn τ X ((m : ℝ) + 2) t) -
          ∫ t in zR2 X..x X, Dn τ X ((m : ℝ) + 1) t| := by
      intro m
      have e2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have e1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [rho_eq τ hτ hZ hZx, rho_eq τ hτ hZ hZx, e2, e1]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hm2 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      obtain ⟨a0, a1⟩ := delta_bounds hτ hZ hZx hm2
      set D2 := ∫ t in zR2 X..x X, Dn τ X ((m : ℝ) + 2) t
      set D1 := ∫ t in zR2 X..x X, Dn τ X ((m : ℝ) + 1) t
      set w2 := dsRw X ((m : ℝ) + 2)
      set w1 := dsRw X ((m : ℝ) + 1)
      have hw : |w2 - w1| ≤ 1024 / x X := by
        have := dsRw_lip X hx0 ((m : ℝ) + 2) ((m : ℝ) + 1)
        rw [show (m : ℝ) + 2 - ((m : ℝ) + 1) = 1 by ring, abs_one, mul_one] at this
        exact this
      have w0 : 0 ≤ w1 := DsM1.dsRw_nonneg X _
      have w1' : w1 ≤ 1 := DsM1.dsRw_le_one X _
      have e : c * w2 * D2 - c * w1 * D1 = c * ((w2 - w1) * D2 + w1 * (D2 - D1)) := by ring
      rw [e, abs_mul, abs_of_nonneg hc0, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      calc |(w2 - w1) * D2 + w1 * (D2 - D1)| ≤ |w2 - w1| * D2 + w1 * |D2 - D1| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg w0]
        _ ≤ 1024 / x X * B + 1 * |D2 - D1| := by
            gcongr
        _ = _ := by rw [one_mul]
    have hvar := delta_var hτ hx hZ hZx (Y X)
    have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
    calc ∑ m ∈ range (Y X), |ds3Rho2 τ X (m + 1 + 1) - ds3Rho2 τ X (m + 1)| ≤
          ∑ m ∈ range (Y X), (c * (1024 / x X * B) + c * |(∫ t in zR2 X..x X,
            Dn τ X ((m : ℝ) + 2) t) - ∫ t in zR2 X..x X, Dn τ X ((m : ℝ) + 1) t|) :=
          sum_le_sum fun m _ => hstep m
      _ = (Y X : ℝ) * (c * (1024 / x X * B)) + c * ∑ m ∈ range (Y X),
            |(∫ t in zR2 X..x X, Dn τ X ((m : ℝ) + 2) t) -
              ∫ t in zR2 X..x X, Dn τ X ((m : ℝ) + 1) t| := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
      _ ≤ (Y X : ℝ) * (c * (1024 / x X * B)) + c * (2103 * 528 / Real.log (zR2 X) * I) := by
          gcongr
      _ = 2048 * (c * B) + 2103 * (c * B) := by
          rw [hY, hB]; field_simp; ring
      _ ≤ 2048 * (528 / 2 * (131 / 17) * (131 / 17)) +
            2103 * (528 / 2 * (131 / 17) * (131 / 17)) := by
          gcongr
      _ ≤ 10 ^ 10 := by norm_num

end

end Goldbach
