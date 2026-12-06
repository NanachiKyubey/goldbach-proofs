import Goldbach.Linnik5AssemblyAuxSigned
import Goldbach.LinnikAssemblyAuxModel

/-!
# Module 5H, part 5: the model main term and the mixed terms for five powers

* `Lk5H.model_main_of_inputs`: at each target `n = N - powSum t` (`k ≤ 5`) the model count is
  `(n - 1) 𝔖_R(n) + O(W²)` (`GeneralTargets.model_count_approx_sub_one`), the truncated series
  is uniformly close to the full one (`lk_arithmetic`), and replacing `n - 1` by `N` costs
  `(powSum t + 1) 𝔖(n) ≤ (5 · 2^ℓ + 1) · O(log N) = o(N)` by the cutoff (`lk_cutoff`).
  The targets are positive and even because `powSum t ≤ 5 · 2^ℓ ≤ 5N/16`.
* `lk5_mixed_of`: each mixed coefficient is `O(X^{5/6} L⁴)` by `ps_mixed_coefficient_of`.
Summing `ℓ^k` ordered tuples with the signed powers of `ℓ` keeps both errors `o(N ℓ⁵)`;
the signed sum costs `1 + c ≤ 2`. The K = 4 helpers of `LinnikAssembly` are reused.
-/

namespace Goldbach

open Finset Filter Linnik Linnik5 LinnikAssembly

namespace Lk5H

/-- Pure arithmetic for the cost of changing the length from `n - 1` to `N`, five powers. -/
lemma shift_cost5_le {P K lg Lx N δ s S : ℝ} (hP0 : 0 ≤ P) (hK0 : 0 ≤ K) (hδ : 0 < δ)
    (hlg1 : 1 ≤ lg) (hL : Lx = 1 + lg) (hPN : P * (16 * lg ^ 2) ≤ N)
    (hKlg : 4 * K ≤ δ * lg) (hKL : 6 * (K * Lx) ≤ δ * N) (hs : s ≤ 5 * P)
    (hS : |S| ≤ K * Lx) :
    (s + 1) * |S| ≤ δ * N / 3 := by
  have hlg0 : 0 ≤ lg := by linarith
  have hSabs := abs_nonneg S
  have hKL0 : 0 ≤ K * Lx := by rw [hL]; positivity
  have hN0 : 0 ≤ N := le_trans (by positivity) hPN
  have hδN : 0 ≤ δ * N := mul_nonneg hδ.le hN0
  have hstep1 : (s + 1) * |S| ≤ (5 * P + 1) * (K * Lx) :=
    mul_le_mul (by linarith) hS hSabs (by positivity)
  have hstep2 : 5 * P * (K * Lx) ≤ 5 * (δ * N) / 32 := by
    rw [hL]
    have h1 : 5 * P * (K * (1 + lg)) ≤ 10 * P * K * lg := by
      nlinarith [mul_nonneg hP0 hK0]
    have h2 : 10 * P * K * lg ≤ 10 * P * (δ * lg / 4) * lg := by
      have hK' : K ≤ δ * lg / 4 := by linarith
      have h8 : 0 ≤ 10 * P := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK' h8) hlg0
    have h3 : 10 * P * (δ * lg / 4) * lg = 5 * δ / 32 * (P * (16 * lg ^ 2)) := by ring
    have h4 : 5 * δ / 32 * (P * (16 * lg ^ 2)) ≤ 5 * δ / 32 * N :=
      mul_le_mul_of_nonneg_left hPN (by positivity)
    have h5 : 5 * δ / 32 * N = 5 * (δ * N) / 32 := by ring
    linarith
  -- `5/32 + 1/6 = 31/96 < 1/3`
  linarith

/-- The target `N - powSum t` (`k ≤ 5`) is positive and even once `2^ℓ ≤ N / (16 log² N)`. -/
lemma target_facts5 {X k : ℕ} (hk : k ≤ 5) (t : Fin k → Fin (ell (Y X))) (hX2 : 2 ≤ X)
    (hlg1 : 1 ≤ Real.log (Y X : ℝ))
    (hP : (2 : ℝ) ^ ell (Y X) * (16 * Real.log (Y X : ℝ) ^ 2) ≤ (Y X : ℝ)) :
    (powSum t : ℝ) ≤ 5 * (2 : ℝ) ^ ell (Y X) ∧ powSum t < Y X ∧ Even (Y X - powSum t) := by
  have hpow0 : (0 : ℝ) < (2 : ℝ) ^ ell (Y X) := pow_pos two_pos _
  have hs : (powSum t : ℝ) ≤ 5 * (2 : ℝ) ^ ell (Y X) := by
    have h' : (powSum t : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ ell (Y X) := by exact_mod_cast powSum_le t
    have hk' : (k : ℝ) ≤ 5 := by exact_mod_cast hk
    nlinarith
  have hsN : (powSum t : ℝ) ≤ 5 * (Y X : ℝ) / 16 := by
    have hsq : 1 ≤ Real.log (Y X : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq hpow0.le
    nlinarith
  have hY0 : (0 : ℝ) < (Y X : ℝ) := by
    have : 0 < Y X := by unfold Y; omega
    exact_mod_cast this
  have hslt : powSum t < Y X := by
    have : (powSum t : ℝ) < (Y X : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hs, hslt, ?_⟩
  obtain ⟨a, ha⟩ := powSum_even t
  have hY : Y X = 2 * X := rfl
  exact ⟨X - a, by omega⟩

/-- The per-target estimate at one admissible `X`, for tuples of length at most five. -/
lemma model_target5_at {X : ℕ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hpartial : ∀ t : ℕ, 1 ≤ t → ∑ d ∈ Icc 1 t, hWeight d ≤ C * (1 + Real.log t))
    (hX2 : 2 ≤ X)
    (h1 : (2 : ℝ) ^ ell (Y X) ≤ (Y X : ℝ) / (16 * Real.log (Y X : ℝ) ^ 2))
    (hlg1 : 1 ≤ Real.log (Y X : ℝ))
    (hKlg : 4 * (2 * |C₂| * C) ≤ δ * Real.log (Y X : ℝ))
    (hW : weightTotal (Q₀ X) ^ 2 ≤ δ * (Y X : ℝ) / 3)
    (hKL : 6 * ((2 * |C₂| * C) * L X) ≤ δ * (Y X : ℝ))
    (h5 : ∀ n : ℕ, 0 < n → n ≤ Y X → Even n → |singularTrunc (Q₀ X) n - series n| ≤ δ / 3)
    {k : ℕ} (hk : k ≤ 5) (t : Fin k → Fin (ell (Y X))) :
    |(addCount (g X) (g X) (Y X) (Y X - powSum t)).re -
      2 * C₂ * (Y X : ℝ) * localMass (Y X - powSum t)| ≤ δ * (Y X : ℝ) := by
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  have hL : L X = 1 + Real.log (Y X : ℝ) := by rw [hN]; rfl
  have hP : (2 : ℝ) ^ ell (Y X) * (16 * Real.log (Y X : ℝ) ^ 2) ≤ (Y X : ℝ) := by
    have hden : 0 < 16 * Real.log (Y X : ℝ) ^ 2 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 2)
    exact (le_div_iff₀ hden).mp h1
  obtain ⟨hs, hslt, hneven⟩ := target_facts5 hk t hX2 hlg1 hP
  have hn1 : 1 ≤ Y X - powSum t := by omega
  have hnN : Y X - powSum t ≤ Y X := Nat.sub_le _ _
  have hn_cast : ((Y X - powSum t : ℕ) : ℝ) = (Y X : ℝ) - (powSum t : ℝ) := by
    rw [Nat.cast_sub hslt.le]
  have hn2x : ((Y X - powSum t : ℕ) : ℝ) ≤ 2 * x X := by
    have : ((Y X - powSum t : ℕ) : ℝ) ≤ (Y X : ℝ) := by exact_mod_cast hnN
    linarith
  have hA : |(addCount (g X) (g X) (Y X) (Y X - powSum t)).re -
      (((Y X - powSum t : ℕ) : ℝ) - 1) * singularTrunc (Q₀ X) (Y X - powSum t)| ≤
        weightTotal (Q₀ X) ^ 2 := GeneralTargets.model_count_approx_sub_one hn1 hnN
  have hS := series_abs_le (X := X) hC hpartial hn1 hn2x
  have hT := h5 _ (by omega) hnN hneven
  have hser : series (Y X - powSum t) = 2 * C₂ * localMass (Y X - powSum t) := by
    unfold series
    rw [if_pos ⟨by omega, hneven⟩]
  have hshift : ((powSum t : ℝ) + 1) * |series (Y X - powSum t)| ≤ δ * (Y X : ℝ) / 3 :=
    shift_cost5_le (P := (2 : ℝ) ^ ell (Y X)) (K := 2 * |C₂| * C) (lg := Real.log (Y X : ℝ))
      (Lx := L X) (pow_nonneg zero_le_two _) (by positivity) hδ hlg1 hL hP hKlg hKL hs hS
  have hmid : |(((Y X - powSum t : ℕ) : ℝ) - 1) *
      (singularTrunc (Q₀ X) (Y X - powSum t) - series (Y X - powSum t))| ≤
        δ * (Y X : ℝ) / 3 := by
    rw [abs_mul]
    have hn1' : (1 : ℝ) ≤ ((Y X - powSum t : ℕ) : ℝ) := by exact_mod_cast hn1
    have hnN' : ((Y X - powSum t : ℕ) : ℝ) ≤ (Y X : ℝ) := by exact_mod_cast hnN
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((Y X - powSum t : ℕ) : ℝ) - 1)]
    have hY0 : (0 : ℝ) ≤ (Y X : ℝ) := Nat.cast_nonneg _
    calc (((Y X - powSum t : ℕ) : ℝ) - 1) *
          |singularTrunc (Q₀ X) (Y X - powSum t) - series (Y X - powSum t)|
        ≤ (Y X : ℝ) * (δ / 3) := mul_le_mul (by linarith) hT (abs_nonneg _) hY0
      _ = δ * (Y X : ℝ) / 3 := by ring
  have hlast : |(-((powSum t : ℝ) + 1)) * series (Y X - powSum t)| ≤ δ * (Y X : ℝ) / 3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (powSum t : ℝ) + 1)]
    exact hshift
  have hsplit : (addCount (g X) (g X) (Y X) (Y X - powSum t)).re -
      2 * C₂ * (Y X : ℝ) * localMass (Y X - powSum t) =
      ((addCount (g X) (g X) (Y X) (Y X - powSum t)).re -
          (((Y X - powSum t : ℕ) : ℝ) - 1) * singularTrunc (Q₀ X) (Y X - powSum t)) +
        (((Y X - powSum t : ℕ) : ℝ) - 1) *
          (singularTrunc (Q₀ X) (Y X - powSum t) - series (Y X - powSum t)) +
        (-((powSum t : ℝ) + 1)) * series (Y X - powSum t) := by
    rw [hser, hn_cast]
    ring
  rw [hsplit]
  have := three_term_le (hA.trans hW) hmid hlast
  linarith

/-- The uniform per-target estimate for the model-model coefficient, `k ≤ 5`. -/
lemma model_target5 (harith : lk_arithmetic) (hcut : lk_cutoff) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, k ≤ 5 → ∀ t : Fin k → Fin (ell (Y X)),
      |(addCount (g X) (g X) (Y X) (Y X - powSum t)).re -
        2 * C₂ * (Y X : ℝ) * localMass (Y X - powSum t)| ≤ δ * (Y X : ℝ) := by
  obtain ⟨-, ⟨C, hC, hpartial⟩, happrox⟩ := harith
  have hK0 : 0 ≤ 2 * |C₂| * C := by positivity
  obtain ⟨X₃, -, hX₃⟩ := ps_log_budget_of (27 / (2 * δ)) (1 / 3) 4 (by norm_num)
  obtain ⟨X₄, -, hX₄⟩ := ps_log_budget_of (3 * (2 * |C₂| * C) / δ) 1 1 (by norm_num)
  filter_upwards [tendsto_Y.eventually hcut.2.2.1,
    eventually_log_Y_ge (max 1 (4 * (2 * |C₂| * C) / δ)),
    happrox (δ / 3) (by positivity), eventually_ge_atTop X₃, eventually_ge_atTop X₄,
    eventually_ge_atTop 2] with X h1 h2 h5 h3 h4 hX2
  intro k hk t
  have hlg1 : 1 ≤ Real.log (Y X : ℝ) := le_trans (le_max_left _ _) h2
  have hKlg : 4 * (2 * |C₂| * C) ≤ δ * Real.log (Y X : ℝ) := by
    have := le_trans (le_max_right _ _) h2
    rw [div_le_iff₀ hδ] at this
    linarith
  have hW := weight_sq_small hδ (by omega) (hX₃ X h3)
  have hKL : 6 * ((2 * |C₂| * C) * L X) ≤ δ * (Y X : ℝ) := by
    have h4' := hX₄ X h4
    rw [pow_one, Real.rpow_one,
      abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hK0) hδ.le), div_mul_eq_mul_div,
      div_le_iff₀ hδ] at h4'
    rw [PowerSavingGap.cast_Y X]
    linarith
  exact model_target5_at hδ hC hpartial hX2 h1 hlg1 hKlg hW hKL h5 hk t

/-- The signed model contribution for five powers, from `lk_arithmetic` and `lk_cutoff`. -/
theorem model_main_of_inputs (harith : lk_arithmetic) (hcut : lk_cutoff) : lk5_model_main := by
  intro ε hε
  filter_upwards [model_target5 harith hcut (half_pos hε),
    tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1)] with X hX hl
  dsimp only
  have hl0 : ((ell (Y X) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show ell (Y X) ≠ 0 by omega)
  have hmean : scale5 (Y X) * (2 * C₂ * signedMean5 (Y X)) =
      2 * C₂ * (Y X : ℝ) * signed5 (ell (Y X)) (fun k => tuples (Y X) k localMass) := by
    simp only [scale5, signedMean5, meanSeries, signed5]
    field_simp
  have hid : signed5 (ell (Y X)) (pieceCount (g X) (g X) (Y X)) -
      scale5 (Y X) * (2 * C₂ * signedMean5 (Y X)) =
      signed5 (ell (Y X)) (fun k => tuples (Y X) k
        (fun n => (addCount (g X) (g X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n)) := by
    rw [signed5_sub_mul, hmean]
    rfl
  rw [hid]
  have hb := abs_signed5_tuples_le (N := Y X)
    (v := fun n => (addCount (g X) (g X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n)
    (B := ε / 2 * (Y X : ℝ)) (fun k hk t => hX k hk t)
  have hpos : 0 ≤ ((ell (Y X) : ℕ) : ℝ) ^ 5 * (ε / 2 * (Y X : ℝ)) := by positivity
  calc _ ≤ (1 + coeff3) * (((ell (Y X) : ℕ) : ℝ) ^ 5 * (ε / 2 * (Y X : ℝ))) := hb
    _ ≤ 2 * (((ell (Y X) : ℕ) : ℝ) ^ 5 * (ε / 2 * (Y X : ℝ))) :=
        mul_le_mul_of_nonneg_right one_add_coeff3_le hpos
    _ = ε * scale5 (Y X) := by unfold scale5; ring

end Lk5H

open Lk5H

/-- The signed mixed contribution is `o(N ℓ⁵)` under GRH. -/
theorem lk5_mixed_of : lk5_mixed := by
  intro H ε hε
  obtain ⟨C, hC, hmix⟩ := ps_mixed_coefficient_of H
  have hδ : 0 < ε / 2 := half_pos hε
  obtain ⟨X₀, -, hX₀⟩ := ps_log_budget_of ((3 * C + 9) / (2 * (ε / 2))) (1 / 6) 4 (by norm_num)
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 3] with X hX₀' hX3
  dsimp only
  have hx1 : 1 ≤ x X := PowerSavingShell.one_le_x (by omega)
  have hx0 : 0 < x X := by linarith
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  have hL1 : 1 ≤ L X := PowerSavingShell.one_le_L (by omega)
  have hbudget := hX₀ X hX₀'
  rw [abs_of_pos (by positivity : (0 : ℝ) < (3 * C + 9) / (2 * (ε / 2)))] at hbudget
  have h39 : (3 * C + 9) * L X ^ 4 ≤ 2 * (ε / 2) * x X ^ (1 / 6 : ℝ) := by
    have := hbudget
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    linarith
  have htarget : ∀ n : ℕ, n ≤ Y X →
      |(addCount (f X) (g X) (Y X) n).re| ≤ ε / 2 * (Y X : ℝ) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have h0 : addCount (f X) (g X) (Y X) 0 = 0 := by
        unfold addCount
        apply sum_eq_zero
        intro m hm
        simp at hm
      rw [h0, Complex.zero_re, abs_zero]
      positivity
    · have h := hmix X n hX3 hn1 hn
      have hW := weightTotal_le (X := X) (by omega)
      have hW0 := weightTotal_nonneg (Q₀ X)
      change ‖addCount (f X) (g X) (Y X) n‖ ≤
        weightTotal (Q₀ X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q₀ X)) at h
      have hsq : Real.sqrt (x X) = x X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have h56 : x X ^ (1 / 3 : ℝ) * x X ^ (1 / 2 : ℝ) = x X ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
      have h23 : x X ^ (1 / 3 : ℝ) * x X ^ (1 / 3 : ℝ) ≤ x X ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hT0 : 0 ≤ x X ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
      have hU0 : 0 ≤ x X ^ (5 / 6 : ℝ) := Real.rpow_nonneg hx0.le _
      have hsqrt0 : 0 ≤ Real.sqrt (x X) := Real.sqrt_nonneg _
      have hL0 : 0 ≤ L X := by linarith
      -- `W (C √x L² + W) ≤ (3C + 9) x^{5/6} L⁴`
      have hbound : weightTotal (Q₀ X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q₀ X)) ≤
          (3 * C + 9) * x X ^ (5 / 6 : ℝ) * L X ^ 4 := by
        have hinner : C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q₀ X) ≤
            C * Real.sqrt (x X) * L X ^ 2 + 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2 := by linarith
        have hinner0 : 0 ≤ C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q₀ X) := by positivity
        calc weightTotal (Q₀ X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q₀ X))
            ≤ (3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) *
                (C * Real.sqrt (x X) * L X ^ 2 + 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) :=
              mul_le_mul hW hinner hinner0 (by positivity)
          _ = 3 * C * (x X ^ (1 / 3 : ℝ) * x X ^ (1 / 2 : ℝ)) * L X ^ 4 +
                9 * (x X ^ (1 / 3 : ℝ) * x X ^ (1 / 3 : ℝ)) * L X ^ 4 := by rw [hsq]; ring
          _ ≤ 3 * C * x X ^ (5 / 6 : ℝ) * L X ^ 4 + 9 * x X ^ (5 / 6 : ℝ) * L X ^ 4 := by
              rw [h56]
              gcongr
          _ = (3 * C + 9) * x X ^ (5 / 6 : ℝ) * L X ^ 4 := by ring
      have hfinal : (3 * C + 9) * x X ^ (5 / 6 : ℝ) * L X ^ 4 ≤ ε / 2 * (Y X : ℝ) := by
        have := mul_le_mul_of_nonneg_left h39 hU0
        have h16 : x X ^ (5 / 6 : ℝ) * x X ^ (1 / 6 : ℝ) = x X := by
          rw [← Real.rpow_add hx0]
          norm_num
        rw [hN]
        nlinarith
      calc |(addCount (f X) (g X) (Y X) n).re| ≤ ‖addCount (f X) (g X) (Y X) n‖ :=
            Complex.abs_re_le_norm _
        _ ≤ _ := h.trans (hbound.trans hfinal)
  have hb := abs_signed5_tuples_le (N := Y X)
    (v := fun n => (addCount (f X) (g X) (Y X) n).re)
    (B := ε / 2 * (Y X : ℝ)) (fun k hk t => htarget _ (Nat.sub_le _ _))
  have hpos : 0 ≤ ((ell (Y X) : ℕ) : ℝ) ^ 5 * (ε / 2 * (Y X : ℝ)) := by positivity
  calc |signed5 (ell (Y X)) (pieceCount (f X) (g X) (Y X))|
      ≤ (1 + coeff3) * (((ell (Y X) : ℕ) : ℝ) ^ 5 * (ε / 2 * (Y X : ℝ))) := hb
    _ ≤ 2 * (((ell (Y X) : ℕ) : ℝ) ^ 5 * (ε / 2 * (Y X : ℝ))) :=
        mul_le_mul_of_nonneg_right one_add_coeff3_le hpos
    _ = ε * scale5 (Y X) := by unfold scale5; ring

end Goldbach
