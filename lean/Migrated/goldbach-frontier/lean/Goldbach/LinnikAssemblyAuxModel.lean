import Goldbach.LinnikAssemblyAuxSigned
import Goldbach.GeneralModel
import Goldbach.PowerSavingGap
import Goldbach.PowerSavingElementary
import Goldbach.PowerSavingShellAuxArc

/-!
# Module H, part 6: the model main term and the mixed terms

* `lk_model_main_of`: at each target `n = N - powSum t` the model count is
  `(n - 1) 𝔖_R(n) + O(W²)` (`GeneralTargets.model_count_approx_sub_one`), the truncated series
  is uniformly close to the full one (`lk_arithmetic`), and replacing `n - 1` by `N` costs
  `(powSum t + 1) 𝔖(n) ≪ 2^ℓ log N = o(N)` by the cutoff (`lk_cutoff`).
* `lk_mixed_of`: each mixed coefficient is `O(X^{5/6} L⁴)` by `ps_mixed_coefficient_of`.
Summing `ℓ^j` ordered tuples with the signed powers of `ℓ` keeps both errors `o(N ℓ⁴)`.
-/

namespace Goldbach

open Finset Filter Linnik

namespace LinnikAssembly

lemma weightTotal_nonneg (R : ℕ) : 0 ≤ weightTotal R :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- The total model weight at the cube-root cutoff. -/
lemma weightTotal_le {X : ℕ} (hX : 1 ≤ X) :
    weightTotal (Q₀ X) ≤ 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2 := by
  have hQpos := PowerSavingShell.cutoff_pos hX
  obtain ⟨-, htotal⟩ := ps_model_weights_of (Q₀ X) hQpos
  have hx1 : 1 ≤ x X := PowerSavingShell.one_le_x hX
  have hQ : (Q₀ X : ℝ) ≤ x X ^ (1 / 3 : ℝ) := PowerSavingShell.cutoff_le X
  have hroot : x X ^ (1 / 3 : ℝ) ≤ x X := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hQ2 : (Q₀ X : ℝ) ≤ 2 * x X := by linarith
  have hlog := PowerSavingShell.one_add_log_le_L hQpos hQ2
  have hlog0 : 0 ≤ 1 + Real.log (Q₀ X) := by
    have := Real.log_natCast_nonneg (Q₀ X)
    linarith
  have hB : weightBound (Q₀ X) ≤ 3 * L X ^ 2 := by
    unfold weightBound
    have := pow_le_pow_left₀ hlog0 hlog 2
    linarith
  have hB0 : 0 ≤ weightBound (Q₀ X) := by unfold weightBound; positivity
  calc weightTotal (Q₀ X) ≤ (Q₀ X : ℝ) * weightBound (Q₀ X) := htotal
    _ ≤ x X ^ (1 / 3 : ℝ) * (3 * L X ^ 2) :=
        mul_le_mul hQ hB hB0 (Real.rpow_nonneg (by linarith) _)
    _ = 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2 := by ring

lemma weightTotal_sq_le {X : ℕ} (hX : 1 ≤ X) :
    weightTotal (Q₀ X) ^ 2 ≤ 9 * x X ^ (2 / 3 : ℝ) * L X ^ 4 := by
  have hx0 : 0 ≤ x X := by unfold x; positivity
  have h := pow_le_pow_left₀ (weightTotal_nonneg _) (weightTotal_le hX) 2
  have hT : (x X ^ (1 / 3 : ℝ)) ^ 2 = x X ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  calc weightTotal (Q₀ X) ^ 2 ≤ (3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) ^ 2 := h
    _ = 9 * (x X ^ (1 / 3 : ℝ)) ^ 2 * L X ^ 4 := by ring
    _ = 9 * x X ^ (2 / 3 : ℝ) * L X ^ 4 := by rw [hT]

/-- Pure arithmetic for the cost of changing the length from `n - 1` to `N`. -/
lemma shift_cost_le {P K lg Lx N δ s S : ℝ} (hP0 : 0 ≤ P) (hK0 : 0 ≤ K) (hδ : 0 < δ)
    (hlg1 : 1 ≤ lg) (hL : Lx = 1 + lg) (hPN : P * (16 * lg ^ 2) ≤ N)
    (hKlg : 3 * K ≤ δ * lg) (hKL : 6 * (K * Lx) ≤ δ * N) (hs : s ≤ 4 * P)
    (hS : |S| ≤ K * Lx) :
    (s + 1) * |S| ≤ δ * N / 3 := by
  have hlg0 : 0 ≤ lg := by linarith
  have hSabs := abs_nonneg S
  have hKL0 : 0 ≤ K * Lx := by rw [hL]; positivity
  have hstep1 : (s + 1) * |S| ≤ (4 * P + 1) * (K * Lx) :=
    mul_le_mul (by linarith) hS hSabs (by positivity)
  have hstep2 : 4 * P * (K * Lx) ≤ δ * N / 6 := by
    rw [hL]
    have h1 : 4 * P * (K * (1 + lg)) ≤ 8 * P * K * lg := by
      nlinarith [mul_nonneg hP0 hK0]
    have h2 : 8 * P * K * lg ≤ 8 * P * (δ * lg / 3) * lg := by
      have hK' : K ≤ δ * lg / 3 := by linarith
      have h8 : 0 ≤ 8 * P := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK' h8) hlg0
    have h3 : 8 * P * (δ * lg / 3) * lg = δ / 6 * (P * (16 * lg ^ 2)) := by ring
    have h4 : δ / 6 * (P * (16 * lg ^ 2)) ≤ δ / 6 * N :=
      mul_le_mul_of_nonneg_left hPN (by positivity)
    linarith
  linarith

lemma three_term_le {a b c A B C' : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C') :
    |a + b + c| ≤ A + B + C' := by
  calc |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ |a| + |b| + |c| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ A + B + C' := by linarith

/-- The squared total weight is at most `δ N / 3` once `27/(2δ) L⁴ ≤ X^{1/3}`. -/
lemma weight_sq_small {X : ℕ} {δ : ℝ} (hδ : 0 < δ) (hX : 1 ≤ X)
    (h : |27 / (2 * δ)| * L X ^ 4 ≤ x X ^ (1 / 3 : ℝ)) :
    weightTotal (Q₀ X) ^ 2 ≤ δ * (Y X : ℝ) / 3 := by
  have hx0 : 0 < x X := by
    have := PowerSavingShell.one_le_x hX
    linarith
  have hW' := weightTotal_sq_le hX
  rw [abs_of_pos (by positivity : (0 : ℝ) < 27 / (2 * δ))] at h
  have h27 : 27 * L X ^ 4 ≤ 2 * δ * x X ^ (1 / 3 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    linarith
  have hTT : x X ^ (2 / 3 : ℝ) * x X ^ (1 / 3 : ℝ) = x X := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hT0 : 0 ≤ x X ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have hmul := mul_le_mul_of_nonneg_left h27 hT0
  rw [PowerSavingGap.cast_Y X]
  nlinarith

/-- The full series at a positive target is at most `2 |C₂| C L`. -/
lemma series_abs_le {X n : ℕ} {C : ℝ} (hC : 0 < C)
    (hpartial : ∀ t : ℕ, 1 ≤ t → ∑ d ∈ Icc 1 t, hWeight d ≤ C * (1 + Real.log t))
    (hn1 : 1 ≤ n) (hn2x : (n : ℝ) ≤ 2 * x X) :
    |series n| ≤ 2 * |C₂| * C * L X := by
  have hLM : localMass n ≤ C * L X := by
    calc localMass n ≤ ∑ d ∈ Icc 1 n, hWeight d := localMass_le_sum (by omega)
      _ ≤ C * (1 + Real.log n) := hpartial n hn1
      _ ≤ C * L X := mul_le_mul_of_nonneg_left
          (PowerSavingShell.one_add_log_le_L (by omega) hn2x) hC.le
  have hpos : 0 ≤ 2 * |C₂| * C * L X := by
    have := localMass_nonneg n
    have h2 : (0 : ℝ) ≤ 2 * |C₂| := by positivity
    nlinarith
  unfold series
  split_ifs
  · rw [abs_mul, abs_mul, abs_of_nonneg (localMass_nonneg n),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left hLM
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg C₂))
    linarith
  · rw [abs_zero]
    exact hpos

/-- The target `N - powSum t` is positive and even once `2^ℓ ≤ N / (16 log² N)`. -/
lemma target_facts {X k : ℕ} (hk : k ≤ 4) (t : Fin k → Fin (ell (Y X))) (hX2 : 2 ≤ X)
    (hlg1 : 1 ≤ Real.log (Y X : ℝ))
    (hP : (2 : ℝ) ^ ell (Y X) * (16 * Real.log (Y X : ℝ) ^ 2) ≤ (Y X : ℝ)) :
    (powSum t : ℝ) ≤ 4 * (2 : ℝ) ^ ell (Y X) ∧ powSum t < Y X ∧ Even (Y X - powSum t) := by
  have hpow0 : (0 : ℝ) < (2 : ℝ) ^ ell (Y X) := pow_pos two_pos _
  have hs : (powSum t : ℝ) ≤ 4 * (2 : ℝ) ^ ell (Y X) := by
    have h' : (powSum t : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ ell (Y X) := by exact_mod_cast powSum_le t
    have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    nlinarith
  have hsN : (powSum t : ℝ) ≤ (Y X : ℝ) / 4 := by
    have hsq : 1 ≤ Real.log (Y X : ℝ) ^ 2 := by nlinarith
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

/-- The per-target estimate at one admissible `X`. -/
lemma model_target_at {X : ℕ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hpartial : ∀ t : ℕ, 1 ≤ t → ∑ d ∈ Icc 1 t, hWeight d ≤ C * (1 + Real.log t))
    (hX2 : 2 ≤ X)
    (h1 : (2 : ℝ) ^ ell (Y X) ≤ (Y X : ℝ) / (16 * Real.log (Y X : ℝ) ^ 2))
    (hlg1 : 1 ≤ Real.log (Y X : ℝ))
    (hKlg : 3 * (2 * |C₂| * C) ≤ δ * Real.log (Y X : ℝ))
    (hW : weightTotal (Q₀ X) ^ 2 ≤ δ * (Y X : ℝ) / 3)
    (hKL : 6 * ((2 * |C₂| * C) * L X) ≤ δ * (Y X : ℝ))
    (h5 : ∀ n : ℕ, 0 < n → n ≤ Y X → Even n → |singularTrunc (Q₀ X) n - series n| ≤ δ / 3)
    {k : ℕ} (hk : k ≤ 4) (t : Fin k → Fin (ell (Y X))) :
    |(addCount (g X) (g X) (Y X) (Y X - powSum t)).re -
      2 * C₂ * (Y X : ℝ) * localMass (Y X - powSum t)| ≤ δ * (Y X : ℝ) := by
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  have hL : L X = 1 + Real.log (Y X : ℝ) := by rw [hN]; rfl
  have hP : (2 : ℝ) ^ ell (Y X) * (16 * Real.log (Y X : ℝ) ^ 2) ≤ (Y X : ℝ) := by
    have hden : 0 < 16 * Real.log (Y X : ℝ) ^ 2 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 2)
    exact (le_div_iff₀ hden).mp h1
  obtain ⟨hs, hslt, hneven⟩ := target_facts hk t hX2 hlg1 hP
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
    shift_cost_le (P := (2 : ℝ) ^ ell (Y X)) (K := 2 * |C₂| * C) (lg := Real.log (Y X : ℝ))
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

/-- The uniform per-target estimate for the model-model coefficient. -/
lemma model_target (harith : lk_arithmetic) (hcut : lk_cutoff) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, k ≤ 4 → ∀ t : Fin k → Fin (ell (Y X)),
      |(addCount (g X) (g X) (Y X) (Y X - powSum t)).re -
        2 * C₂ * (Y X : ℝ) * localMass (Y X - powSum t)| ≤ δ * (Y X : ℝ) := by
  obtain ⟨-, ⟨C, hC, hpartial⟩, happrox⟩ := harith
  have hK0 : 0 ≤ 2 * |C₂| * C := by positivity
  obtain ⟨X₃, -, hX₃⟩ := ps_log_budget_of (27 / (2 * δ)) (1 / 3) 4 (by norm_num)
  obtain ⟨X₄, -, hX₄⟩ := ps_log_budget_of (3 * (2 * |C₂| * C) / δ) 1 1 (by norm_num)
  filter_upwards [tendsto_Y.eventually hcut.2.2.1,
    eventually_log_Y_ge (max 1 (3 * (2 * |C₂| * C) / δ)),
    happrox (δ / 3) (by positivity), eventually_ge_atTop X₃, eventually_ge_atTop X₄,
    eventually_ge_atTop 2] with X h1 h2 h5 h3 h4 hX2
  intro k hk t
  have hlg1 : 1 ≤ Real.log (Y X : ℝ) := le_trans (le_max_left _ _) h2
  have hKlg : 3 * (2 * |C₂| * C) ≤ δ * Real.log (Y X : ℝ) := by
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
  exact model_target_at hδ hC hpartial hX2 h1 hlg1 hKlg hW hKL h5 hk t

end LinnikAssembly

open LinnikAssembly

/-- The signed model contribution. -/
theorem lk_model_main_of (harith : lk_arithmetic) (hcut : lk_cutoff) : lk_model_main := by
  intro ε hε
  filter_upwards [model_target harith hcut (half_pos hε),
    tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1)] with X hX hl
  dsimp only
  have hl0 : ((ell (Y X) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show ell (Y X) ≠ 0 by omega)
  have hmean : scale (Y X) * (2 * C₂ * signedMean (Y X)) =
      2 * C₂ * (Y X : ℝ) * signed (ell (Y X)) (fun k => tuples (Y X) k localMass) := by
    simp only [scale, signedMean, meanSeries, signed]
    field_simp
  have hid : signed (ell (Y X)) (pieceCount (g X) (g X) (Y X)) -
      scale (Y X) * (2 * C₂ * signedMean (Y X)) =
      signed (ell (Y X)) (fun k => tuples (Y X) k
        (fun n => (addCount (g X) (g X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n)) := by
    rw [signed_sub_mul, hmean]
    rfl
  rw [hid]
  have hb := abs_signed_tuples_le (N := Y X)
    (v := fun n => (addCount (g X) (g X) (Y X) n).re - 2 * C₂ * (Y X : ℝ) * localMass n)
    (B := ε / 2 * (Y X : ℝ)) (fun k hk t => hX k hk t)
  have hpos : 0 ≤ ((ell (Y X) : ℕ) : ℝ) ^ 4 * (ε / 2 * (Y X : ℝ)) := by positivity
  calc _ ≤ (1 + linear + bias) * (((ell (Y X) : ℕ) : ℝ) ^ 4 * (ε / 2 * (Y X : ℝ))) := hb
    _ ≤ 2 * (((ell (Y X) : ℕ) : ℝ) ^ 4 * (ε / 2 * (Y X : ℝ))) :=
        mul_le_mul_of_nonneg_right one_add_linear_add_bias_le hpos
    _ = ε * scale (Y X) := by unfold scale; ring

/-- The signed mixed contribution is `o(N ℓ⁴)` under GRH. -/
theorem lk_mixed_of : lk_mixed := by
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
      have h16 : x X ^ (5 / 6 : ℝ) * x X ^ (1 / 6 : ℝ) = x X := by
        rw [← Real.rpow_add hx0]
        norm_num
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
        rw [hN]
        nlinarith
      calc |(addCount (f X) (g X) (Y X) n).re| ≤ ‖addCount (f X) (g X) (Y X) n‖ :=
            Complex.abs_re_le_norm _
        _ ≤ _ := h.trans (hbound.trans hfinal)
  have hb := abs_signed_tuples_le (N := Y X)
    (v := fun n => (addCount (f X) (g X) (Y X) n).re)
    (B := ε / 2 * (Y X : ℝ)) (fun k hk t => htarget _ (Nat.sub_le _ _))
  have hpos : 0 ≤ ((ell (Y X) : ℕ) : ℝ) ^ 4 * (ε / 2 * (Y X : ℝ)) := by positivity
  calc |signed (ell (Y X)) (pieceCount (f X) (g X) (Y X))|
      ≤ (1 + linear + bias) * (((ell (Y X) : ℕ) : ℝ) ^ 4 * (ε / 2 * (Y X : ℝ))) := hb
    _ ≤ 2 * (((ell (Y X) : ℕ) : ℝ) ^ 4 * (ε / 2 * (Y X : ℝ))) :=
        mul_le_mul_of_nonneg_right one_add_linear_add_bias_le hpos
    _ = ε * scale (Y X) := by unfold scale; ring

end Goldbach
