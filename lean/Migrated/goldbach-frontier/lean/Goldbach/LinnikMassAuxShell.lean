import Goldbach.LinnikMassAuxBasic
import Goldbach.PowerSavingRankRange
import Goldbach.PowerSavingBoxesAuxResidual

namespace Goldbach

open Finset Filter Linnik LinnikMass MeasureTheory
open scoped Topology

noncomputable section

namespace LinnikMass

def massExponents : PSExponents where
  c := 33 / 200
  s := slack
  c_pos := by norm_num
  c_lt := by norm_num
  s_pos := by norm_num [slack]
  margin := by norm_num [slack, rangeGap]

lemma massExponents_rate : a massExponents = rate := by norm_num [a, c, massExponents, rate]

lemma massExponents_typeI : b massExponents = typeI := by
  norm_num [b, massExponents, slack, typeI]

lemma massExponents_Bmin (X : ℕ) : B₀ X massExponents = Bmin X := by
  simp only [B₀, Bmin, massExponents_rate]
  rfl

lemma massExponents_xi : ξ massExponents = loss := rfl

lemma one_le_x_of_three {X : ℕ} (hX : 3 ≤ X) : 1 ≤ x X :=
  Nat.one_le_cast.mpr (by omega)

lemma div_Bmin {X : ℕ} (hx : 0 < x X) :
    x X / Bmin X = x X ^ (1-rate+slack) := calc
  _ = x X ^ (1 : ℝ) / x X ^ (rate-slack) := by rw [Real.rpow_one, Bmin]
  _ = _ := by rw [← Real.rpow_sub hx]; congr 1; ring

lemma first_arc_exists {X : ℕ} (hX : 3 ≤ X) (α : ℝ) :
    ∃ d : ArcData, Arc (Q X) α d := by
  have hQ : 0 < Q X := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr (one_le_x_of_three hX))
  obtain ⟨q, n, β, i, hq, hqQ, hn, hβ, hα⟩ := Exc.exists_approx α hQ
  exact ⟨⟨q, n, β, i⟩, hq, hqQ, hn, hβ, hα⟩

lemma shell_second_arc :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ shell X, ∃ d : ArcData, Arc (H₀ X massExponents) α d ∧
      3 * Bmin X / 4 ≤ (d.q : ℝ) ∧ (d.q : ℝ) ≤ 5 * x X / Bmin X ∧
      |d.β| ≤ 1 / (d.q : ℝ) ^ 2 := by
  obtain ⟨X₀, _, h₀⟩ := ps_second_arc_of massExponents
  filter_upwards [eventually_atTop.mpr ⟨X₀, h₀⟩] with X hX α hα
  obtain ⟨d, hd, hb⟩ := hα.2.2
  rw [← massExponents_Bmin] at hb ⊢
  exact hX α d hd hb

lemma shell_model_bound (hGRH : DirichletLZerosOnLine) :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ shell X, ‖Sg X α‖ ≤ x X ^ (1-rate+slack+loss) := by
  obtain ⟨X₀, hX₀, harc⟩ := ps_arc_bounds_of ps_log_budget_of ps_model_weights_of hGRH massExponents
  filter_upwards [eventually_ge_atTop X₀] with X hX α hα
  obtain ⟨d, hd, hb⟩ := hα.2.2
  have hx := one_le_x_of_three (hX₀.trans hX)
  have hx₀ := zero_lt_one.trans_le hx
  have hB := Real.rpow_pos_of_pos hx₀ (rate - slack)
  have hsqrt : Real.sqrt (x X) ≤ x X ^ (1-rate+slack) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [rate, slack])
  have hdiv : x X / (B X d) ≤ x X ^ (1-rate+slack) :=
    (div_le_div_of_nonneg_left hx₀.le hB hb).trans_eq (div_Bmin hx₀)
  calc
    _ ≤ x X ^ loss * max (Real.sqrt (x X)) (x X / B X d) := by
      simpa only [massExponents_xi] using (harc X hX α d hd).2.2.2.2
    _ ≤ x X ^ loss * x X ^ (1-rate+slack) :=
      mul_le_mul_of_nonneg_left (max_le hsqrt hdiv) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring

private lemma shell_unit_bound :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ shell X, ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖expSum (unitDensity d) (Y X) α‖ ≤ x X ^ (1-rate+slack+2*loss) := by
  obtain ⟨Xd, _, hdiv⟩ := ps_divisor_budget_of massExponents
  filter_upwards [shell_second_arc, eventually_ge_atTop 3, eventually_ge_atTop Xd,
    eventually_log_le 18 loss 1 (by norm_num [loss, slack])] with X harc hX hXd hlog α hα d hd hdX
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hL : 0 ≤ L X := zero_le_one.trans (TypeI.one_le_L X)
  have hB : 0 < Bmin X := Real.rpow_pos_of_pos hx _
  obtain ⟨arc, ha, hlo, hhi, hβ⟩ := harc α hα
  have hscale : Progression.rowScale d ≤ 3 * L X := by
    have hdx : (d : ℝ) ≤ x X := Nat.cast_le.mpr hdX
    have hd2x : (d : ℝ) ≤ 2 * x X := by linarith only [hdx, hx]
    exact (Progression.rowScale_le d hd).trans
      (mul_le_mul_of_nonneg_left (PowerSavingShell.one_add_log_le_L hd hd2x) (by norm_num))
  have hdivisors : (d.divisors.card : ℝ) ≤ x X ^ loss := (hdiv X hXd d hd (by omega)).1
  have hbudget : 18 * L X ≤ x X ^ loss := by simpa using hlog
  have hden : max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) ≤ 6 * x X / Bmin X := by
    apply max_le
    · exact hhi.trans (div_le_div_of_nonneg_right (by linarith only [hx]) hB.le)
    · calc
        _ ≤ 2 * (Y X : ℝ) / (3 * Bmin X / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = (16 / 3) * x X / Bmin X := by rw [PowerSavingGap.cast_Y]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hx]) hB.le
  calc
    _ ≤ Progression.rowScale d * (d.divisors.card : ℝ) * max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) :=
      PowerSavingRankRange.unit_expSum_le ps_interval_geom_of hd (Y X) arc ha hβ
    _ ≤ (3 * L X * x X ^ loss) * (6 * x X / Bmin X) := by gcongr
    _ = (18 * L X) * x X ^ loss * (x X / Bmin X) := by ring
    _ ≤ x X ^ loss * x X ^ loss * (x X / Bmin X) := by gcongr
    _ = _ := by rw [div_Bmin hx, ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring

end LinnikMass

theorem lk_shell_of (hBad : lk_bad_measure) : lk_shell := by
  intro hGRH
  let ε := slack / 8
  let discardExponent := 1 + rate - slack + 2 * loss
  let modelExponent := 1 - rate + slack + 2 * loss
  let heightExponent := (1 + rate) / 2 - slack
  obtain ⟨X₀, _, harc⟩ := ps_arc_bounds_of ps_log_budget_of ps_model_weights_of hGRH massExponents
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 3,
    hBad ε (by norm_num [ε, slack]),
    eventually_const_le 4 (1-slack/2 - (discardExponent-rate+ε))
      (by norm_num [discardExponent, ε, rate, slack, loss]),
    eventually_const_le 2 (heightExponent-modelExponent)
      (by norm_num [heightExponent, modelExponent, rate, slack, loss]),
    shell_model_bound hGRH, shell_unit_bound] with X hX₀ hX hmeasure hfour htwo hmodel hunit
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  have hE := (measurableSet_bad (Y X)).diff (measurableSet_shell X)
  refine ⟨measurableSet_shell X, ?_, ?_⟩
  · have hpoint : ∀ α ∈ bad (Y X) \ shell X, ‖F X α‖ ^ 2 ≤ 4 * x X ^ discardExponent := by
      intro α hα
      by_cases hv : 2 * level X ≤ ‖F X α‖
      · obtain ⟨d, hd⟩ := first_arc_exists hX α
        have hb : B X d ≤ Bmin X := le_of_not_ge fun hb =>
          hα.2 ⟨hα.1, hv, d, hd, hb⟩
        have hf := (harc X hX₀ α d hd).2.2.1
        rw [massExponents_xi] at hf
        calc
          _ ≤ (x X ^ loss * Real.sqrt (x X * B X d)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
          _ = (x X ^ loss * x X ^ loss) * (x X * B X d) := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hx₀.le
              (zero_le_one.trans (harc X hX₀ α d hd).1)), pow_two]
          _ ≤ (x X ^ loss * x X ^ loss) * (x X * Bmin X) := by gcongr
          _ = (x X ^ loss * x X ^ loss) * (x X ^ (1 : ℝ) * Bmin X) := by rw [Real.rpow_one]
          _ = x X ^ discardExponent := by
            rw [Bmin, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
            congr 1
            dsimp [discardExponent]
            ring
          _ ≤ _ := by linarith only [Real.rpow_nonneg hx₀.le discardExponent]
      · calc
          _ ≤ (2 * level X) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hv) 2
          _ = 4 * x X ^ (2 * heightExponent) := by
            change (2 * x X ^ heightExponent) ^ 2 = _
            rw [mul_pow, pow_two (x X ^ heightExponent), ← Real.rpow_add hx₀]
            ring_nf
          _ ≤ _ := by
            gcongr
            norm_num [heightExponent, discardExponent, rate, loss, slack]
    calc
      _ ≤ (4 * x X ^ discardExponent) * haar.real (bad (Y X) \ shell X) :=
        mass_le_const hE (continuous_F X) hpoint
      _ ≤ (4 * x X ^ discardExponent) * x X ^ (-rate+ε) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono Set.sdiff_subset).trans hmeasure) (by positivity)
      _ = 4 * x X ^ (discardExponent-rate+ε) := by
        rw [mul_assoc, ← Real.rpow_add hx₀]; congr 2; ring
      _ ≤ x X ^ (1-slack/2 - (discardExponent-rate+ε)) * x X ^ (discardExponent-rate+ε) :=
        mul_le_mul_of_nonneg_right hfour (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring
  · intro α hα d hd hdX
    have hdiff : F X α - stepError X d α = expSum (unitDensity d) (Y X) α - Sg X α := by
      rw [Boxes.centered_eq, stepError]
      ring
    have hmod : ‖Sg X α‖ ≤ x X ^ modelExponent :=
      (hmodel α hα).trans (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [modelExponent]; norm_num [loss, slack]))
    have hclose : ‖F X α - stepError X d α‖ ≤ level X := by
      calc
        _ ≤ ‖expSum (unitDensity d) (Y X) α‖ + ‖Sg X α‖ := by rw [hdiff]; exact norm_sub_le _ _
        _ ≤ 2 * x X ^ modelExponent := by linarith only [hunit α hα d hd hdX, hmod]
        _ ≤ x X ^ (heightExponent-modelExponent) * x X ^ modelExponent :=
          mul_le_mul_of_nonneg_right htwo (by positivity)
        _ = level X := by rw [← Real.rpow_add hx₀, level]; congr 1; dsimp [heightExponent]; ring
    have htriangle := norm_add_le (F X α - stepError X d α) (stepError X d α)
    rw [sub_add_cancel] at htriangle
    linarith only [hα.2.1, hclose, htriangle]

end
end Goldbach
