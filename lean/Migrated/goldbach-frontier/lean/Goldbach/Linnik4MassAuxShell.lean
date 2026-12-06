import Goldbach.LinnikMassAuxShell

/-!
# 4D: the shell of an arbitrary family

Port of the shell part of module D (`LinnikMassAuxBasic`, `LinnikMassAuxShell`) with the set
`bad (Y X)` replaced by an arbitrary family `V X`. The shell of `V` is
`shellOf V X = {α ∈ V X | 2 level ≤ |F α| ∧ the first arc is big}`. The pointwise bounds that the
original proves on the shell only use the arc condition, so they are stated for `arcSet X`.
-/

namespace Goldbach.Linnik4Mass

open Finset Filter Linnik LinnikMass MeasureTheory
open scoped Topology

noncomputable section

/-- Points with a first arc of order `Q X` whose `B` is at least `Bmin X`. -/
def arcSet (X : ℕ) : Set ℝ := {α | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}

/-- The shell of the set `V X`, exactly as `shell X` with `bad (Y X)` replaced by `V X`. -/
def shellOf (V : ℕ → Set ℝ) (X : ℕ) : Set ℝ :=
  {α ∈ V X | 2 * level X ≤ ‖F X α‖ ∧ ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}

/-- The shell as a statement: the three conclusions of `lk_shell` for the family `V`. -/
def ShellGen (V : ℕ → Set ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, MeasurableSet (shellOf V X) ∧
    mass (V X \ shellOf V X) (F X) ≤ x X ^ (1-slack/2) ∧
    ∀ α ∈ shellOf V X, ∀ d : ℕ, 1 ≤ d → d ≤ X → ‖F X α‖ ≤ 2*‖stepError X d α‖

lemma shellOf_subset (V : ℕ → Set ℝ) (X : ℕ) : shellOf V X ⊆ V X := fun _ h => h.1

lemma shellOf_arc {V : ℕ → Set ℝ} {X : ℕ} {α : ℝ} (h : α ∈ shellOf V X) : α ∈ arcSet X := h.2.2

private def liftedArc (q n : ℕ) (k : ℤ) (α : ℝ) : ArcData :=
  ⟨q, n, α - (n : ℝ) / q - k, k⟩

private lemma measurableSet_arc_test (X q n : ℕ) (k : ℤ) :
    MeasurableSet {α : ℝ | Arc (Q X) α (liftedArc q n k α) ∧
      Bmin X ≤ B X (liftedArc q n k α)} := by
  have hβ : Continuous (fun α => (liftedArc q n k α).β) := by
    unfold liftedArc
    fun_prop
  have hb : Continuous (fun α => B X (liftedArc q n k α)) := by
    unfold B
    change Continuous (fun α => (q : ℝ) * (1 + x X * |(liftedArc q n k α).β|))
    fun_prop
  have he : ∀ α : ℝ, α = (n : ℝ) / q + (α - (n : ℝ) / q - k) + k := by
    intro α
    ring
  have htest :
      {α : ℝ | Arc (Q X) α (liftedArc q n k α) ∧ Bmin X ≤ B X (liftedArc q n k α)} =
      {α : ℝ | 1 ≤ q ∧ q ≤ Q X ∧ n.Coprime q ∧
        |(liftedArc q n k α).β| ≤ 1 / (((Q X : ℝ) + 1) * q) ∧
        Bmin X ≤ B X (liftedArc q n k α)} := by
    ext α
    change (_ ∧ _ ∧ _ ∧ _ ∧ (α = (n : ℝ) / q + (α - (n : ℝ) / q - k) + k)) ∧ _ ↔ _
    rw [show (α = (n : ℝ) / q + (α - (n : ℝ) / q - k) + k) ↔ True from
      iff_true_intro (he α)]
    simp only [Set.mem_ofPred_eq, liftedArc, and_true, and_assoc]
  rw [htest]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((isClosed_le hβ.abs continuous_const).measurableSet.inter
      (isClosed_le continuous_const hb).measurableSet)))

lemma measurableSet_arcSet (X : ℕ) : MeasurableSet (arcSet X) := by
  have hu : {α : ℝ | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d} =
      ⋃ q : ℕ, ⋃ n : ℕ, ⋃ k : ℤ,
        {α : ℝ | Arc (Q X) α (liftedArc q n k α) ∧
          Bmin X ≤ B X (liftedArc q n k α)} := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, n, β, k⟩, ha, hb⟩
      have he := ha.2.2.2.2
      change α = (n : ℝ) / q + β + k at he
      have hβ : α - (n : ℝ) / q - k = β := by linarith only [he]
      exact ⟨q, n, k, by simpa only [liftedArc, hβ] using ha,
        by simpa only [liftedArc, hβ] using hb⟩
    · rintro ⟨q, n, k, ha, hb⟩
      exact ⟨liftedArc q n k α, ha, hb⟩
  change MeasurableSet {α : ℝ | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}
  rw [hu]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun k => measurableSet_arc_test X q n k

lemma measurableSet_shellOf {V : ℕ → Set ℝ} {X : ℕ} (hV : MeasurableSet (V X)) :
    MeasurableSet (shellOf V X) := by
  change MeasurableSet (V X ∩ ({α | 2 * level X ≤ ‖F X α‖} ∩
    {α | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}))
  exact hV.inter
    ((isClosed_le continuous_const (continuous_F X).norm).measurableSet.inter
      (measurableSet_arcSet X))

lemma arc_second_arc :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ arcSet X, ∃ d : ArcData, Arc (H₀ X massExponents) α d ∧
      3 * Bmin X / 4 ≤ (d.q : ℝ) ∧ (d.q : ℝ) ≤ 5 * x X / Bmin X ∧
      |d.β| ≤ 1 / (d.q : ℝ) ^ 2 := by
  obtain ⟨X₀, _, h₀⟩ := ps_second_arc_of massExponents
  filter_upwards [eventually_atTop.mpr ⟨X₀, h₀⟩] with X hX α hα
  obtain ⟨d, hd, hb⟩ : ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d := hα
  rw [← massExponents_Bmin] at hb ⊢
  exact hX α d hd hb

lemma arc_model_bound (hGRH : DirichletLZerosOnLine) :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ arcSet X, ‖Sg X α‖ ≤ x X ^ (1-rate+slack+loss) := by
  obtain ⟨X₀, hX₀, harc⟩ := ps_arc_bounds_of ps_log_budget_of ps_model_weights_of hGRH massExponents
  filter_upwards [eventually_ge_atTop X₀] with X hX α hα
  obtain ⟨d, hd, hb⟩ : ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d := hα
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

lemma arc_unit_bound :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ arcSet X, ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖expSum (unitDensity d) (Y X) α‖ ≤ x X ^ (1-rate+slack+2*loss) := by
  obtain ⟨Xd, _, hdiv⟩ := ps_divisor_budget_of massExponents
  filter_upwards [arc_second_arc, eventually_ge_atTop 3, eventually_ge_atTop Xd,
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

/-- `lk_shell` for an arbitrary measurable family `V` of small measure. -/
theorem shell_gen_of {V : ℕ → Set ℝ} (hVm : ∀ X, MeasurableSet (V X))
    (hBad : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, haar.real (V X) ≤ x X ^ (-rate+ε))
    (hGRH : DirichletLZerosOnLine) : ShellGen V := by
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
    arc_model_bound hGRH, arc_unit_bound] with X hX₀ hX hmeasure hfour htwo hmodel hunit
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  have hE := (hVm X).diff (measurableSet_shellOf (hVm X))
  refine ⟨measurableSet_shellOf (hVm X), ?_, ?_⟩
  · have hpoint : ∀ α ∈ V X \ shellOf V X, ‖F X α‖ ^ 2 ≤ 4 * x X ^ discardExponent := by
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
      _ ≤ (4 * x X ^ discardExponent) * haar.real (V X \ shellOf V X) :=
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
      (hmodel α (shellOf_arc hα)).trans
        (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [modelExponent]; norm_num [loss, slack]))
    have hclose : ‖F X α - stepError X d α‖ ≤ level X := by
      calc
        _ ≤ ‖expSum (unitDensity d) (Y X) α‖ + ‖Sg X α‖ := by rw [hdiff]; exact norm_sub_le _ _
        _ ≤ 2 * x X ^ modelExponent := by
          linarith only [hunit α (shellOf_arc hα) d hd hdX, hmod]
        _ ≤ x X ^ (heightExponent-modelExponent) * x X ^ modelExponent :=
          mul_le_mul_of_nonneg_right htwo (by positivity)
        _ = level X := by rw [← Real.rpow_add hx₀, level]; congr 1; dsimp [heightExponent]; ring
    have htriangle := norm_add_le (F X α - stepError X d α) (stepError X d α)
    rw [sub_add_cancel] at htriangle
    linarith only [hα.2.1, hclose, htriangle]

end
end Goldbach.Linnik4Mass
