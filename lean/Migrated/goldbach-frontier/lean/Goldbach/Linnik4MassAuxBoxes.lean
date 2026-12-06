import Goldbach.Linnik4MassAuxShell
import Goldbach.LinnikMassAuxRectangles

/-!
# 4D: Heath-Brown boxes on the shell of an arbitrary family

Port of `LinnikMassAuxBoxes`: the shell of `V` is covered by at most `x^loss` rectangles, with a
residual of mass at most `x^(1-slack)`. Only the measure bound of `V` is used.
-/

namespace Goldbach.Linnik4Mass

open Finset Filter Linnik LinnikMass MeasureTheory
open scoped Classical

noncomputable section

private lemma discarded_box_bound :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ arcSet X, ∀ B : Box X,
      ((B.U : ℝ) ≤ x X ^ shortMax ∨
        ∃ i : Fin (B.j+B.j), B.j ≤ i.val ∧ x X ^ typeI ≤ (B.D i : ℝ)) →
      ‖B.val α‖ ≤ x X ^ (1-typeI+loss) := by
  obtain ⟨C, hC, hblocks⟩ := ps_multiplier_blocks_of
  obtain ⟨Xd, _, hd⟩ := ps_divisor_budget_of massExponents
  filter_upwards [arc_second_arc, eventually_ge_atTop 3, eventually_ge_atTop Xd,
    eventually_const_le 4 (rate-slack) (by norm_num [rate, slack]),
    eventually_log_le 16 loss 8 (by norm_num [loss, slack]),
    eventually_log_le (320*C) (loss/2) 9 (by norm_num [loss, slack])] with
    X harc hX hXd hB hshort hlong α hα B hBcase
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  have hL := TypeI.one_le_L X
  have hp : x X ^ (1-rate+slack) ≤ x X ^ (1-typeI) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num [typeI, rate, slack])
  rcases hBcase with hsmall | ⟨i, hi, hlarge⟩
  · have hbudget : 16 * L X ^ 8 ≤ x X ^ loss := by simpa using hshort
    calc
      _ ≤ 16 * L X ^ 8 * (B.U : ℝ) := TypeI.short_box_bound B α
      _ ≤ x X ^ loss * x X ^ (1-typeI) := by
        apply mul_le_mul hbudget
          (hsmall.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [shortMax, typeI])))
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring
  · obtain ⟨arc, ha, hlo, hhi, hβ⟩ := harc α hα
    let D := B.D i
    let K := Y X / D
    have hD : 1 ≤ D := Boxes.side_pos B i
    have ht₀ : (0 : ℝ) < arc.q := Nat.cast_pos.mpr ha.1
    have ht : 2 ≤ arc.q := by
      change 4 ≤ Bmin X at hB
      have ht' : (2 : ℝ) ≤ arc.q := by linarith only [hB, hlo]
      exact_mod_cast ht'
    have htX : (arc.q : ℝ) ≤ 2 * x X := by
      refine hhi.trans ((div_le_iff₀ (Real.rpow_pos_of_pos hx₀ _)).2 ?_)
      change 5 * x X ≤ 2 * x X * x X ^ (rate-slack)
      nlinarith [mul_nonneg hx₀.le (show 0 ≤ x X ^ (rate-slack) - 4 by linarith)]
    have htLog := PowerSavingShell.one_add_log_le_L ha.1 htX
    have htSmall : (arc.q : ℝ) ≤ 5 * x X ^ (1-typeI) := by
      rw [mul_div_assoc, div_Bmin hx₀] at hhi
      exact hhi.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    have hCount : (K : ℝ) ≤ 2 * x X ^ (1-typeI) := by
      have hprod : (K : ℝ) * D ≤ 2 * x X := by
        simpa only [PowerSavingGap.cast_Y, Nat.cast_mul] using
          (Nat.cast_le.mpr (Nat.div_mul_le_self (Y X) D) : (↑(K * D) : ℝ) ≤ ↑(Y X))
      have hpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
      calc
        _ ≤ 2 * x X / D := (le_div_iff₀ hpos).2 hprod
        _ ≤ 2 * x X / x X ^ typeI :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlarge
        _ = _ := by
          rw [mul_div_assoc]
          congr 1
          calc
            x X / x X ^ typeI = x X ^ (1 : ℝ) / x X ^ typeI := by rw [Real.rpow_one]
            _ = _ := (Real.rpow_sub hx₀ _ _).symm
    have hLength : (K : ℝ) * D / arc.q ≤ 3 * x X ^ (1-typeI) := by
      have hprod : (K : ℝ) * D ≤ 2 * x X := by
        simpa only [PowerSavingGap.cast_Y, Nat.cast_mul] using
          (Nat.cast_le.mpr (Nat.div_mul_le_self (Y X) D) : (↑(K * D) : ℝ) ≤ ↑(Y X))
      have hpos : 0 < Bmin X := Real.rpow_pos_of_pos hx₀ _
      calc
        _ ≤ (2 * x X) / arc.q := div_le_div_of_nonneg_right hprod ht₀.le
        _ ≤ (2 * x X) / (3 * Bmin X / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = (8 / 3) * (x X / Bmin X) := by ring
        _ ≤ _ := by
          rw [div_Bmin hx₀]
          exact mul_le_mul (by norm_num) hp (by positivity) (by norm_num)
    have hfactor (k : ℕ) (hk : k ∈ Icc 1 K) :
        ((orderedFactorizations (B.j + B.level.val) k).card : ℝ) ≤ x X ^ (loss/2) := by
      obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
      have hk₄ : k ≤ 4 * X := by
        have h := hk₂.trans (Nat.div_le_self (Y X) D)
        unfold Y at h
        omega
      have hj : B.level.val < 4 := B.level.isLt
      exact (hd X hXd k hk₁ hk₄).2 _ (by dsimp [Box.j]; omega) (by dsimp [Box.j]; omega)
    have hphase : (arc.num : ℝ) / arc.q + arc.shift + arc.β = α := by
      linarith only [ha.2.2.2.2]
    have hgeom :
        (∑ k ∈ Icc 1 K, geomMajorant D ((k : ℝ) * α)) ≤
          10 * C * L X * x X ^ (1-typeI) := by
      have h := hblocks arc.q D K arc.num arc.shift arc.β ht hD ha.2.2.1 hβ
      dsimp only at h
      rw [hphase] at h
      have hfirst := mul_le_mul htSmall htLog
        (by exact le_trans (by norm_num) (le_add_of_nonneg_right (Real.log_natCast_nonneg _)))
        (by positivity)
      have hsecond := mul_le_mul hCount htLog
        (by exact le_trans (by norm_num) (le_add_of_nonneg_right (Real.log_natCast_nonneg _)))
        (by positivity)
      have hthird := hLength.trans (le_mul_of_one_le_left (by positivity) hL)
      have hsum : (arc.q : ℝ) * (1 + Real.log arc.q) + (K : ℝ) * (1 + Real.log arc.q) +
          (K : ℝ)*D/arc.q ≤ 10 * L X * x X ^ (1-typeI) := by
        nlinarith only [hfirst, hsecond, hthird]
      exact h.trans ((mul_le_mul_of_nonneg_left hsum hC.le).trans_eq (by ring))
    have hbudget : (320*C) * L X ^ 9 ≤ x X ^ (loss/2) := by
      simpa only [abs_of_pos (show 0 < 320*C by positivity)] using hlong
    calc
      _ ≤ 32 * L X ^ 8 * x X ^ (loss/2) *
          (∑ k ∈ Icc 1 K, geomMajorant D ((k : ℝ) * α)) :=
        TypeI.long_box_bound ps_interval_geom_of B i hi α _ hfactor
      _ ≤ 32 * L X ^ 8 * x X ^ (loss/2) * (10 * C * L X * x X ^ (1-typeI)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((320*C) * L X ^ 9) * (x X ^ (loss/2) * x X ^ (1-typeI)) := by ring
      _ ≤ x X ^ (loss/2) * (x X ^ (loss/2) * x X ^ (1-typeI)) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]; congr 1; ring

/-- The statement of `lk_boxes` for the shell of `V`. -/
def BoxesGen (V : ℕ → Set ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ (n : ℕ) (T : Fin n → Piece),
    (n : ℝ) ≤ x X ^ loss ∧ (∀ i, rectangle X (T i)) ∧
    mass (shellOf V X) (residual X T) ≤ x X ^ (1-slack)

/-- `lk_boxes` for an arbitrary measurable family `V` of small measure. -/
theorem boxes_gen_of {V : ℕ → Set ℝ} (hVm : ∀ X, MeasurableSet (V X))
    (hBad : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, haar.real (V X) ≤ x X ^ (-rate+ε))
    (hGRH : DirichletLZerosOnLine) : BoxesGen V := by
  let ε := slack / 8
  let remainderExponent := 1 - typeI + 2*loss
  filter_upwards [eventually_ge_atTop 3, mass_box_rectangles, discarded_box_bound,
    arc_model_bound hGRH, hBad ε (by norm_num [ε, slack]),
    eventually_log_le 65536 loss 8 (by norm_num [loss, slack]),
    eventually_const_le 2 (typeI-1/4) (by norm_num [typeI]),
    eventually_const_le 4 (1-slack - (2*remainderExponent-rate+ε))
      (by norm_num [remainderExponent, rate, typeI, loss, slack, ε])] with
    X hX hrect hdiscard hmodel hBadAt hcount hmob hbudget
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  obtain ⟨hHB,hcard⟩ := ps_hb_boxes_of X hX
  have hscale : 64 * ((boxes X).card : ℝ) ≤ x X ^ loss :=
    Boxes.count_budget massExponents hX hcard (by simpa [massExponents_xi] using hcount)
  have hz : (z X : ℝ) ≤ x X ^ typeI := by
    rw [← massExponents_typeI]
    exact Boxes.z_bound massExponents hx₀ (by simpa only [massExponents_typeI] using hmob)
  let R := (boxes X).filter fun B => x X ^ shortMax < (B.U : ℝ) ∧
    ∀ i, (B.D i : ℝ) ≤ x X ^ typeI
  have hsub : R ⊆ boxes X := filter_subset _ _
  have rect (B : R) : ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
      (∀ i, rectangle X (T i)) ∧ ∀ α : ℝ, B.val.val α = ∑ i, (T i).val α := by
    obtain ⟨_, hU, hD⟩ := mem_filter.mp B.property
    exact hrect B hU hD
  obtain ⟨l, T, hlen, had, hsum⟩ := concatenate_rectangles R (rectangle X) Box.val rect
  have htotal := hlen.trans (Nat.mul_le_mul_left 64 (card_le_card hsub))
  refine ⟨l, T, (by exact_mod_cast htotal : (l:ℝ) ≤ 64*((boxes X).card:ℝ)).trans hscale, had, ?_⟩
  have hres (α : ℝ) : residual X T α = (∑ B ∈ boxes X \ R, B.val α) - Sg X α := by
    rw [residual, Boxes.centered_eq, hHB, hsum, ← sum_sdiff hsub]
    abel
  have hpoint : ∀ α ∈ shellOf V X, ‖residual X T α‖ ^ 2 ≤ 4 * x X ^ (2*remainderExponent) := by
    intro α hα
    have hnonneg : 0 ≤ x X ^ (1-typeI+loss) := by positivity
    have hbox (B : Box X) (hB : B ∈ boxes X \ R) : ‖B.val α‖ ≤ x X ^ (1-typeI+loss) := by
      obtain ⟨hB, hNR⟩ := mem_sdiff.mp hB
      by_cases hshort : (B.U : ℝ) ≤ x X ^ shortMax
      · exact hdiscard α (shellOf_arc hα) B (Or.inl hshort)
      · have hnall : ¬ ∀ i, (B.D i : ℝ) ≤ x X ^ typeI := fun h =>
          hNR (mem_filter.mpr ⟨hB, lt_of_not_ge hshort, h⟩)
        obtain ⟨i, hi⟩ := not_forall.mp hnall
        by_cases hs : B.j ≤ i.val
        · exact hdiscard α (shellOf_arc hα) B (Or.inr ⟨i, hs, (lt_of_not_ge hi).le⟩)
        · have hzi : (z X : ℝ) < B.D i := hz.trans_lt (lt_of_not_ge hi)
          rw [Boxes.val_zero_of_mobius B i (lt_of_not_ge hs) (by exact_mod_cast hzi), norm_zero]
          exact hnonneg
    have hdc := norm_sum_le_of_le (boxes X \ R) hbox
    rw [sum_const, nsmul_eq_mul] at hdc
    have hsize₀ : (((boxes X \ R).card : ℕ) : ℝ) ≤ (boxes X).card := by
      exact_mod_cast card_le_card (sdiff_subset : boxes X \ R ⊆ boxes X)
    have hsize : (((boxes X \ R).card : ℕ) : ℝ) ≤ x X ^ loss := by
      linarith only [hscale, hsize₀, Nat.cast_nonneg (α := ℝ) (boxes X).card]
    have hmod : ‖Sg X α‖ ≤ x X ^ (1-typeI+loss) :=
      (hmodel α (shellOf_arc hα)).trans
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [rate, typeI, loss, slack]))
    have hone : 1 ≤ x X ^ loss := Real.one_le_rpow hx (by norm_num [loss, slack])
    have hnorm : ‖residual X T α‖ ≤ 2 * x X ^ remainderExponent := by
      rw [hres]
      calc
        _ ≤ ‖∑ B ∈ boxes X \ R, B.val α‖ + ‖Sg X α‖ := norm_sub_le _ _
        _ ≤ x X ^ loss * x X ^ (1-typeI+loss) + x X ^ (1-typeI+loss) :=
          add_le_add (hdc.trans (mul_le_mul_of_nonneg_right hsize hnonneg)) hmod
        _ ≤ 2 * (x X ^ loss * x X ^ (1-typeI+loss)) := by
          linarith only [mul_le_mul_of_nonneg_right hone hnonneg]
        _ = _ := by rw [← Real.rpow_add hx₀]; congr 2; dsimp [remainderExponent]; ring
    calc
      _ ≤ (2 * x X ^ remainderExponent) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = _ := by rw [mul_pow, pow_two (x X ^ remainderExponent), ← Real.rpow_add hx₀]; ring_nf
  calc
    _ ≤ (4 * x X ^ (2*remainderExponent)) * haar.real (shellOf V X) :=
      mass_le_const (measurableSet_shellOf (hVm X)) (continuous_residual X T) hpoint
    _ ≤ (4 * x X ^ (2*remainderExponent)) * x X ^ (-rate+ε) :=
      mul_le_mul_of_nonneg_left ((measureReal_mono (shellOf_subset V X)).trans hBadAt)
        (by positivity)
    _ = 4 * x X ^ (2*remainderExponent-rate+ε) := by
      rw [mul_assoc, ← Real.rpow_add hx₀]; congr 2; ring
    _ ≤ x X ^ (1-slack - (2*remainderExponent-rate+ε)) * x X ^ (2*remainderExponent-rate+ε) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring

end
end Goldbach.Linnik4Mass
