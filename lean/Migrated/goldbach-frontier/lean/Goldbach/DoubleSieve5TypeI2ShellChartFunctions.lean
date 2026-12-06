import Goldbach.DoubleSieve5TypeI2ShellRetainedMoments

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

/-- Extend a function on unit numerators to a function of the natural
numerator, with zero on the omitted inputs. -/
def onNumerator (T : ∀ (q : ℕ) [NeZero q], (ZMod q)ˣ → ℝ → ℂ) (q a : ℕ) (β : ℝ) : ℂ :=
  if hq : q ≠ 0 then
    if ha : a.Coprime q then @T q ⟨hq⟩ (ZMod.unitOfCoprime a ha) β else 0
  else 0

theorem onNumerator_unit (T : ∀ (q : ℕ) [NeZero q], (ZMod q)ˣ → ℝ → ℂ)
    {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (β : ℝ) :
    onNumerator T q (a : ZMod q).val β = T q a β := by
  unfold onNumerator
  rw [dif_pos (NeZero.ne q), dif_pos (ZMod.val_coe_unit_coprime a)]
  have h : ZMod.unitOfCoprime (a : ZMod q).val (ZMod.val_coe_unit_coprime a) = a := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  rw [h]

theorem continuous_onNumerator (T : ∀ (q : ℕ) [NeZero q], (ZMod q)ˣ → ℝ → ℂ)
    (hT : ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ), Continuous (T q a)) (q a : ℕ) :
    Continuous (onNumerator T q a) := by
  by_cases hq : q ≠ 0
  · by_cases ha : a.Coprime q
    · have h : onNumerator T q a = @T q ⟨hq⟩ (ZMod.unitOfCoprime a ha) := by
        funext β
        rw [onNumerator, dif_pos hq, dif_pos ha]
      rw [h]
      exact @hT q ⟨hq⟩ _
    · have h : onNumerator T q a = fun _ => 0 := by
        funext β
        rw [onNumerator, dif_pos hq, dif_neg ha]
      rw [h]
      exact continuous_const
  · have h : onNumerator T q a = fun _ => 0 := by funext β; rw [onNumerator, dif_neg hq]
    rw [h]
    exact continuous_const

theorem sum_onNumerator (T : ∀ (q : ℕ) [NeZero q], (ZMod q)ˣ → ℝ → ℂ)
    (q : ℕ) [NeZero q] (β : ℝ) (F : ℂ → ℝ) :
    (∑ a ∈ reducedNumerators q, F (onNumerator T q a β)) = ∑ a : (ZMod q)ˣ, F (T q a β) := by
  rw [sum_reducedNumerators (fun a => F (onNumerator T q a β))]
  simp_rw [onNumerator_unit]

theorem continuous_project_chart {q : ℕ} [NeZero q] {T : ℝ → ℂ}
    (hT : Continuous T) (a : (ZMod q)ˣ) : Continuous (fun β => project (chart T β) a) := by
  have hc (w : (ZMod q)ˣ) : Continuous (fun β => chart T β w) :=
    hT.comp (continuous_const.add continuous_id)
  unfold project
  exact (hc a).sub ((continuous_finsetSum _ fun w _ => hc w).div_const _)

/-- The full-unit moment and the spectrum measure give the retained square
with the short scale inside its explicit contribution. -/
theorem assigned_retained_cauchy {X : ℕ} {A : Finset ℕ} {level R r ε C Y₀ : ℝ}
    {arc : ℝ → ArcData} {U : wideCentres X → Set ℝ} {T : wideCentres X → ℝ → ℂ}
    (hX : 3 ≤ X) (hm : 0 < m A) (hl : 0 < level) (hC : 0 ≤ C)
    (hU : ∀ i, MeasurableSet (U i)) (hd : Pairwise (Disjoint on U))
    (hUnion : (⋃ i, U i) = DS5Plan.spectrum X A level R arc) (hT : ∀ i, Continuous (T i))
    (hFourth : (∑ i : wideCentres X, ∫ α in U i, ‖T i α‖ ^ 4) ≤
       C * x X ^ (2 + 180 * r + ε) * (1 + Y₀ ^ 4 / Real.sqrt (x X))) :
    (∑ i : wideCentres X, ∫ α in U i, ‖T i α‖ ^ 2) ≤
      (Real.sqrt C / (level * srEta X)) * x X ^ (1 + 90 * r + ε / 2) /
        Real.sqrt (m A) * (1 + Y₀ ^ 2 / x X ^ (1 / 4 : ℝ)) := by
  have hx := (SieveRangePieces.one_lt_x hX).le
  have hx₀ := zero_lt_one.trans_le hx
  have ht : 0 < level * srEta X := mul_pos hl (SieveRangeLevels.eta_pos hx)
  let S := DS5Plan.spectrum X A level R arc
  have hs : S ⊆ Set.Icc (0 : ℝ) 1 := fun _ ha => Set.Ico_subset_Icc_self ha.1
  have hsqrt : Real.sqrt (volume S).toReal ≤ 1 / ((level * srEta X) * Real.sqrt (m A)) := calc
    _ ≤ Real.sqrt (1 / ((level * srEta X) ^ 2 * m A)) :=
      Real.sqrt_le_sqrt (assigned_spectrum_measure_le hX hm hl)
    _ = _ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, abs_of_pos ht]
  let G := Y₀ ^ 2 / x X ^ (1 / 4 : ℝ)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hG' : Y₀ ^ 4 / Real.sqrt (x X) = G ^ (2 : ℕ) := by
    dsimp [G]
    rw [div_pow, ← Real.rpow_mul_natCast hx₀.le, Real.sqrt_eq_rpow]
    norm_num
    ring
  have hF : Real.sqrt (1 + Y₀ ^ 4 / Real.sqrt (x X)) ≤ 1 + G := by
    rw [hG', Real.sqrt_le_iff]
    exact ⟨by linarith only [hG], by nlinarith only [hG]⟩
  refine (assigned_fourth_to_square hs hU hd hUnion hT).trans ?_
  calc
    _ ≤ (1 / ((level * srEta X) * Real.sqrt (m A))) *
        Real.sqrt (C * x X ^ (2 + 180 * r + ε) * (1 + Y₀ ^ 4 / Real.sqrt (x X))) :=
      mul_le_mul hsqrt (Real.sqrt_le_sqrt hFourth) (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt C / (level * srEta X)) * x X ^ (1 + 90 * r + ε / 2) /
        Real.sqrt (m A) * Real.sqrt (1 + Y₀ ^ 4 / Real.sqrt (x X)) := by
      rw [Real.sqrt_mul (mul_nonneg hC (Real.rpow_nonneg hx₀.le _)), Real.sqrt_mul hC,
        Real.sqrt_eq_rpow (x X ^ (2 + 180 * r + ε)), ← Real.rpow_mul hx₀.le]
      have h : (2 + 180 * r + ε) * (1 / 2) = 1 + 90 * r + ε / 2 := by ring
      rw [h]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left hF (by positivity)

end

end Goldbach.DoubleSieve5TypeI2Shell
