import Goldbach.PowerSavingDefs

/-! Comparing the two lifted rational approximations on the shell. -/

namespace Goldbach.TypeI

open Finset
open scoped Classical

noncomputable section

theorem shell_exponent_pos (p : PSExponents) : 0 < a p - p.s := by
  have hm := p.margin
  unfold rangeGap at hm
  unfold a c
  linarith [p.c_lt]

private theorem B₀_le_sqrt (p : PSExponents) {X : ℕ} (hx : 1 ≤ x X) :
    B₀ X p ≤ Real.sqrt (x X) := by
  rw [B₀, Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le hx
  unfold a c
  linarith [p.c_pos, p.s_pos]

private def liftedNum (d : ArcData) : ℤ :=
  (d.num : ℤ) + (d.q : ℤ) * d.shift

private theorem liftedNum_div (d : ArcData) (hq : 0 < (d.q : ℝ)) :
    (liftedNum d : ℝ) / d.q = (d.num : ℝ) / d.q + d.shift := by
  unfold liftedNum
  push_cast
  rw [add_div]
  field_simp

private theorem den_dvd_of_cross_eq (d d' : ArcData) (hc : d.num.Coprime d.q)
    (he : liftedNum d * (d'.q : ℤ) = liftedNum d' * (d.q : ℤ)) : d.q ∣ d'.q := by
  have hcop : IsCoprime (d.num : ℤ) (d.q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  have hcop' : IsCoprime (liftedNum d) (d.q : ℤ) := hcop.add_mul_left_left d.shift
  have hdvd : (d.q : ℤ) ∣ liftedNum d * (d'.q : ℤ) := by
    rw [he, mul_comm]
    exact dvd_mul_right _ _
  exact Int.natCast_dvd_natCast.mp (hcop'.symm.dvd_of_dvd_mul_left hdvd)

private theorem mul_error_le {q order : ℕ} {β : ℝ} (hq : 0 < (q : ℝ))
    (hβ : |β| ≤ 1 / (((order : ℝ) + 1) * q)) :
    (q : ℝ) * |β| ≤ 1 / ((order : ℝ) + 1) := by
  calc
    _ ≤ (q : ℝ) * (1 / (((order : ℝ) + 1) * q)) :=
      mul_le_mul_of_nonneg_left hβ hq.le
    _ = _ := by field_simp

theorem second_arc : ps_second_arc := by
  intro p
  refine ⟨3, le_rfl, ?_⟩
  intro X hX α d hd hshell
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx
  have hB : 0 < B₀ X p := Real.rpow_pos_of_pos hx0 _
  have hBs := B₀_le_sqrt p hx
  have hBx : B₀ X p ≤ x X := hBs.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  have hh : 4 * x X / B₀ X p ≤ (H₀ X p : ℝ) := Nat.le_ceil _
  have hhB : 4 * x X ≤ (H₀ X p : ℝ) * B₀ X p := (div_le_iff₀ hB).mp hh
  have hH : 0 < H₀ X p := by
    have hpos : 0 < (H₀ X p : ℝ) := (div_pos (by positivity) hB).trans_le hh
    exact Nat.cast_pos.mp hpos
  obtain ⟨t, num, γ, i, ht, htH, hc', hγ, hα'⟩ := Exc.exists_approx α hH
  let d' : ArcData := ⟨t, num, γ, i⟩
  obtain ⟨hq, hqQ, hc, hβ, hα⟩ := hd
  have hqR : 0 < (d.q : ℝ) := Nat.cast_pos.mpr hq
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hqS : (d.q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hQS : Real.sqrt (x X) ≤ (Q X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hqB : (d.q : ℝ) * B₀ X p ≤ x X :=
    (mul_le_mul hqS hBs hB.le (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)
  have horder : 0 < (H₀ X p : ℝ) + 1 := by positivity
  have hqH : (d.q : ℝ) / ((H₀ X p : ℝ) + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ horder]
    apply le_of_mul_le_mul_right _ hB
    nlinarith only [hqB, hhB, hB.le]
  have hxH : x X / ((H₀ X p : ℝ) + 1) ≤ B₀ X p / 4 := by
    rw [div_le_iff₀ horder]
    nlinarith only [hhB, hB.le]
  have htUpper : (t : ℝ) ≤ 5 * x X / B₀ X p := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * x X / B₀ X p by positivity)
    change (H₀ X p : ℝ) < 4 * x X / B₀ X p + 1 at hc
    have hone : 1 ≤ x X / B₀ X p := (le_div_iff₀ hB).mpr (by simpa using hBx)
    have htH' : (t : ℝ) ≤ (H₀ X p : ℝ) := Nat.cast_le.mpr htH
    rw [mul_div_assoc] at hc ⊢
    linarith only [hc, hone, htH']
  have htError : |γ| ≤ 1 / (t : ℝ) ^ 2 := by
    refine hγ.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr htH).trans (by linarith)) htR.le
  refine ⟨d', ⟨ht, htH, hc', hγ, hα'⟩, ?_, htUpper, htError⟩
  let det : ℤ := liftedNum d * (t : ℤ) - liftedNum d' * (d.q : ℤ)
  have hdiff : (liftedNum d : ℝ) / d.q - (liftedNum d' : ℝ) / t = γ - d.β := by
    rw [liftedNum_div d hqR, liftedNum_div d' htR]
    change (d.num : ℝ) / d.q + d.shift - ((num : ℝ) / t + i) = γ - d.β
    linarith only [hα, hα']
  have hdet : (det : ℝ) = (d.q : ℝ) * t * (γ - d.β) := by
    rw [← hdiff]
    unfold det
    push_cast
    change (liftedNum d : ℝ) * t - (liftedNum d' : ℝ) * d.q =
      (d.q : ℝ) * t * ((liftedNum d : ℝ) / d.q - (liftedNum d' : ℝ) / t)
    field_simp
  by_cases hzero : det = 0
  · have heq := sub_eq_zero.mp hzero
    have hden : d.q = t :=
      Nat.dvd_antisymm (den_dvd_of_cross_eq d d' hc heq) (den_dvd_of_cross_eq d' d hc' heq.symm)
    have herr : d.β = γ := by
      rw [hzero, Int.cast_zero, eq_comm, mul_eq_zero] at hdet
      exact (sub_eq_zero.mp (hdet.resolve_left (mul_ne_zero hqR.ne' htR.ne'))).symm
    have hsmall : (t : ℝ) * (x X * |γ|) ≤ B₀ X p / 4 := by
      calc
        _ = x X * ((t : ℝ) * |γ|) := by ring
        _ ≤ x X * (1 / ((H₀ X p : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mul_error_le htR hγ) hx0.le
        _ = x X / ((H₀ X p : ℝ) + 1) := by ring
        _ ≤ _ := hxH
    change B₀ X p ≤ (d.q : ℝ) * (1 + x X * |d.β|) at hshell
    rw [hden, herr, mul_add, mul_one] at hshell
    change 3 * B₀ X p / 4 ≤ (t : ℝ)
    linarith only [hshell, hsmall]
  · have hsep : (1 : ℝ) ≤ |(det : ℝ)| := by exact_mod_cast Int.one_le_abs hzero
    have hsum : (1 : ℝ) ≤ (t : ℝ) / ((Q X : ℝ) + 1) + (d.q : ℝ) / ((H₀ X p : ℝ) + 1) := by
      calc
        _ ≤ |(det : ℝ)| := hsep
        _ = (d.q : ℝ) * t * |γ - d.β| := by rw [hdet, abs_mul, abs_of_pos (mul_pos hqR htR)]
        _ ≤ (d.q : ℝ) * t * (|γ| + |d.β|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (mul_pos hqR htR).le
        _ = (t : ℝ) * ((d.q : ℝ) * |d.β|) + (d.q : ℝ) * ((t : ℝ) * |γ|) := by ring
        _ ≤ (t : ℝ) * (1 / ((Q X : ℝ) + 1)) + (d.q : ℝ) * (1 / ((H₀ X p : ℝ) + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_error_le hqR hβ) htR.le)
            (mul_le_mul_of_nonneg_left (mul_error_le htR hγ) hqR.le)
        _ = _ := by ring
    have htQ : (3 : ℝ) / 4 ≤ (t : ℝ) / ((Q X : ℝ) + 1) := by linarith only [hsum, hqH]
    rw [le_div_iff₀ (by positivity)] at htQ
    have hbQ := hBs.trans hQS
    change 3 * B₀ X p / 4 ≤ (t : ℝ)
    linarith only [htQ, hbQ]

end
end Goldbach.TypeI
