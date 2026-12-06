import Goldbach.DoubleSieve4ProfileRegTwoA

/-! # DS4 · A2r: the windows `Dn` of `ds4Cont2` and `ds4_rho_regular2`

`Dn y t₁ = inner y t₁ - inner (y - 1) t₁` is the window integral of `G` over `((y-1)/t₁, y/t₁]`;
it lies in `[0, (528 / log Z) · ilg t₁]` and its consecutive differences sum to at most
`(2571 · 528 / log Z) · ilg t₁`. One outer integral over `t₁ ∈ [Z, x]` gives
`0 ≤ Δ ≤ (528/log Z) I` and `Σ |Δ(m+2) - Δ(m+1)| ≤ (2571 · 528 / log Z) I`, `I ≤ 641/83`;
the prefactor is `log x / 2 ≤ (641/166) log Z`. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace Ds4Reg2

open Ds4Reg
open DsA1 (measurable_iLast iLast_bound ii_of_bdd)

lemma measurable_F2 (τ : DSTable) (X : ℕ) (y : ℝ) :
    Measurable (fun p : ℝ × ℝ => F2 τ X y p.1 p.2) := by
  unfold F2
  have hl := Real.measurable_log
  refine Measurable.ite ?_ ((measurable_ds4Psi2 τ X).div ?_) measurable_const
  · exact measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
  · exact (hl.comp measurable_fst).mul (hl.comp measurable_snd)

lemma F2_abs_le {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (y : ℝ)
    {t₁ t₂ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) :
    |F2 τ X y t₁ t₂| ≤ 528 / Real.log (zR2 X) ^ 2 := by
  have l := logZ_pos hZ
  have l1 := log_ge hZ h₁
  have l2 := log_ge hZ h₂
  have hprod : Real.log (zR2 X) ^ 2 ≤ Real.log t₁ * Real.log t₂ := by
    calc Real.log (zR2 X) ^ 2 = Real.log (zR2 X) * Real.log (zR2 X) := by ring
      _ ≤ _ := mul_le_mul l1 l2 l.le (l.le.trans l1)
  have hpos : 0 < Real.log (zR2 X) ^ 2 := pow_pos l 2
  unfold F2
  split_ifs
  · rw [abs_of_nonneg (div_nonneg (ds4Psi_nonneg τ X 2 _) (hpos.le.trans hprod))]
    calc _ ≤ 528 / (Real.log t₁ * Real.log t₂) :=
          div_le_div_of_nonneg_right (ds4Psi_le2 hτ X _ rfl) (hpos.le.trans hprod)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hpos hprod
  · rw [abs_zero]; positivity

lemma ii_inner {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    (y : ℝ) : IntervalIntegrable (inner τ X y) volume (zR2 X) (x X) :=
  ii_of_bdd (M := 528 / Real.log (zR2 X) ^ 2 * (x X - zR2 X))
    (measurable_iLast (A := zR2 X) (B := x X) (F := fun p : ℝ × ℝ => F2 τ X y p.1 p.2)
      (measurable_F2 τ X y)) hZx
    fun t ht => iLast_bound (F := fun p : ℝ × ℝ => F2 τ X y p.1 p.2) (b := t) hZx fun _ hs =>
      F2_abs_le hτ hZ y ht.1 hs.1

/-- The window of `ds4Cont2` at `y`. -/
def Dn (τ : DSTable) (X : ℕ) (y t₁ : ℝ) : ℝ := inner τ X y t₁ - inner τ X (y - 1) t₁

lemma ii_Dn {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    (y : ℝ) : IntervalIntegrable (Dn τ X y) volume (zR2 X) (x X) :=
  (ii_inner hτ hZ hZx y).sub (ii_inner hτ hZ hZx (y - 1))

lemma ds4Cont2_sub (τ : DSTable) (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X)
    (hZx : zR2 X ≤ x X) (y : ℝ) :
    ds4Cont2 τ X y - ds4Cont2 τ X (y - 1) = ∫ t in zR2 X..x X, Dn τ X y t := by
  rw [ds4Cont2_eq, ds4Cont2_eq]
  exact (intervalIntegral.integral_sub (ii_inner hτ hZ hZx y) (ii_inner hτ hZ hZx (y - 1))).symm

lemma G_ii (τ : DSTable) {X : ℕ} (hτ : ds4TableOK τ) (hZ : 2 ≤ zR2 X) {t₁ : ℝ}
    (h₁ : zR2 X ≤ t₁) {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable (G τ X t₁) volume a b :=
  ii_of_bdd (measurable_G τ X t₁) hab fun u _ => by
    rw [abs_of_nonneg (G_nonneg τ hZ h₁ u)]; exact G_le hτ hZ h₁ u

lemma t_pos {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ : ℝ} (h₁ : zR2 X ≤ t₁) : 0 < t₁ := by linarith

lemma Dn_eq {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    {y : ℝ} (hy : 1 ≤ y) {t₁ : ℝ} (h₁ : zR2 X ≤ t₁) :
    Dn τ X y t₁ = ∫ u in (y - 1) / t₁..y / t₁, G τ X t₁ u := by
  have hT := t_pos hZ h₁
  unfold Dn
  rw [inner_eq τ hZ hZx (by linarith) h₁, inner_eq τ hZ hZx (by linarith) h₁]
  exact intervalIntegral.integral_interval_sub_left
    (G_ii τ hτ hZ h₁ (div_nonneg (by linarith) hT.le))
    (G_ii τ hτ hZ h₁ (div_nonneg (by linarith) hT.le))

lemma window_bound_eq {t₁ L : ℝ} :
    528 / (Real.log t₁ * L) * (1 / t₁) = 528 / L * ilg t₁ := by
  unfold ilg
  ring

lemma Dn_nonneg {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    {y : ℝ} (hy : 1 ≤ y) {t₁ : ℝ} (h₁ : zR2 X ≤ t₁) : 0 ≤ Dn τ X y t₁ := by
  have hT := t_pos hZ h₁
  rw [Dn_eq hτ hZ hZx hy h₁]
  exact intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith) hT.le)
    fun u _ => G_nonneg τ hZ h₁ u

lemma Dn_le {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    {y : ℝ} (hy : 1 ≤ y) {t₁ : ℝ} (h₁ : zR2 X ≤ t₁) :
    Dn τ X y t₁ ≤ 528 / Real.log (zR2 X) * ilg t₁ := by
  have hT := t_pos hZ h₁
  rw [Dn_eq hτ hZ hZx hy h₁, ← window_bound_eq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (y - 1) / t₁) (b := y / t₁)
    (f := G τ X t₁) (C := 528 / (Real.log t₁ * Real.log (zR2 X))) fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg τ hZ h₁ u)]
      exact G_le hτ hZ h₁ u
  have hlen : |y / t₁ - (y - 1) / t₁| = 1 / t₁ := by
    rw [← sub_div, sub_sub_cancel, abs_of_pos (one_div_pos.mpr hT)]
  rw [hlen] at h
  exact (le_abs_self _).trans h

lemma Dn_succ_eq {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    (m : ℕ) {t₁ : ℝ} (h₁ : zR2 X ≤ t₁) :
    Dn τ X ((m : ℝ) + 1) t₁ = ∫ u in (m : ℝ) * t₁⁻¹..((m : ℝ) + 1) * t₁⁻¹, G τ X t₁ u := by
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [Dn_eq hτ hZ hZx hm h₁, add_sub_cancel_right, div_eq_mul_inv, div_eq_mul_inv]

lemma Dn_var_le {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR2 X)
    (hZx : zR2 X ≤ x X) (N : ℕ) {t₁ : ℝ} (h₁ : zR2 X ≤ t₁) :
    ∑ m ∈ range N, |Dn τ X ((m : ℝ) + 2) t₁ - Dn τ X ((m : ℝ) + 1) t₁| ≤
      2571 * 528 / Real.log (zR2 X) * ilg t₁ := by
  have hT := t_pos hZ h₁
  have h := window_sum_le hτ hx hZ hZx h₁ (inv_pos.mpr hT) N
  have e : ∀ m : ℕ, Dn τ X ((m : ℝ) + 2) t₁ =
      ∫ u in ((m : ℝ) + 1) * t₁⁻¹..((m : ℝ) + 2) * t₁⁻¹, G τ X t₁ u := fun m => by
    have := Dn_succ_eq hτ hZ hZx (m + 1) h₁
    push_cast at this
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] at this
    exact this
  simp only [e, Dn_succ_eq hτ hZ hZx _ h₁]
  refine h.trans (le_of_eq ?_)
  unfold ilg
  ring

/-! ### The outer integral over `t₁` -/

lemma ii_ilg {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X) :
    IntervalIntegrable ilg volume (zR2 X) (x X) :=
  ii_of_bdd (M := (Real.log (zR2 X))⁻¹) measurable_ilg hZx fun t ht => by
    rw [abs_of_nonneg (ilg_nonneg hZ ht.1)]; exact ilg_le hZ ht.1

lemma delta_bounds {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X)
    (hZx : zR2 X ≤ x X) {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ ∫ t in zR2 X..x X, Dn τ X y t ∧
      ∫ t in zR2 X..x X, Dn τ X y t ≤
        528 / Real.log (zR2 X) * ∫ t in zR2 X..x X, ilg t := by
  constructor
  · exact intervalIntegral.integral_nonneg hZx fun t ht => Dn_nonneg hτ hZ hZx hy ht.1
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hZx (ii_Dn hτ hZ hZx y)
      ((ii_ilg hZ hZx).const_mul (528 / Real.log (zR2 X))) fun t ht => Dn_le hτ hZ hZx hy ht.1

lemma delta_var {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR2 X)
    (hZx : zR2 X ≤ x X) (N : ℕ) :
    ∑ m ∈ range N, |(∫ t in zR2 X..x X, Dn τ X ((m : ℝ) + 2) t) -
        ∫ t in zR2 X..x X, Dn τ X ((m : ℝ) + 1) t|
      ≤ 2571 * 528 / Real.log (zR2 X) * ∫ t in zR2 X..x X, ilg t := by
  have hd : ∀ m : ℕ, IntervalIntegrable (fun t => |Dn τ X ((m : ℝ) + 2) t - Dn τ X ((m : ℝ) + 1) t|)
      volume (zR2 X) (x X) := fun m =>
    ((ii_Dn hτ hZ hZx _).sub (ii_Dn hτ hZ hZx _)).abs
  have hsum : IntervalIntegrable (fun t => ∑ m ∈ range N,
      |Dn τ X ((m : ℝ) + 2) t - Dn τ X ((m : ℝ) + 1) t|) volume (zR2 X) (x X) := by
    have := IntervalIntegrable.sum (range N) (fun m _ => hd m)
    rwa [Finset.sum_fn] at this
  calc _ = ∑ m ∈ range N, |∫ t in zR2 X..x X,
          (Dn τ X ((m : ℝ) + 2) t - Dn τ X ((m : ℝ) + 1) t)| :=
        sum_congr rfl fun m _ => by
          rw [intervalIntegral.integral_sub (ii_Dn hτ hZ hZx _) (ii_Dn hτ hZ hZx _)]
    _ ≤ ∑ m ∈ range N, ∫ t in zR2 X..x X,
          |Dn τ X ((m : ℝ) + 2) t - Dn τ X ((m : ℝ) + 1) t| :=
        sum_le_sum fun m _ => intervalIntegral.abs_integral_le_integral_abs hZx
    _ = ∫ t in zR2 X..x X, ∑ m ∈ range N,
          |Dn τ X ((m : ℝ) + 2) t - Dn τ X ((m : ℝ) + 1) t| :=
        (intervalIntegral.integral_finsetSum fun m _ => hd m).symm
    _ ≤ ∫ t in zR2 X..x X, 2571 * 528 / Real.log (zR2 X) * ilg t :=
        intervalIntegral.integral_mono_on hZx hsum
          ((ii_ilg hZ hZx).const_mul (2571 * 528 / Real.log (zR2 X)))
          fun t ht => Dn_var_le hτ hx hZ hZx N ht.1
    _ = _ := intervalIntegral.integral_const_mul _ _

end Ds4Reg2

end

end Goldbach
