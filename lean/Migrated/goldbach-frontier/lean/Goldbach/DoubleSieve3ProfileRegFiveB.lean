import Goldbach.DoubleSieve3ProfileRegFiveA

/-! # DS3 · A2r: the windows `Dn` of `ds3Cont5` on the box (copy of `DoubleSieveProfileWindows`)

`Dn y = inner y - inner (y - 1)` is `Good4`; on the box it is the window integral of `G` over
`((y-1)/T, y/T]`, it lies in `[0, (1436 / log Z) · hp]` with `hp = ∏ 1/(tᵢ log tᵢ)`, and its
consecutive differences sum to at most `(2103 · 1436 / log Z) · hp`. Integrals of `hp`. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace Ds3Reg5

open Ds3Reg
open DsA1 (N4 Good4 N4_sub iLast measurable_iLast iLast_bound ii_of_bdd)

lemma measurable_F5 (τ : DSTable) (X : ℕ) (y : ℝ) :
    Measurable (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      F5 τ X y p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  unfold F5
  have m1 : Measurable (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => p.1.1.1.1) :=
    measurable_fst.fst.fst.fst
  have m2 : Measurable (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => p.1.1.1.2) :=
    measurable_fst.fst.fst.snd
  have m3 : Measurable (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => p.1.1.2) := measurable_fst.fst.snd
  have m4 : Measurable (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => p.1.2) := measurable_fst.snd
  have m5 : Measurable (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => p.2) := measurable_snd
  have hl := Real.measurable_log
  refine Measurable.ite ?_ ((measurable_ds3Psi5 τ X).div ?_) measurable_const
  · exact measurableSet_le ((((m1.mul m2).mul m3).mul m4).mul m5) measurable_const
  · exact (((((hl.comp m1).mul (hl.comp m2)).mul (hl.comp m3)).mul (hl.comp m4)).mul
      (hl.comp m5))

lemma F5_abs_le {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (y : ℝ)
    {t₁ t₂ t₃ t₄ t₅ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄)
    (h₅ : zR2 X ≤ t₅) : |F5 τ X y t₁ t₂ t₃ t₄ t₅| ≤ 1436 / Real.log (zR2 X) ^ 5 := by
  have l := logZ_pos hZ
  have hP := P4_ge hZ h₁ h₂ h₃ h₄
  have l5 := log_ge hZ h₅
  have hprod : Real.log (zR2 X) ^ 5 ≤ P4 t₁ t₂ t₃ t₄ * Real.log t₅ := by
    calc Real.log (zR2 X) ^ 5 = Real.log (zR2 X) ^ 4 * Real.log (zR2 X) := by ring
      _ ≤ _ := mul_le_mul hP l5 l.le ((pow_pos l 4).le.trans hP)
  have hpos : 0 < Real.log (zR2 X) ^ 5 := pow_pos l 5
  unfold F5
  split_ifs
  · change |_ / (P4 t₁ t₂ t₃ t₄ * Real.log t₅)| ≤ _
    rw [abs_of_nonneg (div_nonneg (ds3Psi_nonneg τ X 5 _) (hpos.le.trans hprod))]
    calc _ ≤ 1436 / (P4 t₁ t₂ t₃ t₄ * Real.log t₅) :=
          div_le_div_of_nonneg_right (ds3Psi_le5 hτ X _ rfl) (hpos.le.trans hprod)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hpos hprod
  · rw [abs_zero]; positivity

lemma good4_inner {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    (y : ℝ) : Good4 (zR2 X) (x X) (inner τ X y) := by
  refine ⟨measurable_iLast (measurable_F5 τ X y), 1436 / Real.log (zR2 X) ^ 5 * (x X - zR2 X),
    fun t₁ h₁ t₂ h₂ t₃ h₃ t₄ h₄ => ?_⟩
  exact iLast_bound (F := fun p => F5 τ X y p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (b := (((t₁, t₂), t₃), t₄)) hZx fun s hs =>
      F5_abs_le hτ hZ y h₁.1 h₂.1 h₃.1 h₄.1 hs.1

/-- The window of `ds3Cont5` at `y`. -/
def Dn (τ : DSTable) (X : ℕ) (y t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  inner τ X y t₁ t₂ t₃ t₄ - inner τ X (y - 1) t₁ t₂ t₃ t₄

lemma good4_Dn {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    (y : ℝ) : Good4 (zR2 X) (x X) (Dn τ X y) :=
  (good4_inner hτ hZ hZx y).sub (good4_inner hτ hZ hZx (y - 1))

lemma ds3Cont5_sub (τ : DSTable) (hτ : ds3TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X)
    (hZx : zR2 X ≤ x X) (y : ℝ) :
    ds3Cont5 τ X y - ds3Cont5 τ X (y - 1) = N4 (zR2 X) (x X) (Dn τ X y) := by
  rw [ds3Cont5_eq, ds3Cont5_eq]
  exact (N4_sub (good4_inner hτ hZ hZx y) (good4_inner hτ hZ hZx (y - 1)) hZx).symm

lemma G_ii (τ : DSTable) {X : ℕ} (hτ : ds3TableOK τ) (hZ : 2 ≤ zR2 X) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄) {a b : ℝ}
    (hab : a ≤ b) : IntervalIntegrable (G τ X t₁ t₂ t₃ t₄) volume a b :=
  ii_of_bdd (measurable_G τ X t₁ t₂ t₃ t₄) hab fun u _ => by
    rw [abs_of_nonneg (G_nonneg τ hZ h₁ h₂ h₃ h₄ u)]; exact G_le hτ hZ h₁ h₂ h₃ h₄ u

lemma T_pos {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂)
    (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄) : 0 < t₁ * t₂ * t₃ * t₄ := by
  have a : 0 < t₁ := by linarith
  have b : 0 < t₂ := by linarith
  have c : 0 < t₃ := by linarith
  have d : 0 < t₄ := by linarith
  positivity

lemma Dn_eq {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    {y : ℝ} (hy : 1 ≤ y) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃)
    (h₄ : zR2 X ≤ t₄) :
    Dn τ X y t₁ t₂ t₃ t₄ = ∫ u in (y - 1) / (t₁ * t₂ * t₃ * t₄)..y / (t₁ * t₂ * t₃ * t₄),
      G τ X t₁ t₂ t₃ t₄ u := by
  have hT := T_pos hZ h₁ h₂ h₃ h₄
  unfold Dn
  rw [inner_eq τ hZ hZx (by linarith) h₁ h₂ h₃ h₄, inner_eq τ hZ hZx (by linarith) h₁ h₂ h₃ h₄]
  exact intervalIntegral.integral_interval_sub_left
    (G_ii τ hτ hZ h₁ h₂ h₃ h₄ (div_nonneg (by linarith) hT.le))
    (G_ii τ hτ hZ h₁ h₂ h₃ h₄ (div_nonneg (by linarith) hT.le))

/-- `∏ 1 / (tᵢ log tᵢ)`. -/
def hp (t₁ t₂ t₃ t₄ : ℝ) : ℝ := ilg t₁ * ilg t₂ * ilg t₃ * ilg t₄

lemma window_bound_eq {t₁ t₂ t₃ t₄ L : ℝ} :
    1436 / (P4 t₁ t₂ t₃ t₄ * L) * (1 / (t₁ * t₂ * t₃ * t₄)) = 1436 / L * hp t₁ t₂ t₃ t₄ := by
  unfold P4 hp ilg
  ring

lemma Dn_nonneg {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    {y : ℝ} (hy : 1 ≤ y) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃)
    (h₄ : zR2 X ≤ t₄) : 0 ≤ Dn τ X y t₁ t₂ t₃ t₄ := by
  have hT := T_pos hZ h₁ h₂ h₃ h₄
  rw [Dn_eq hτ hZ hZx hy h₁ h₂ h₃ h₄]
  exact intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith) hT.le)
    fun u _ => G_nonneg τ hZ h₁ h₂ h₃ h₄ u

lemma Dn_le {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    {y : ℝ} (hy : 1 ≤ y) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃)
    (h₄ : zR2 X ≤ t₄) : Dn τ X y t₁ t₂ t₃ t₄ ≤ 1436 / Real.log (zR2 X) * hp t₁ t₂ t₃ t₄ := by
  have hT := T_pos hZ h₁ h₂ h₃ h₄
  rw [Dn_eq hτ hZ hZx hy h₁ h₂ h₃ h₄, ← window_bound_eq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (y - 1) / (t₁ * t₂ * t₃ * t₄)) (b := y / (t₁ * t₂ * t₃ * t₄))
    (f := G τ X t₁ t₂ t₃ t₄) (C := 1436 / (P4 t₁ t₂ t₃ t₄ * Real.log (zR2 X))) fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg τ hZ h₁ h₂ h₃ h₄ u)]
      exact G_le hτ hZ h₁ h₂ h₃ h₄ u
  have hlen : |y / (t₁ * t₂ * t₃ * t₄) - (y - 1) / (t₁ * t₂ * t₃ * t₄)| =
      1 / (t₁ * t₂ * t₃ * t₄) := by
    rw [← sub_div, sub_sub_cancel, abs_of_pos (one_div_pos.mpr hT)]
  rw [hlen] at h
  exact (le_abs_self _).trans h

lemma Dn_succ_eq {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X)
    (m : ℕ) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃)
    (h₄ : zR2 X ≤ t₄) :
    Dn τ X ((m : ℝ) + 1) t₁ t₂ t₃ t₄ = ∫ u in (m : ℝ) * (t₁ * t₂ * t₃ * t₄)⁻¹..((m : ℝ) + 1) *
      (t₁ * t₂ * t₃ * t₄)⁻¹, G τ X t₁ t₂ t₃ t₄ u := by
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [Dn_eq hτ hZ hZx hm h₁ h₂ h₃ h₄, add_sub_cancel_right, div_eq_mul_inv, div_eq_mul_inv]

lemma Dn_var_le {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR2 X)
    (hZx : zR2 X ≤ x X) (N : ℕ) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂)
    (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄) :
    ∑ m ∈ range N, |Dn τ X ((m : ℝ) + 2) t₁ t₂ t₃ t₄ - Dn τ X ((m : ℝ) + 1) t₁ t₂ t₃ t₄| ≤
      2103 * 1436 / Real.log (zR2 X) * hp t₁ t₂ t₃ t₄ := by
  have hT := T_pos hZ h₁ h₂ h₃ h₄
  have h := window_sum_le hτ hx hZ hZx h₁ h₂ h₃ h₄ (inv_pos.mpr hT) N
  have e : ∀ m : ℕ, Dn τ X ((m : ℝ) + 2) t₁ t₂ t₃ t₄ =
      ∫ u in ((m : ℝ) + 1) * (t₁ * t₂ * t₃ * t₄)⁻¹..((m : ℝ) + 2) * (t₁ * t₂ * t₃ * t₄)⁻¹,
        G τ X t₁ t₂ t₃ t₄ u := fun m => by
    have := Dn_succ_eq hτ hZ hZx (m + 1) h₁ h₂ h₃ h₄
    push_cast at this
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] at this
    exact this
  simp only [e, Dn_succ_eq hτ hZ hZx _ h₁ h₂ h₃ h₄]
  refine h.trans (le_of_eq ?_)
  unfold P4 hp ilg
  field_simp

/-! ### Integrals of `hp` -/

lemma good4_hp {X : ℕ} (hZ : 2 ≤ zR2 X) (K : ℝ) :
    Good4 (zR2 X) (x X) (fun a b c d => K * hp a b c d) := by
  refine ⟨?_, |K| * (Real.log (zR2 X))⁻¹ ^ 4, fun a ha b hb c hc d hd => ?_⟩
  · have m := measurable_ilg
    exact measurable_const.mul ((((m.comp measurable_fst.fst.fst).mul
      (m.comp measurable_fst.fst.snd)).mul (m.comp measurable_fst.snd)).mul (m.comp measurable_snd))
  · have e1 := ilg_nonneg hZ ha.1
    have e2 := ilg_nonneg hZ hb.1
    have e3 := ilg_nonneg hZ hc.1
    have e4 := ilg_nonneg hZ hd.1
    rw [abs_mul]
    gcongr
    unfold hp
    rw [abs_of_nonneg (by positivity), pow_succ, pow_succ, pow_succ, pow_one]
    have f1 := ilg_le hZ ha.1
    have f2 := ilg_le hZ hb.1
    have f3 := ilg_le hZ hc.1
    have f4 := ilg_le hZ hd.1
    have l := inv_nonneg.mpr (logZ_pos hZ).le
    gcongr

lemma N4_hp (A B K : ℝ) : N4 A B (fun a b c d => K * hp a b c d) = K * (∫ t in A..B, ilg t) ^ 4 := by
  unfold DsA1.N4 hp
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  ring

end Ds3Reg5

end

end Goldbach
