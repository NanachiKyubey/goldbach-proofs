import Goldbach.SieveRange2BuchstabAuxDelay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Goldbach.SieveRange2Buchstab

open MeasureTheory
open scoped Interval

private lemma log_lt_of_quadratic_exp {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x < 1 + y + y ^ 2 / 2) : Real.log x < y :=
  (Real.log_lt_iff_lt_exp hx).2 (h.trans_le (Real.quadratic_le_exp_of_nonneg hy))

private lemma interval_bounds {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Set.Icc a b, c ≤ f x ∧ f x ≤ d) :
    (b - a) * c ≤ (∫ v in a..b, f v) ∧ (∫ v in a..b, f v) ≤ (b - a) * d := by
  have hc := intervalIntegral.integral_mono_on hab intervalIntegrable_const hf (fun x hx => (h x hx).1)
  have hd := intervalIntegral.integral_mono_on hab hf intervalIntegrable_const (fun x hx => (h x hx).2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using And.intro hc hd

private lemma omega_second {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 3) :
    u * sr2Omega u = 1 + Real.log (u - 1) := by
  have h₁ : 1 ≤ u - 1 := by linarith [hu.1]
  have h₂ : u - 1 ≤ 2 := by linarith [hu.2]
  rw [omega_delay ⟨hu.1, hu.2.trans (by norm_num)⟩]
  rw [intervalIntegral.integral_congr (g := fun w => 1 / w) (fun w hw =>
    omega_initial (by rw [Set.uIcc_of_le h₁] at hw; exact ⟨hw.1, hw.2.trans h₂⟩))]
  rw [integral_one_div_of_pos (a := 1) (b := u - 1) (by norm_num) (by linarith), div_one]

private lemma omega_second_bounds {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 3) :
    1 / 2 ≤ sr2Omega u ∧ sr2Omega u ≤ 3 / 5 := by
  have hEq := omega_second hu
  have h₁ : 1 ≤ u - 1 := by linarith [hu.1]
  have h₂ : u - 1 ≤ 2 := by linarith [hu.2]
  have hp : 0 < u - 1 := by linarith
  have hloglo : (u - 1 - 1) / 2 ≤ Real.log (u - 1) := by
    calc
      _ ≤ (u - 1 - 1) / (u - 1) := div_le_div_of_nonneg_left (by linarith) hp h₂
      _ = 1 - (u - 1)⁻¹ := by field_simp
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hp
  have hloghi : Real.log (u - 1) ≤ 3 / 5 * (u - 1) - 2 / 5 := by
    have hTangent := Real.log_le_sub_one_of_pos (show 0 < (3 / 5 : ℝ) * (u - 1) by positivity)
    rw [Real.log_mul (by norm_num) hp.ne', show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num,
      Real.log_inv] at hTangent
    have hAt : Real.log (5 / 3) < 3 / 5 := log_lt_of_quadratic_exp (by norm_num) (by norm_num) (by norm_num)
    norm_num at hTangent
    linarith only [hTangent, hAt]
  have hu₀ : 0 < u := by linarith
  constructor
  · apply (mul_le_mul_iff_left₀ hu₀).mp
    linarith only [hEq, hloglo]
  · apply (mul_le_mul_iff_left₀ hu₀).mp
    linarith only [hEq, hloghi]

private lemma extend_bounds {a : ℝ} (ha : 3 ≤ a) (ha₆ : a + 1 ≤ 6)
    (h : ∀ x ∈ Set.Icc (2 : ℝ) a, 1 / 2 ≤ sr2Omega x ∧ sr2Omega x ≤ 3 / 5) :
    ∀ u ∈ Set.Icc (2 : ℝ) (a + 1), 1 / 2 ≤ sr2Omega u ∧ sr2Omega u ≤ 3 / 5 := by
  intro u hu
  by_cases hua : u ≤ a
  · exact h u ⟨hu.1, hua⟩
  have hab := le_of_not_ge hua
  have hStep := omega_step (by linarith : (2 : ℝ) ≤ a) hab (hu.2.trans ha₆)
  have hi := omega_intervalIntegrable (a := a - 1) (b := u - 1)
    ⟨by linarith, by linarith⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hInt := interval_bounds (sub_le_sub_right hab 1) hi fun w hw =>
    h w ⟨by linarith [hw.1], by linarith [hw.2, hu.2]⟩
  have ha' := h a ⟨by linarith, le_rfl⟩
  have ha₀ : 0 ≤ a := by linarith
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  exact ⟨(mul_le_mul_iff_left₀ hu₀).mp (by linarith [mul_le_mul_of_nonneg_left ha'.1 ha₀, hInt.1]),
    (mul_le_mul_iff_left₀ hu₀).mp (by linarith [mul_le_mul_of_nonneg_left ha'.2 ha₀, hInt.2])⟩

lemma omega_coarse : ∀ u ∈ Set.Icc (2 : ℝ) 6, 1 / 2 ≤ sr2Omega u ∧ sr2Omega u ≤ 3 / 5 := by
  have h₄ := extend_bounds (a := 3) (by norm_num) (by norm_num) (fun _ => omega_second_bounds)
  have h₅ := extend_bounds (a := 4) (by norm_num) (by norm_num) (by norm_num at h₄ ⊢; exact h₄)
  have h₆ := extend_bounds (a := 5) (by norm_num) (by norm_num) (by norm_num at h₅ ⊢; exact h₅)
  norm_num at h₆ ⊢
  exact h₆

private lemma omega_lower {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 6) : 1 / 2 ≤ sr2Omega u := by
  by_cases h : u ≤ 2
  · rw [omega_initial ⟨hu.1, h⟩, le_div_iff₀ (by linarith [hu.1])]
    linarith
  · exact (omega_coarse u ⟨le_of_not_ge h, hu.2⟩).1

private lemma omega_delta_lower {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 6) :
    -(b - a) / 20 ≤ sr2Omega b - sr2Omega a := by
  have hi := omega_intervalIntegrable (a := a - 1) (b := b - 1)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hInt := intervalIntegral.integral_mono_on (sub_le_sub_right hab 1)
    (f := fun _ => (1 / 2 : ℝ)) intervalIntegrable_const hi fun w hw =>
      omega_lower ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  apply (mul_le_mul_iff_left₀ (by linarith : 0 < b)).mp
  nlinarith only [omega_step ha hab hb, hInt,
    mul_le_mul_of_nonneg_left (omega_coarse a ⟨ha, hab.trans hb⟩).2 (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b - 2 by linarith)]

private lemma omega_delta_upper {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 6) :
    sr2Omega b - sr2Omega a ≤ (b - a) / 40 := by
  have hi := omega_intervalIntegrable (a := a - 1) (b := b - 1)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hInt := intervalIntegral.integral_mono_on (sub_le_sub_right hab 1)
    (g := fun _ => (3 / 5 : ℝ)) hi intervalIntegrable_const fun w hw =>
      (omega_coarse w ⟨by linarith [hw.1], by linarith [hw.2]⟩).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  have ha' : 2 ≤ a := by linarith
  apply (mul_le_mul_iff_left₀ (by linarith : 0 < b)).mp
  nlinarith only [omega_step ha' hab hb, hInt,
    mul_le_mul_of_nonneg_left (omega_coarse a ⟨ha', hab.trans hb⟩).1 (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b - 4 by linarith)]

private lemma mark_reflect (u : ℝ) :
    sr2MarkIntegral u = ∫ v in (1 : ℝ)..(u / 2), sr2Omega (u - v) / v := by
  unfold sr2MarkIntegral
  simpa only [sub_sub_cancel, show u - u / 2 = u / 2 by ring] using
    intervalIntegral.integral_comp_sub_left (a := u / 2) (b := u - 1)
      (fun v => sr2Omega (u - v) / v) u

lemma t_mul_b_eq {t : ℝ} (ht : 0 < t) :
    t * sr2B t = sr2Omega (1 / t) - sr2MarkIntegral (1 / t) := by
  rw [sr2B, mul_comm t, div_mul_cancel₀ _ ht.ne', mark_reflect]
  congr 1
  have h := intervalIntegral.integral_comp_div (a := t) (b := (1 / 2 : ℝ))
    (fun v => sr2Omega (1 / t - v) / v) ht.ne'
  simp only [div_self ht.ne', smul_eq_mul, show (1 / 2 : ℝ) / t = (1 / t) / 2 by ring,
    ← intervalIntegral.integral_const_mul, ← sub_div] at h
  have hEq (v : ℝ) : sr2Omega ((1 - v) / t) / (v / t) = t * (sr2Omega ((1 - v) / t) / v) := by
    rw [div_div_eq_mul_div, mul_comm (sr2Omega _) t, mul_div_assoc]
  simp_rw [hEq] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  exact (mul_right_inj' ht.ne').mp h

private lemma mark_intervalIntegrable {u a b : ℝ} (hu : 3 ≤ u) (hu' : u ≤ 11 / 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ u / 2) :
    IntervalIntegrable (fun v => sr2Omega (u - v) / v) volume a b := by
  have hm : Set.MapsTo (fun v => u - v) (Set.Icc a b) (Set.Icc (1 : ℝ) 6) :=
    fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  exact ((omega_continuousOn.comp (continuous_const.sub continuous_id).continuousOn hm).div
    continuousOn_id (fun _ hv => ((by linarith : 0 < a).trans_le hv.1).ne')).intervalIntegrable_of_Icc hab

private lemma const_div_intervalIntegrable (c : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun v : ℝ => c / v) volume a b :=
  (continuousOn_const.div continuousOn_id (fun _ hv => (ha.trans_le hv.1).ne')).intervalIntegrable_of_Icc hab

private lemma integral_const_div (c : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ v in (1 : ℝ)..b, c / v) = c * Real.log b := by
  simp_rw [div_eq_mul_one_div c, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos (a := 1) (by norm_num) hb, div_one]

lemma sign_small {u : ℝ} (hu : 3 ≤ u) (hu' : u ≤ 4) :
    1 / 30 ≤ sr2Omega u - sr2MarkIntegral u := by
  have h₁ : (1 : ℝ) ≤ u / 2 := by linarith
  have hi := mark_intervalIntegrable hu (by linarith) le_rfl h₁ le_rfl
  have hMark := intervalIntegral.integral_mono_on h₁ hi
    (const_div_intervalIntegrable (2 / 3) (by norm_num) h₁) fun v hv => by
      apply (div_le_div_iff_of_pos_right (by linarith [hv.1] : 0 < v)).mpr
      have hLow : 3 / 2 ≤ u - v := by linarith [hv.2]
      by_cases h : u - v ≤ 2
      · rw [omega_initial ⟨by linarith, h⟩, div_le_iff₀ (by linarith)]
        linarith
      · exact (omega_coarse (u - v) ⟨le_of_not_ge h, by linarith [hv.1]⟩).2.trans (by norm_num)
  have hLog₂ : Real.log 2 < 7 / 10 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (7 : ℝ) / 10) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hLog := (Real.log_le_log (by linarith : 0 < u / 2) (by linarith : u / 2 ≤ 2)).trans hLog₂.le
  rw [mark_reflect]
  rw [integral_const_div (2 / 3) (b := u / 2) (by linarith)] at hMark
  linarith only [hMark, hLog, (omega_coarse u ⟨by linarith, by linarith⟩).1]

/-- A finite-increment comparison on the whole upper range, including its left endpoint. -/
lemma sign_antitone {u v : ℝ} (hu : 4 ≤ u) (huv : u ≤ v) (hv : v ≤ 11 / 2) :
    sr2Omega v - sr2MarkIntegral v ≤ sr2Omega u - sr2MarkIntegral u := by
  have h₁ : (1 : ℝ) ≤ u / 2 := by linarith
  have huv' : u / 2 ≤ v / 2 := by linarith
  have hIu := mark_intervalIntegrable (u := u) (by linarith) (by linarith) le_rfl h₁ le_rfl
  have hIv := mark_intervalIntegrable (u := v) (by linarith) hv le_rfl h₁ huv'
  have hIv' := mark_intervalIntegrable (u := v) (by linarith) hv h₁ huv' le_rfl
  have hOld := intervalIntegral.integral_mono_on h₁
    (const_div_intervalIntegrable (-(v - u) / 20) (by norm_num) h₁) (hIv.sub hIu) fun w hw => by
      rw [← sub_div]
      refine (div_le_div_iff_of_pos_right (by linarith [hw.1] : 0 < w)).mpr ?_
      have hDelta := omega_delta_lower (a := u - w) (b := v - w) (by linarith [hw.2])
        (by linarith) (by linarith [hw.1])
      rwa [show v - w - (u - w) = v - u by ring] at hDelta
  rw [integral_const_div _ (b := u / 2) (by linarith), intervalIntegral.integral_sub hIv hIu] at hOld
  have hNew := intervalIntegral.integral_mono_on huv' (f := fun _ => (2 / 11 : ℝ))
    intervalIntegrable_const hIv' fun w hw => by
      apply (le_div_iff₀ (by linarith [hw.1] : 0 < w)).mpr
      have hOmega := (omega_coarse (v - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩).1
      linarith [hw.2]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hNew
  have hLog : Real.log (u / 2) ≤ 6 / 5 :=
    (Real.log_le_log (by linarith) (show u / 2 ≤ 11 / 4 by linarith)).trans
      (log_lt_of_quadratic_exp (by norm_num) (by norm_num) (by norm_num)).le
  have hLog' := mul_le_mul_of_nonpos_left hLog (show -(v - u) / 20 ≤ 0 by linarith)
  rw [mark_reflect v, mark_reflect u, ← intervalIntegral.integral_add_adjacent_intervals hIv hIv']
  linarith only [hOld, hNew, hLog', omega_delta_upper hu huv (by linarith), huv]

end Goldbach.SieveRange2Buchstab
