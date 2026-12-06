import Goldbach.DoubleSieve4ProfileRegBasic

/-! # DS4 · A2r: cells, thin bits, the rank of the last factor, generic window variation

* measurability of `ds4CellX`, `ds4Thin`, and the thin bit `th`;
* the rank `rk X u` of a real: `0` below `Z`, `1 + 2·cell + thin ∈ [1, 1284]` on `(Z, x]`, `1285` above
  (monotone, `≤ 1285` values);
* `hf X u = 1 / log (max u Z)` (antitone, `≤ 1 / log Z`);
* `window_sum_gen`: the windows of `q · hf` of any length `δ`, with `q` constant on the rank classes
  and `|q| ≤ M`, have variation `≤ δ · (2·1285 + 1) · M / log Z`;
* `ilg` and its integral `log log x - log log Z`. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace Ds4Reg

/-! ### Cells and thin bits -/

/-- Thin bit of a real. -/
def th (X : ℕ) (t : ℝ) : ℝ := if ds4Thin X t then 1 else 0

lemma th_nonneg (X : ℕ) (t : ℝ) : 0 ≤ th X t := by unfold th; split_ifs <;> norm_num

lemma th_le_one (X : ℕ) (t : ℝ) : th X t ≤ 1 := by unfold th; split_ifs <;> norm_num

lemma measurable_cellX (X : ℕ) : Measurable (ds4CellX X) := by
  unfold ds4CellX
  exact Measurable.nat_floor ((measurable_const.mul Real.measurable_log).div_const _)

lemma measurableSet_thin (X : ℕ) : MeasurableSet {t : ℝ | ds4Thin X t} := by
  unfold ds4Thin
  refine measurableSet_le ?_ (measurable_const.mul measurable_id)
  exact (Measurable.of_discrete (f := fun n : ℕ => x X ^ (((n : ℝ) + 1) / 641))).comp
    (measurable_cellX X)

lemma measurable_th (X : ℕ) : Measurable (th X) := by
  unfold th
  exact Measurable.ite (measurableSet_thin X) measurable_const measurable_const

lemma cellX_le {X : ℕ} (hx : 1 < x X) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ x X) :
    ds4CellX X u ≤ 641 := by
  unfold ds4CellX
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have h1 : 641 * Real.log u / Real.log (x X) ≤ 641 := by
    rw [div_le_iff₀ hl]
    nlinarith [Real.log_le_log hu0 hu]
  have := Nat.floor_le_floor h1
  simpa using this

lemma cellX_mono {X : ℕ} (hx : 1 < x X) {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) :
    ds4CellX X u ≤ ds4CellX X v := by
  unfold ds4CellX
  apply Nat.floor_le_floor
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 huv) (by norm_num)) hl.le

/-! ### The rank of the last factor -/

/-- Rank of the last factor. -/
def rk (X : ℕ) (u : ℝ) : ℕ :=
  if u ≤ zR2 X then 0
  else if u ≤ x X then 1 + 2 * ds4CellX X u + (if ds4Thin X u then 1 else 0) else 1285

lemma rk_le {X : ℕ} (hx : 1 < x X) (hZ : 0 < zR2 X) (u : ℝ) : rk X u ≤ 1285 := by
  unfold rk
  split_ifs with h1 h2 h3
  · omega
  · have := cellX_le hx (hZ.trans (not_le.mp h1)) h2
    omega
  · have := cellX_le hx (hZ.trans (not_le.mp h1)) h2
    omega
  · omega

lemma rk_mono {X : ℕ} (hx : 1 < x X) (hZ : 0 < zR2 X) : Monotone (rk X) := by
  intro u v huv
  unfold rk
  by_cases hu1 : u ≤ zR2 X
  · rw [if_pos hu1]; exact Nat.zero_le _
  rw [if_neg hu1]
  have hu0 : 0 < u := hZ.trans (not_le.mp hu1)
  have hv1 : ¬ v ≤ zR2 X := fun h => hu1 (huv.trans h)
  rw [if_neg hv1]
  by_cases hu2 : u ≤ x X
  · rw [if_pos hu2]
    have hcu := cellX_le hx hu0 hu2
    by_cases hv2 : v ≤ x X
    · rw [if_pos hv2]
      have hc := cellX_mono hx hu0 huv
      rcases eq_or_lt_of_le hc with he | hlt
      · have hth : ds4Thin X u → ds4Thin X v := fun h => by
          unfold ds4Thin at h ⊢
          rw [← he]
          linarith
        rw [← he]
        split_ifs with a b <;> first | omega | exact absurd (hth a) b
      · split_ifs <;> omega
    · rw [if_neg hv2]; split_ifs <;> omega
  · have hv2 : ¬ v ≤ x X := fun h => hu2 (huv.trans h)
    rw [if_neg hu2, if_neg hv2]

lemma rk_bot {X : ℕ} {w : ℝ} (h : w ≤ zR2 X) : rk X w = 0 := by unfold rk; rw [if_pos h]

lemma rk_top {X : ℕ} {w : ℝ} (hZx : zR2 X ≤ x X) (h : x X < w) : rk X w = 1285 := by
  unfold rk; rw [if_neg (by linarith), if_neg (not_le.mpr h)]

lemma rk_mid {X : ℕ} (hx : 1 < x X) (hZ : 0 < zR2 X) {w : ℝ} (h1 : zR2 X < w) (h2 : w ≤ x X) :
    1 ≤ rk X w ∧ rk X w ≤ 1284 := by
  have := cellX_le hx (hZ.trans h1) h2
  unfold rk
  rw [if_neg (not_le.mpr h1), if_pos h2]
  split_ifs <;> omega

lemma not_mem_cases {X : ℕ} {w : ℝ} (h : w ∉ Ioc (zR2 X) (x X)) : w ≤ zR2 X ∨ x X < w := by
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
  exact h

/-- Two reals in `(Z, x]` of the same rank have the same cell and the same thin bit. -/
lemma rk_eq_mid {X : ℕ} {u v : ℝ} (hu : u ∈ Ioc (zR2 X) (x X)) (hv : v ∈ Ioc (zR2 X) (x X))
    (h : rk X u = rk X v) : ds4CellX X u = ds4CellX X v ∧ th X u = th X v := by
  have h' := h
  unfold rk at h'
  rw [if_neg (not_le.mpr hu.1), if_pos hu.2, if_neg (not_le.mpr hv.1), if_pos hv.2] at h'
  have hc : ds4CellX X u = ds4CellX X v := by split_ifs at h' <;> omega
  refine ⟨hc, ?_⟩
  unfold th
  by_cases a : ds4Thin X u <;> by_cases b : ds4Thin X v <;> simp [a, b] at h' ⊢ <;> omega

/-! ### The logarithmic factor -/

/-- The logarithmic part of the profile of the last factor. -/
def hf (X : ℕ) (u : ℝ) : ℝ := (Real.log (max u (zR2 X)))⁻¹

lemma hf_anti {X : ℕ} (hZ : 2 ≤ zR2 X) : Antitone (hf X) := by
  intro u v huv
  unfold hf
  have h0 : 0 < Real.log (max u (zR2 X)) :=
    Real.log_pos (by linarith [le_max_right u (zR2 X)])
  exact inv_anti₀ h0 (Real.log_le_log (by linarith [le_max_right u (zR2 X)])
    (max_le_max huv le_rfl))

lemma hf_nonneg {X : ℕ} (hZ : 2 ≤ zR2 X) (u : ℝ) : 0 ≤ hf X u := by
  unfold hf
  exact inv_nonneg.mpr (Real.log_nonneg (by linarith [le_max_right u (zR2 X)]))

lemma hf_le {X : ℕ} (hZ : 2 ≤ zR2 X) (u : ℝ) : hf X u ≤ (Real.log (zR2 X))⁻¹ := by
  unfold hf
  exact inv_anti₀ (logZ_pos hZ) (Real.log_le_log (by linarith) (le_max_right _ _))

/-- Variation of the windows of `q · hf` of length `δ`, for `q` constant on the rank classes. -/
lemma window_sum_gen {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR2 X) {q : ℝ → ℝ} {M : ℝ}
    (hqr : ∀ u v, rk X u = rk X v → q u = q v) (hqM : ∀ u, |q u| ≤ M)
    (hmeas : Measurable (fun u => q u * hf X u)) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ n ∈ range N, |(∫ u in ((n : ℝ) + 1) * δ..((n : ℝ) + 2) * δ, q u * hf X u) -
      ∫ u in (n : ℝ) * δ..((n : ℝ) + 1) * δ, q u * hf X u| ≤
      δ * ((2 * M * 1285 + M) * (Real.log (zR2 X))⁻¹) := by
  have hZ0 : 0 < zR2 X := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hqM 0)
  refine DsA1.window_var_le hmeas (M := M * (Real.log (zR2 X))⁻¹) (fun u => ?_) hδ N ?_
  · rw [abs_mul, abs_of_nonneg (hf_nonneg hZ u)]
    exact mul_le_mul (hqM u) (hf_le hZ u) (hf_nonneg hZ u) hM
  · intro s _
    have := DsA1.bv_of_rank (q := q) (h := hf X) (r := rk X) (R := 1285) (M := M)
      (H := (Real.log (zR2 X))⁻¹) (rk_mono hx hZ0) (rk_le hx hZ0) hqr hqM
      (hf_anti hZ) (hf_nonneg hZ) (hf_le hZ) (fun n => s + n * δ) (fun a b hab => by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        dsimp only
        nlinarith) N
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using this

/-! ### `1 / (t log t)` -/

/-- `1 / (t log t)`. -/
def ilg (t : ℝ) : ℝ := t⁻¹ / Real.log t

lemma measurable_ilg : Measurable ilg := measurable_inv.div Real.measurable_log

lemma ilg_nonneg {X : ℕ} (hZ : 2 ≤ zR2 X) {t : ℝ} (ht : zR2 X ≤ t) : 0 ≤ ilg t := by
  unfold ilg
  exact div_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg (by linarith))

lemma ilg_le {X : ℕ} (hZ : 2 ≤ zR2 X) {t : ℝ} (ht : zR2 X ≤ t) :
    ilg t ≤ (Real.log (zR2 X))⁻¹ := by
  unfold ilg
  have l := logZ_pos hZ
  have lt := log_ge hZ ht
  rw [div_eq_mul_inv]
  calc t⁻¹ * (Real.log t)⁻¹ ≤ 1 * (Real.log (zR2 X))⁻¹ := by
        gcongr
        · exact inv_nonneg.mpr (l.le.trans lt)
        · exact inv_le_one_of_one_le₀ (by linarith)
    _ = _ := one_mul _

lemma integral_ilg {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X) :
    ∫ t in zR2 X..x X, ilg t = Real.log (Real.log (x X)) - Real.log (Real.log (zR2 X)) := by
  have hpos : ∀ t ∈ uIcc (zR2 X) (x X), 2 ≤ t := fun t ht => by
    rw [uIcc_of_le hZx] at ht; linarith [ht.1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (Real.log t))
    (fun t ht => ?_) ?_
  · have h2 := hpos t ht
    exact (Real.hasDerivAt_log (by linarith)).log (Real.log_pos (by linarith)).ne'
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (continuousOn_inv₀.mono fun t ht => ?_)
      (Real.continuousOn_log.mono fun t ht => ?_) fun t ht => ?_
    · have := hpos t ht; simp only [mem_compl_iff, mem_singleton_iff]; linarith
    · have := hpos t ht; simp only [mem_compl_iff, mem_singleton_iff]; linarith
    · have := hpos t ht; exact (Real.log_pos (by linarith)).ne'

/-- `0 ≤ I ≤ 641/83` and `log x / log Z ≤ 641/83`. -/
lemma I_bounds {X : ℕ} (hX : 16 ≤ X) :
    0 ≤ ∫ t in zR2 X..x X, ilg t ∧ ∫ t in zR2 X..x X, ilg t ≤ 641 / 83 ∧
      Real.log (x X) / Real.log (zR2 X) ≤ 641 / 83 := by
  obtain ⟨hZ, hZx, hx, hlog⟩ := zR2_facts hX
  have l := logZ_pos hZ
  have hl : Real.log (zR2 X) ≤ Real.log (x X) := Real.log_le_log (by linarith) hZx
  have hratio : Real.log (x X) / Real.log (zR2 X) ≤ 641 / 83 := by
    rw [div_le_iff₀ l]; linarith
  rw [integral_ilg hZ hZx]
  refine ⟨sub_nonneg.mpr (Real.log_le_log l hl), ?_, hratio⟩
  rw [← Real.log_div (by linarith) l.ne']
  have := Real.log_le_sub_one_of_pos (div_pos (l.trans_le hl) l)
  linarith

/-! ### The trapezoid and sums -/

lemma dsRw_lip (X : ℕ) (hx : 0 < x X) (t t' : ℝ) :
    |dsRw X t - dsRw X t'| ≤ 1024 / x X * |t - t'| := by
  have hd : 0 < x X / 1024 := by positivity
  unfold dsRw
  have ha : |(t - (x X / 4 - x X / 1024)) / (x X / 1024) -
      (t' - (x X / 4 - x X / 1024)) / (x X / 1024)| = 1024 / x X * |t - t'| := by
    rw [← sub_div, abs_div, abs_of_pos hd]; field_simp; ring_nf
  have hb : |(x X / 2 + x X / 1024 - t) / (x X / 1024) -
      (x X / 2 + x X / 1024 - t') / (x X / 1024)| = 1024 / x X * |t - t'| := by
    rw [← sub_div, abs_div, abs_of_pos hd, abs_sub_comm]; field_simp; ring_nf
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [ha, hb, max_self]

lemma sum_Icc_one_eq (f : ℕ → ℝ) (N : ℕ) : ∑ n ∈ Icc 1 N, f n = ∑ m ∈ range N, f (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    exact (Finset.sum_range_succ (fun m => f (m + 1)) N).symm

end Ds4Reg

end

end Goldbach
