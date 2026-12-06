import Goldbach.DoubleSieveProfileVar

/-! # Double sieve · A1: the rank of the last factor and the window bounds

`G = q · h` with `q` a function of the monotone rank `rk` (below `Z`; cell and thin bit inside
`(Z, x]`; above `x`) and `h u = 1 / log (max u Z)` antitone. Hence the windows of `G` of length
`1/T` have variation `≤ (1/T) · 1207 · 765 / (P4 log Z)` (`window_sum_le`), and each window is
`≤ (1/T) · 765 / (P4 log Z)` (`window_le`). -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

/-- Rank of the last factor. -/
def rk (X : ℕ) (u : ℝ) : ℕ :=
  if u ≤ zR X then 0
  else if u ≤ x X then 1 + 2 * dsCellX X u + (if dsThin X u then 1 else 0) else 603

lemma cellX_le {X : ℕ} (hx : 1 < x X) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ x X) :
    dsCellX X u ≤ 300 := by
  unfold dsCellX
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have h1 : 300 * Real.log u / Real.log (x X) ≤ 300 := by
    rw [div_le_iff₀ hl]
    nlinarith [Real.log_le_log hu0 hu]
  have := Nat.floor_le_floor h1
  simpa using this

lemma cellX_mono {X : ℕ} (hx : 1 < x X) {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) :
    dsCellX X u ≤ dsCellX X v := by
  unfold dsCellX
  apply Nat.floor_le_floor
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 huv) (by norm_num)) hl.le

lemma rk_le {X : ℕ} (hx : 1 < x X) (hZ : 0 < zR X) (u : ℝ) : rk X u ≤ 603 := by
  unfold rk
  split_ifs with h1 h2 h3
  · omega
  · have := cellX_le hx (hZ.trans (not_le.mp h1)) h2
    omega
  · have := cellX_le hx (hZ.trans (not_le.mp h1)) h2
    omega
  · omega

lemma rk_mono {X : ℕ} (hx : 1 < x X) (hZ : 0 < zR X) : Monotone (rk X) := by
  intro u v huv
  unfold rk
  by_cases hu1 : u ≤ zR X
  · rw [if_pos hu1]; exact Nat.zero_le _
  rw [if_neg hu1]
  have hu0 : 0 < u := hZ.trans (not_le.mp hu1)
  have hv1 : ¬ v ≤ zR X := fun h => hu1 (huv.trans h)
  rw [if_neg hv1]
  by_cases hu2 : u ≤ x X
  · rw [if_pos hu2]
    have hcu := cellX_le hx hu0 hu2
    by_cases hv2 : v ≤ x X
    · rw [if_pos hv2]
      have hc := cellX_mono hx hu0 huv
      rcases eq_or_lt_of_le hc with he | hlt
      · have hth : dsThin X u → dsThin X v := fun h => by
          unfold dsThin at h ⊢
          rw [← he]
          linarith
        rw [← he]
        split_ifs with a b <;> first | omega | exact absurd (hth a) b
      · split_ifs <;> omega
    · rw [if_neg hv2]; split_ifs <;> omega
  · have hv2 : ¬ v ≤ x X := fun h => hu2 (huv.trans h)
    rw [if_neg hu2, if_neg hv2]

/-- The step part of `G`. -/
def qf (τ : DSTable) (X : ℕ) (t₁ t₂ t₃ t₄ : ℝ) : ℝ → ℝ :=
  (Ioc (zR X) (x X)).indicator fun u => dsPsi τ X [t₁, t₂, t₃, t₄, u] / P4 t₁ t₂ t₃ t₄

/-- The logarithmic part of `G`. -/
def hf (X : ℕ) (u : ℝ) : ℝ := (Real.log (max u (zR X)))⁻¹

lemma G_eq_qh (τ : DSTable) (X : ℕ) (t₁ t₂ t₃ t₄ u : ℝ) :
    G τ X t₁ t₂ t₃ t₄ u = qf τ X t₁ t₂ t₃ t₄ u * hf X u := by
  unfold G qf hf
  by_cases hu : u ∈ Ioc (zR X) (x X)
  · rw [indicator_of_mem hu, indicator_of_mem hu, max_eq_left hu.1.le]
    unfold P4
    ring
  · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]

lemma rk_bot {X : ℕ} {w : ℝ} (h : w ≤ zR X) : rk X w = 0 := by unfold rk; rw [if_pos h]

lemma rk_top {X : ℕ} {w : ℝ} (hZx : zR X ≤ x X) (h : x X < w) : rk X w = 603 := by
  unfold rk; rw [if_neg (by linarith), if_neg (not_le.mpr h)]

lemma rk_mid {X : ℕ} (hx : 1 < x X) (hZ : 0 < zR X) {w : ℝ} (h1 : zR X < w) (h2 : w ≤ x X) :
    1 ≤ rk X w ∧ rk X w ≤ 602 := by
  have := cellX_le hx (hZ.trans h1) h2
  unfold rk
  rw [if_neg (not_le.mpr h1), if_pos h2]
  split_ifs <;> omega

lemma not_mem_cases {X : ℕ} {w : ℝ} (h : w ∉ Ioc (zR X) (x X)) : w ≤ zR X ∨ x X < w := by
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
  exact h

lemma qf_of_rk (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 0 < zR X) (hZx : zR X ≤ x X)
    (t₁ t₂ t₃ t₄ : ℝ) {u v : ℝ} (h : rk X u = rk X v) :
    qf τ X t₁ t₂ t₃ t₄ u = qf τ X t₁ t₂ t₃ t₄ v := by
  unfold qf
  by_cases hu : u ∈ Ioc (zR X) (x X)
  · have ku := rk_mid hx hZ hu.1 hu.2
    by_cases hv : v ∈ Ioc (zR X) (x X)
    · rw [indicator_of_mem hu, indicator_of_mem hv]
      have h' := h
      unfold rk at h'
      rw [if_neg (not_le.mpr hu.1), if_pos hu.2, if_neg (not_le.mpr hv.1), if_pos hv.2] at h'
      have hc : dsCellX X u = dsCellX X v := by split_ifs at h' <;> omega
      have ht : th X u = th X v := by
        unfold th
        by_cases a : dsThin X u <;> by_cases b : dsThin X v <;> simp [a, b] at h' ⊢ <;> omega
      rw [dsPsi_five, dsPsi_five, hc, ht]
    · exfalso
      rcases not_mem_cases hv with hv | hv
      · rw [rk_bot hv] at h; omega
      · rw [rk_top hZx hv] at h; omega
  · rw [indicator_of_notMem hu]
    by_cases hv : v ∈ Ioc (zR X) (x X)
    · exfalso
      have kv := rk_mid hx hZ hv.1 hv.2
      rcases not_mem_cases hu with hu | hu
      · rw [rk_bot hu] at h; omega
      · rw [rk_top hZx hu] at h; omega
    · rw [indicator_of_notMem hv]

lemma qf_abs_le {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hZ : 2 ≤ zR X) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : zR X ≤ t₁) (h₂ : zR X ≤ t₂) (h₃ : zR X ≤ t₃) (h₄ : zR X ≤ t₄) (u : ℝ) :
    |qf τ X t₁ t₂ t₃ t₄ u| ≤ 765 / P4 t₁ t₂ t₃ t₄ := by
  have hP := P4_pos hZ h₁ h₂ h₃ h₄
  unfold qf
  by_cases hu : u ∈ Ioc (zR X) (x X)
  · rw [indicator_of_mem hu, abs_of_nonneg (div_nonneg (DsM1.dsPsi_nonneg τ X _) hP.le)]
    exact div_le_div_of_nonneg_right (DsM1.dsPsi_le hτ X _ rfl) hP.le
  · rw [indicator_of_notMem hu, abs_zero]
    positivity

lemma hf_anti {X : ℕ} (hZ : 2 ≤ zR X) : Antitone (hf X) := by
  intro u v huv
  unfold hf
  have h0 : 0 < Real.log (max u (zR X)) :=
    Real.log_pos (by linarith [le_max_right u (zR X)])
  exact inv_anti₀ h0 (Real.log_le_log (by linarith [le_max_right u (zR X)])
    (max_le_max huv le_rfl))

lemma hf_nonneg {X : ℕ} (hZ : 2 ≤ zR X) (u : ℝ) : 0 ≤ hf X u := by
  unfold hf
  exact inv_nonneg.mpr (Real.log_nonneg (by linarith [le_max_right u (zR X)]))

lemma hf_le {X : ℕ} (hZ : 2 ≤ zR X) (u : ℝ) : hf X u ≤ (Real.log (zR X))⁻¹ := by
  unfold hf
  exact inv_anti₀ (logZ_pos hZ) (Real.log_le_log (by linarith) (le_max_right _ _))

/-- Variation of `G` along an increasing sequence. -/
lemma G_bv {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X)
    (hZx : zR X ≤ x X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR X ≤ t₁) (h₂ : zR X ≤ t₂) (h₃ : zR X ≤ t₃)
    (h₄ : zR X ≤ t₄) (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ) :
    ∑ n ∈ range N, |G τ X t₁ t₂ t₃ t₄ (s (n + 1)) - G τ X t₁ t₂ t₃ t₄ (s n)| ≤
      1207 * 765 / (P4 t₁ t₂ t₃ t₄ * Real.log (zR X)) := by
  have hZ0 : 0 < zR X := by linarith
  simp only [G_eq_qh]
  have := bv_of_rank (q := qf τ X t₁ t₂ t₃ t₄) (h := hf X) (r := rk X) (R := 603)
    (M := 765 / P4 t₁ t₂ t₃ t₄) (H := (Real.log (zR X))⁻¹) (rk_mono hx hZ0) (rk_le hx hZ0)
    (fun u v huv => qf_of_rk τ hx hZ0 hZx t₁ t₂ t₃ t₄ huv) (qf_abs_le hτ hZ h₁ h₂ h₃ h₄)
    (hf_anti hZ) (hf_nonneg hZ) (hf_le hZ) s hs N
  refine this.trans (le_of_eq ?_)
  push_cast
  field_simp
  ring

/-- Window variation of `G`. -/
lemma window_sum_le {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X)
    (hZx : zR X ≤ x X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR X ≤ t₁) (h₂ : zR X ≤ t₂) (h₃ : zR X ≤ t₃)
    (h₄ : zR X ≤ t₄) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ n ∈ range N, |(∫ u in ((n : ℝ) + 1) * δ..((n : ℝ) + 2) * δ, G τ X t₁ t₂ t₃ t₄ u) -
      ∫ u in (n : ℝ) * δ..((n : ℝ) + 1) * δ, G τ X t₁ t₂ t₃ t₄ u| ≤
      δ * (1207 * 765 / (P4 t₁ t₂ t₃ t₄ * Real.log (zR X))) := by
  refine window_var_le (measurable_G τ X t₁ t₂ t₃ t₄) (M := 765 / (P4 t₁ t₂ t₃ t₄ *
    Real.log (zR X))) (fun u => by
      rw [abs_of_nonneg (G_nonneg τ hZ h₁ h₂ h₃ h₄ u)]; exact G_le hτ hZ h₁ h₂ h₃ h₄ u) hδ N ?_
  intro s _
  have := G_bv hτ hx hZ hZx h₁ h₂ h₃ h₄ (fun n => s + n * δ) (fun a b hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    dsimp only
    nlinarith) N
  simpa only [Nat.cast_add, Nat.cast_one] using this

end DsA1

end

end Goldbach
