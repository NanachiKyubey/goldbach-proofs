import Goldbach.Defs

/-! Comparing the squared sum of sharp integer windows with continuous energies. -/

namespace Goldbach.MovingWindow

open Finset MeasureTheory
open scoped Interval

noncomputable section

theorem norm_add_sq_le (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (z + w)) (norm_add_le z w) 2
  nlinarith only [h, sq_nonneg (‖z‖ - ‖w‖)]

private theorem integral_norm_sq_le {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ‖∫ x in a..b, f x‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖f x‖ ^ 2 := by
  let A := ∫ x in a..b, ‖f x‖
  let d := A / (b - a)
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hnorm : IntervalIntegrable (fun x => ‖f x‖) volume a b :=
    hf.norm.intervalIntegrable_of_Icc hab.le
  have hsq : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume a b :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc hab.le
  have heq : (∫ x in a..b, (‖f x‖ - d) ^ 2) =
      (∫ x in a..b, ‖f x‖ ^ 2) - (2 * d) * A + (b - a) * d ^ 2 := by
    calc
      _ = ∫ x in a..b, ‖f x‖ ^ 2 - (2 * d) * ‖f x‖ + d ^ 2 :=
        intervalIntegral.integral_congr fun x _ => by ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hsq.sub (hnorm.const_mul _))
          (intervalIntegrable_const (c := d ^ 2)),
          intervalIntegral.integral_sub hsq (hnorm.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hpos : 0 ≤ ∫ x in a..b, (‖f x‖ - d) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun x _ => sq_nonneg _
  rw [heq] at hpos
  have h := mul_nonneg hlen.le hpos
  have hd : (b - a) * ((∫ x in a..b, ‖f x‖ ^ 2) - 2 * d * A + (b - a) * d ^ 2) =
      (b - a) * (∫ x in a..b, ‖f x‖ ^ 2) - A ^ 2 := by
    dsimp only [d]
    field_simp [hlen.ne']
    ring
  rw [hd] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm hab.le) 2).trans
    (sub_nonneg.mp h)

private def cell (f : ℝ → ℝ) (s j : ℕ) : ℝ := ∫ x in (s : ℝ) + j..(s : ℝ) + j + 1, f x

private theorem sum_cells_le {a b h j : ℕ} {f : ℝ → ℝ} (hab : a ≤ b) (hj : j ≤ h)
    (hf : ContinuousOn f (Set.Icc (a : ℝ) ((b : ℝ) + h))) (hn : ∀ x, 0 ≤ f x) :
    (∑ s ∈ Ico a b, cell f s j) ≤ ∫ x in (a : ℝ)..(b : ℝ) + h, f x := by
  have hj' : (j : ℝ) ≤ h := by exact_mod_cast hj
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb : (b : ℝ) + j ≤ (b : ℝ) + h := by linarith
  have ha : (a : ℝ) ≤ (a : ℝ) + j := le_add_of_nonneg_right (Nat.cast_nonneg j)
  have hcells : (∑ s ∈ Ico a b, cell f s j) = ∫ x in (a : ℝ) + j..(b : ℝ) + j, f x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun s : ℕ => (s : ℝ) + j)
      (f := f) (μ := volume) hab (fun s hs => by
        obtain ⟨ha', hb'⟩ := hs
        have ha' : (a : ℝ) ≤ s := by exact_mod_cast ha'
        have hb' : ((s + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hb')
        exact (hf.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
          (by push_cast; linarith))
    simpa only [cell, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ) (j : ℝ)] using hsum
  rw [hcells]
  exact intervalIntegral.integral_mono_interval ha (by linarith) hb
    (Filter.Eventually.of_forall hn) (hf.intervalIntegrable_of_Icc (by linarith))

private theorem sum_wider_cells_le {a b h : ℕ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc (a : ℝ) ((b : ℝ) + h))) (hn : ∀ x, 0 ≤ f x) :
    (∑ s ∈ Ico a b, ∫ x in (s : ℝ)..(s : ℝ) + (h + 1 : ℕ), f x) ≤
      ((h + 1 : ℕ) : ℝ) * ∫ x in (a : ℝ)..(b : ℝ) + h, f x := by
  have hsplit (s : ℕ) (hs : s ∈ Ico a b) : (∫ x in (s : ℝ)..(s : ℝ) + (h + 1 : ℕ), f x) =
      ∑ j ∈ range (h + 1), cell f s j := by
    obtain ⟨hs₀, hs₁⟩ := mem_Ico.mp hs
    have hs₀ : (a : ℝ) ≤ s := by exact_mod_cast hs₀
    have hs₁ : (s : ℝ) + 1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hs₁)
    symm
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (s : ℝ) + j)
      (n := h + 1) (f := f) (μ := volume) (fun j hj => by
        have hj₁ : (j : ℝ) ≤ h := by exact_mod_cast Nat.le_of_lt_succ hj
        apply (hf.mono (Set.Icc_subset_Icc (hs₀.trans (le_add_of_nonneg_right (Nat.cast_nonneg j))) ?_)).intervalIntegrable_of_Icc
        · push_cast
          linarith
        · push_cast
          linarith)
    simpa only [cell, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc] using hsum
  calc
    _ = ∑ s ∈ Ico a b, ∑ j ∈ range (h + 1), cell f s j := sum_congr rfl hsplit
    _ = ∑ j ∈ range (h + 1), ∑ s ∈ Ico a b, cell f s j := sum_comm
    _ ≤ ∑ _j ∈ range (h + 1), ∫ x in (a : ℝ)..(b : ℝ) + h, f x :=
      sum_le_sum fun j hj => sum_cells_le hab (Nat.le_of_lt_succ (mem_range.mp hj)) hf hn
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Each discrete window may be compared with the same continuous approximation
throughout the interior of its unit cell. The low part is controlled by the
energy of its derivative and the high part by the energy of its endpoints. -/
theorem window_sum_sq_le {a b h : ℕ} (hab : a ≤ b) (hh : 0 < h)
    (D : ℕ → ℂ) (P Q G : ℝ → ℂ) {R : ℝ}
    (hQ : ContinuousOn Q (Set.Icc (a : ℝ) ((b : ℝ) + h)))
    (hG : ContinuousOn G (Set.Icc (a : ℝ) ((b : ℝ) + h)))
    (hP : ∀ s ∈ Ico a b, ∀ x ∈ Set.Ioo (s : ℝ) ((s : ℝ) + 1),
      P (x + h) - P x = ∫ u in x..x + h, G u)
    (happrox : ∀ s ∈ Ico a b, ∀ x ∈ Set.Ioo (s : ℝ) ((s : ℝ) + 1),
      ‖D s + (P (x + h) - P x) + (Q (x + h) - Q x)‖ ≤ R) :
    (∑ s ∈ Ico a b, ‖D s‖ ^ 2) ≤ 4 * ((Ico a b).card : ℝ) * R ^ 2 +
      4 * (h : ℝ) * ((h + 1 : ℕ) : ℝ) * (∫ x in (a : ℝ)..(b : ℝ) + h, ‖G x‖ ^ 2) +
      8 * (∫ x in (a : ℝ)..(b : ℝ) + h, ‖Q x‖ ^ 2) := by
  let f (x : ℝ) := ‖Q x‖ ^ 2
  let g (x : ℝ) := ‖G x‖ ^ 2
  let E (s : ℕ) := ∫ x in (s : ℝ)..(s : ℝ) + (h + 1 : ℕ), g x
  let H := Set.Icc (a : ℝ) ((b : ℝ) + h)
  have hhr : 0 < (h : ℝ) := by exact_mod_cast hh
  have hf : ContinuousOn f H := hQ.norm.pow 2
  have hg : ContinuousOn g H := hG.norm.pow 2
  have hfn (x : ℝ) : 0 ≤ f x := sq_nonneg _
  have hgn (x : ℝ) : 0 ≤ g x := sq_nonneg _
  have hcell (s : ℕ) (hs : s ∈ Ico a b) :
      ‖D s‖ ^ 2 ≤ (4 * R ^ 2 + 4 * (h : ℝ) * E s) + 4 * cell f s 0 + 4 * cell f s h := by
    obtain ⟨hs₀, hs₁⟩ := mem_Ico.mp hs
    have hs₀ : (a : ℝ) ≤ s := by exact_mod_cast hs₀
    have hs₁ : (s : ℝ) + 1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hs₁)
    have hseg : Set.Icc (s : ℝ) ((s : ℝ) + 1) ⊆ H := Set.Icc_subset_Icc hs₀ (by linarith)
    have hwide : Set.Icc (s : ℝ) ((s : ℝ) + (h + 1 : ℕ)) ⊆ H :=
      Set.Icc_subset_Icc hs₀ (by push_cast; linarith)
    have hstep : (s : ℝ) ≤ (s : ℝ) + 1 := by linarith
    have hshift : ContinuousOn (fun x : ℝ => f (x + h)) (Set.Icc (s : ℝ) ((s : ℝ) + 1)) := by
      refine hf.comp (continuous_id.add continuous_const).continuousOn ?_
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    let K := 4 * R ^ 2 + 4 * (h : ℝ) * E s
    have hp (x : ℝ) (hx : x ∈ Set.Ioo (s : ℝ) ((s : ℝ) + 1)) :
        ‖D s‖ ^ 2 ≤ K + 4 * f x + 4 * f (x + h) := by
      let p := P (x + h) - P x
      let A := D s + p + (Q (x + h) - Q x)
      have hA : ‖A‖ ≤ R := happrox s hs x hx
      have hA₂ := pow_le_pow_left₀ (norm_nonneg _) hA 2
      have hxw : x + (h : ℝ) ≤ (s : ℝ) + (h + 1 : ℕ) := by push_cast; linarith [hx.2]
      have hxp : x < x + (h : ℝ) := by linarith
      have hp₂ : ‖p‖ ^ 2 ≤ (h : ℝ) * E s := by
        change ‖P (x + h) - P x‖ ^ 2 ≤ _
        rw [hP s hs x hx]
        have hsub := Set.Icc_subset_Icc hx.1.le hxw
        refine (integral_norm_sq_le hxp (hG.mono (hsub.trans hwide))).trans ?_
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval hx.1.le hxp.le hxw
          (Filter.Eventually.of_forall hgn) ((hg.mono hwide).intervalIntegrable_of_Icc
            (le_add_of_nonneg_right (Nat.cast_nonneg (h + 1))))) hhr.le
      have hD : D s = (A + -p) + (Q x + -(Q (x + h))) := by dsimp only [A, p]; abel
      have h₁ := norm_add_sq_le (A + -p) (Q x + -(Q (x + h)))
      have h₂ := norm_add_sq_le A (-p)
      have h₃ := norm_add_sq_le (Q x) (-(Q (x + h)))
      rw [← hD] at h₁
      simp only [norm_neg] at h₂ h₃
      dsimp only [K, f]
      linarith only [h₁, h₂, h₃, hp₂, hA₂]
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hstep
      (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => ‖D s‖ ^ 2) volume _ _)
      (((continuousOn_const.add (continuousOn_const.mul (hf.mono hseg))).add
        (continuousOn_const.mul hshift)).intervalIntegrable_of_Icc hstep) hp
    change (∫ _x in (s : ℝ)..(s : ℝ) + 1, ‖D s‖ ^ 2) ≤
      ∫ x in (s : ℝ)..(s : ℝ) + 1, K + 4 * f x + 4 * f (x + h) at hm
    have hi : IntervalIntegrable (fun x => 4 * f x) volume (s : ℝ) ((s : ℝ) + 1) :=
      ((hf.mono hseg).intervalIntegrable_of_Icc hstep).const_mul _
    have hi' : IntervalIntegrable (fun x => 4 * f (x + h)) volume (s : ℝ) ((s : ℝ) + 1) :=
      (hshift.intervalIntegrable_of_Icc hstep).const_mul _
    have hK : IntervalIntegrable (fun _ : ℝ => K) volume (s : ℝ) ((s : ℝ) + 1) :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hK.add hi) hi', intervalIntegral.integral_add hK hi] at hm
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left, one_mul, intervalIntegral.integral_comp_add_right] at hm
    simpa only [K, cell, Nat.cast_zero, add_zero, add_assoc, add_comm (1 : ℝ) (h : ℝ)] using hm
  have hE := sum_wider_cells_le hab hg hgn
  have h₀ := sum_cells_le (j := 0) hab (Nat.zero_le h) hf hfn
  have h₁ := sum_cells_le (j := h) hab (le_refl h) hf hfn
  calc
    _ ≤ ∑ s ∈ Ico a b, ((4 * R ^ 2 + 4 * (h : ℝ) * E s) + 4 * cell f s 0 + 4 * cell f s h) :=
      sum_le_sum hcell
    _ = ((Ico a b).card : ℝ) * (4 * R ^ 2) + 4 * (h : ℝ) * (∑ s ∈ Ico a b, E s) +
        4 * (∑ s ∈ Ico a b, cell f s 0) + 4 * (∑ s ∈ Ico a b, cell f s h) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ ((Ico a b).card : ℝ) * (4 * R ^ 2) +
        4 * (h : ℝ) * (((h + 1 : ℕ) : ℝ) * ∫ x in (a : ℝ)..(b : ℝ) + h, g x) +
        4 * (∫ x in (a : ℝ)..(b : ℝ) + h, f x) + 4 * (∫ x in (a : ℝ)..(b : ℝ) + h, f x) :=
      add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity)))
        (mul_le_mul_of_nonneg_left h₀ (by norm_num))) (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    _ = _ := by dsimp only [f, g]; ring

end

end Goldbach.MovingWindow
