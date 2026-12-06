import Goldbach.DoubleSieve4MeanCertAuxCut

/-! Double sieve 4, module C2: Lemma M2 with the frozen rational bounds `ds4Cut` (a sub-box of width
`1/2564` cut by `Σ u = 362/641`, clipped part `{Σ v ≤ m}`, `1 ≤ m < k ≤ 4`).

The leaf `ds4Clip(y/S) = f(y/S) 1[y ≥ 1116]` is split as `f(s₀) Λ₀ + f'(s₀) Λ₁ + Λ_E` with
`Λ₀ = 1[y ≥ 1116]`, `Λ₁ = Λ₀·(y/S - s₀)`, `|Λ_E| ≤ 75 (k/(2S))² Λ₀`; (A2) is applied to `Λ₀`, (A1) to
`Λ₁`, (A0) to `Λ_E`; the volume `V = ∫ Λ₀` and the moment `J = ∫ (v₁ - 1/2) Λ₀` are the frozen
`ds4VolC k m` and `ds4MomC k m / k - ds4VolC k m / 2` (`cut_moments`, with `k J = ∫ Λ₀ (R - y - k/2)`). -/

namespace Goldbach.DoubleSieve4MeanCert

open Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

/-- The indicator of the clipped part, as a leaf of the budget. -/
def ind0 (y : ℝ) : ℝ := pp 0 (y - 1116)

lemma ind0_LOK : LOK ind0 := (pp_LOK 0).comp_sub 1116

lemma ind0_bounds (y : ℝ) : 0 ≤ ind0 y ∧ ind0 y ≤ 1 := by
  simp only [ind0, pp]
  split_ifs <;> norm_num

lemma ind0_abs (y : ℝ) : |ind0 y| = ind0 y := abs_of_nonneg (ind0_bounds y).1

/-- `∫ Λ₀ (R - y - k/2)` in terms of the truncated powers. -/
lemma ind0_moment_leaf {R m k : ℝ} (hR : R - 1116 = m) (y : ℝ) :
    ind0 y * (R - y - k / 2) = (m - k / 2) * pp 0 (y - 1116) - pp 1 (y - 1116) := by
  simp only [ind0]
  rw [← pp_zero_mul]
  have : R - y - k / 2 = (m - k / 2) - (y - 1116) := by linarith
  rw [this]
  ring

lemma cut_volume {R : ℝ} {m k : ℕ} (hR : R - 1116 = m) (hk : k ≤ 4) (hm : 1 ≤ m) (hmk : m < k) :
    unest ind0 (ones k) R = ((ds4VolC k m : ℚ) : ℝ) := by
  have h := unest_shift (pp 0) 1116 (ones k) R
  rw [show (fun y => pp 0 (y - 1116)) = ind0 from rfl, hR] at h
  rw [h]
  exact (cut_moments hk hm hmk).1

lemma cut_moment {R : ℝ} {m k : ℕ} (hR : R - 1116 = m) (hk : k ≤ 4) (hm : 1 ≤ m) (hmk : m < k) :
    unest (fun y => ind0 y * (R - y - (k:ℝ) / 2)) (ones k) R =
      k * (((ds4MomC k m / k - ds4VolC k m / 2 : ℚ) : ℝ)) := by
  rw [unest_congr (Λ₂ := fun y => (m - (k:ℝ) / 2) * pp 0 (y - 1116) - pp 1 (y - 1116)) _ _
    (fun y _ => ind0_moment_leaf hR y)]
  rw [unest_sub ((LOK.const _).mul ((pp_LOK 0).comp_sub 1116)) ((pp_LOK 1).comp_sub 1116) _
    (ones_WOK k), unest_const_mul]
  have h0 := unest_shift (pp 0) 1116 (ones k) R
  have h1 := unest_shift (pp 1) 1116 (ones k) R
  rw [h0, h1, hR]
  exact (cut_moments hk hm hmk).2

/-- Lemma M2 with the frozen rational bounds `ds4Cut` (scale `S = 2564`). -/
lemma cut_bounds (h : ds_delay) {f : ℕ → ℕ} (hf : ds4GridOK f) {S : ℕ} (hS : S = 2564)
    {ms : List ℕ} (hk4 : ms.length ≤ 4) (hms : ∀ x ∈ ms, 332 ≤ x) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m < ms.length) (hsum : ms.sum + m = 1448) :
    (((ds4Cut f S ms m).1 : ℚ) : ℝ) ≤ unest (fun y => ds4Clip (y / S)) (ms.map cellW) ((S:ℝ) - ms.sum) ∧
    unest (fun y => ds4Clip (y / S)) (ms.map cellW) ((S:ℝ) - ms.sum) ≤ (((ds4Cut f S ms m).2 : ℚ) : ℝ) := by
  have hms1 : ∀ x ∈ ms, 1 ≤ x := fun x hx => le_trans (by norm_num) (hms x hx)
  have hSr : (S:ℝ) = 2564 := by rw [hS]; norm_num
  have hS0 : (0:ℝ) < S := by rw [hSr]; norm_num
  have hsumr : (ms.sum : ℝ) + m = 1448 := by exact_mod_cast hsum
  have hkr : (ms.length:ℝ) ≤ 4 := by exact_mod_cast hk4
  have hmr1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmkr : (m:ℝ) + 1 ≤ ms.length := by exact_mod_cast hmk
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (S:ℝ) - ms.sum := ⟨_, rfl⟩
  rw [← hR]
  have hR584 : R - 1116 = m := by rw [hR, hSr]; linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = (R - (ms.length:ℝ) / 2) / S := ⟨_, rfl⟩
  -- the leaf range
  have hrange : ∀ y ∈ Icc (R - ms.length) R, y / S ∈ Icc residualLo 1 := by
    intro y hy
    rw [hSr]
    have h1 := hy.1
    have h2 := hy.2
    rw [hR, hSr] at h1 h2
    have : (0:ℝ) ≤ ms.sum := Nat.cast_nonneg _
    constructor
    · rw [le_div_iff₀ (by norm_num)]; show (278/641:ℝ) * 2564 ≤ y; linarith
    · rw [div_le_one (by norm_num)]; linarith
  have hk0 : (0:ℝ) ≤ ms.length := Nat.cast_nonneg _
  have hs₀mem : s₀ ∈ Icc residualLo 1 := by
    rw [hs₀]; exact hrange _ ⟨by linarith, by linarith⟩
  have hdev : ∀ y ∈ Icc (R - ms.length) R, |y / S - s₀| ≤ ms.length / (2 * S) := by
    intro y hy
    rw [hs₀, ← sub_div, abs_div, abs_of_pos hS0, div_le_div_iff₀ hS0 (by positivity)]
    have : |y - (R - (ms.length:ℝ) / 2)| ≤ ms.length / 2 :=
      abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    nlinarith [abs_nonneg (y - (R - (ms.length:ℝ) / 2))]
  -- the node
  have h2 : 2 * ms.sum + ms.length ≤ 2 * S := by omega
  have hi : 21248 ≤ ds4Node S ms ∧ ds4Node S ms ≤ 82048 := by
    subst hS; simp only [ds4Node]; omega
  have hnode := node_cast (Or.inr hS) h2
  have hns : ((S:ℝ) - ms.sum - (ms.length:ℝ) / 2) / S = s₀ := by rw [hs₀, hR]
  rw [hns] at hnode
  obtain ⟨hn0, hn1, -⟩ := node_facts h hf hi.1 hi.2
  rw [hnode] at hn0 hn1
  set c₀ := ds4F s₀ with hc₀
  set d := delaySlope s₀ with hd
  have hc0 := (residual_density h hs₀mem).1
  have hc8 : c₀ ≤ 8 := (residual_density h hs₀mem).2.trans (by norm_num)
  have hd20 : |d| ≤ 20 := (residual_slope h hs₀mem).trans (by norm_num)
  -- the three leaves
  let Λ₁ : ℝ → ℝ := fun y => ind0 y * (y / S - s₀)
  let ΛE : ℝ → ℝ := fun y => ind0 y * (fT (y / S) - c₀ - (y / S - s₀) * d)
  have hΛ₁ : LOK Λ₁ := ind0_LOK.mul (LOK.of_continuous (by fun_prop))
  have hΛE : LOK ΛE := ind0_LOK.mul ((((fT_LOK h).comp_div hS0).sub (LOK.const _)).sub
    (LOK.of_continuous (by fun_prop)))
  have hW := cellW_list hms1
  have hl1 : LOK fun y => c₀ * ind0 y := (LOK.const c₀).mul ind0_LOK
  have hl2 : LOK fun y => d * Λ₁ y := (LOK.const d).mul hΛ₁
  have hl3 : LOK fun y => c₀ * ind0 y + d * Λ₁ y := hl1.add hl2
  have hsplit : unest (fun y => ds4Clip (y / S)) (ms.map cellW) R =
      c₀ * unest ind0 (ms.map cellW) R + d * unest Λ₁ (ms.map cellW) R + unest ΛE (ms.map cellW) R := by
    calc unest (fun y => ds4Clip (y / S)) (ms.map cellW) R
        = unest (fun y => c₀ * ind0 y + d * Λ₁ y + ΛE y) (ms.map cellW) R := by
          refine unest_congr _ _ fun y hy => ?_
          rw [List.length_map] at hy
          have hyS := hrange y hy
          simp only [Λ₁, ΛE, ind0, pp]
          rw [fT_eq hyS, ds4Clip]
          by_cases hy584 : 0 ≤ y - 1116
          · have : (279/641 : ℝ) ≤ y / S := by rw [hSr, le_div_iff₀ (by norm_num)]; linarith
            rw [if_pos this, if_pos hy584]; ring
          · have : ¬ (279/641 : ℝ) ≤ y / S := by rw [hSr, le_div_iff₀ (by norm_num)]; linarith
            rw [if_neg this, if_neg hy584]; ring
      _ = _ := by
          rw [unest_add hl3 hΛE _ hW, unest_add hl1 hl2 _ hW, unest_const_mul, unest_const_mul]
  -- volume and moment
  have hV := cut_volume hR584 hk4 hm1 hmk
  have hJk := cut_moment hR584 hk4 hm1 hmk
  set Vf : ℝ := ((ds4VolC ms.length m : ℚ) : ℝ) with hVf
  set Jf : ℝ := (((ds4MomC ms.length m / ms.length - ds4VolC ms.length m / 2 : ℚ) : ℝ)) with hJf
  obtain ⟨a, ms', hms_eq⟩ : ∃ a ms', ms = a :: ms' := by
    cases ms with
    | nil => simp at hmk
    | cons a ms' => exact ⟨a, ms', rfl⟩
  have hlen : ms'.length + 1 = ms.length := by rw [hms_eq]; rfl
  have hkpos : (0:ℝ) < ms.length := by rw [← hlen]; positivity
  have hJ : unest ind0 (ctr :: ones ms'.length) R = Jf := by
    have hs := unest_ctr_sym ind0_LOK ms'.length R
    rw [hlen, hJk] at hs
    exact mul_left_cancel₀ hkpos.ne' hs
  have habs0 : (fun y => |ind0 y|) = ind0 := funext ind0_abs
  -- (A2) for the indicator
  have hA2 := cut_A2 ind0_LOK ms' a (hms_eq ▸ hms1) R
  rw [← hms_eq, hlen, hJ, hV, habs0, hV] at hA2
  -- (A1) for the linear leaf
  have hA1 := cut_A1 hΛ₁ hms1 R
  have hΛ₁ones : unest Λ₁ (ones ms.length) R = -(1 / S) * (ms.length * Jf) := by
    rw [← hJk, ← unest_const_mul]
    refine unest_congr _ _ fun y _ => ?_
    simp only [Λ₁]
    rw [hs₀]
    field_simp
    ring
  have hΛ₁abs : unest (fun y => |Λ₁ y|) (ones ms.length) R ≤ ms.length / (2 * S) * Vf := by
    rw [← hV, ← unest_const_mul]
    refine unest_mono hΛ₁.abs ((LOK.const _).mul ind0_LOK) _ (ones_WOK _) (ones_nonneg _) R
      fun y hy => ?_
    rw [ones_length] at hy
    simp only [Λ₁]
    rw [abs_mul, ind0_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hdev y hy) (ind0_bounds y).1
  -- (A0) for the Taylor remainder
  have hA0 := cut_A0 hΛE hms1 R
  have hΛEabs : unest (fun y => |ΛE y|) (ones ms.length) R ≤ 75 * (ms.length / (2 * S)) ^ 2 * Vf := by
    rw [← hV, ← unest_const_mul]
    refine unest_mono hΛE.abs ((LOK.const _).mul ind0_LOK) _ (ones_WOK _) (ones_nonneg _) R
      fun y hy => ?_
    rw [ones_length] at hy
    simp only [ΛE]
    rw [abs_mul, ind0_abs, mul_comm, fT_eq (hrange y hy)]
    refine mul_le_mul_of_nonneg_right ?_ (ind0_bounds y).1
    have ht := residual_linear_error h hs₀mem (hrange y hy)
    have hq := hdev y hy
    have hsq : (y / S - s₀) ^ 2 ≤ (ms.length / (2 * S)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    calc |ds4F (y / S) - c₀ - (y / S - s₀) * d| ≤ 75 * (y / S - s₀) ^ 2 := ht
      _ ≤ 75 * (ms.length / (2 * S)) ^ 2 := by linarith
  -- the frozen rational quantities
  simp only [ds4Cut, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_abs,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, ds4SupF2, ds4SupF1, ds4SupF]
  rw [cast_P, cast_sc, cast_pmax, cast_sa, cast_sa2]
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hn1
  have hJf' : Jf = (ds4MomC ms.length m : ℝ) / (ms.length : ℝ) - (ds4VolC ms.length m : ℝ) / 2 := by
    rw [hJf]; push_cast; ring
  rw [hJf'] at hA2 hΛ₁ones
  obtain ⟨hΓ, -⟩ := Gam_bounds hms1
  have hP0 := Pinv_pos ms hms1
  have hsa := sa_nonneg ms
  have hSk : (0:ℝ) < (S:ℝ) ^ ms.length := pow_pos hS0 _
  refine combine_cut (I := unest (fun y => ds4Clip (y / S)) (ms.map cellW) R) (c₀ := c₀) (d := d)
    (Pp := Pinv ms) (V := ((ds4VolC ms.length m : ℚ) : ℝ))
    (J := (ds4MomC ms.length m : ℝ) / (ms.length : ℝ) - (ds4VolC ms.length m : ℝ) / 2)
    (E₀ := unest ind0 (ms.map cellW) R - Gam ms * Vf +
      Gam ms * sg ms * ((ds4MomC ms.length m : ℝ) / (ms.length : ℝ) - (ds4VolC ms.length m : ℝ) / 2))
    (E₁ := unest Λ₁ (ms.map cellW) R + Gam ms * (ms.length : ℝ) *
      ((ds4MomC ms.length m : ℝ) / (ms.length : ℝ) - (ds4VolC ms.length m : ℝ) / 2) / S)
    (E₂ := unest ΛE (ms.map cellW) R) ?_ hn0 hc0 hc8 hn1 hd20 ?_ ?_ ?_ hS0 hk0 hΓ ?_ ?_ rfl
    (mul_pos hSk hΓ) ?_ rfl rfl
  · rw [hsplit]; ring
  · exact hA2
  · have e : unest Λ₁ (ms.map cellW) R + Gam ms * (ms.length : ℝ) *
        ((ds4MomC ms.length m : ℝ) / (ms.length : ℝ) - (ds4VolC ms.length m : ℝ) / 2) / S =
        unest Λ₁ (ms.map cellW) R - Gam ms * unest Λ₁ (ones ms.length) R := by
      rw [hΛ₁ones]; field_simp; ring
    rw [e]
    refine hA1.trans ?_
    exact mul_le_mul_of_nonneg_left hΛ₁abs (by positivity)
  · exact hA0.trans (mul_le_mul_of_nonneg_left hΛEabs hP0.le)
  · field_simp
  · rw [pow_succ]; field_simp
  · field_simp

end

end Goldbach.DoubleSieve4MeanCert
