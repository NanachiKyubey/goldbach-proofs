import Mathlib

/-! Three-lines interpolation of a logarithmic-derivative estimate and
its integration along horizontal segments. -/

open Complex Complex.HadamardThreeLines Filter Set Topology

namespace Goldbach.DS5LFunction

private theorem log_height_shift {q : ℝ} (hq : 0 < q) (u t : ℝ) :
    Real.log (q * (|u| + 2)) ≤ Real.log (q * (|t| + 2)) + |u - t| := by
  have ht : |u| ≤ |t| + |u - t| := by
    calc
      |u| = |(u - t) + t| := by rw [sub_add_cancel]
      _ ≤ _ := by simpa [add_comm] using abs_add_le (u - t) t
  have hprod : |u| + 2 ≤ (|t| + 2) * (1 + |u - t|) := by
    nlinarith [abs_nonneg (u - t), mul_nonneg (abs_nonneg t) (abs_nonneg (u - t))]
  calc
    _ ≤ Real.log ((q * (|t| + 2)) * (1 + |u - t|)) :=
      Real.log_le_log (by positivity) (by rw [mul_assoc]; gcongr)
    _ = Real.log (q * (|t| + 2)) + Real.log (1 + |u - t|) := by
      rw [Real.log_mul (by positivity) (by positivity)]
    _ ≤ _ := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + |u - t| by positivity)
      linarith

/-- Divide by a linear factor centred at the evaluation height to turn the
logarithmic strip bound into the boundedness required by Hadamard three-lines. -/
theorem interpolate_logDeriv {q κ A B : ℝ} {g : ℂ → ℂ} {s : ℂ}
    (hq : 1 ≤ q) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hA : 0 < A) (hB : 0 < B)
    (hgl : ∀ w : ℂ, 1 / 2 + κ / 2 ≤ w.re → w.re ≤ 2 →
      ‖g w‖ ≤ A * Real.log (q * (|w.im| + 2)))
    (hgr : ∀ w : ℂ, w.re = 2 → ‖g w‖ ≤ B)
    (hg : ∀ w : ℂ, 1 / 2 < w.re → DifferentiableAt ℂ g w)
    (hl : 1 / 2 + κ ≤ s.re) (hr : s.re ≤ 2) :
    ‖g s‖ ≤ 2 * (2 * A + B + 1) * (1 + Real.log (q * (|s.im| + 2))) ^ (1 - κ / 4) := by
  let a : ℝ := 1 / 2 + κ / 2
  let t : ℝ := s.im
  let L : ℝ := 1 + Real.log (q * (|t| + 2))
  let K : ℝ := 2 * A + B + 1
  let den (w : ℂ) := w - (t : ℂ) * I
  let F (w : ℂ) := g w / den w
  have haq : 1 / 2 < a := by dsimp [a]; linarith
  have ha2 : a < 2 := by dsimp [a]; linarith
  have hL : 1 ≤ L := by
    dsimp [L]
    have := Real.log_nonneg (show 1 ≤ q * (|t| + 2) by nlinarith [abs_nonneg t])
    linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hre (w : ℂ) : (den w).re = w.re := by simp [den]
  have him (w : ℂ) : (den w).im = w.im - t := by simp [den]
  have hnorm (w : ℂ) (hw : 0 ≤ w.re) : w.re ≤ ‖den w‖ := by
    simpa [hre, abs_of_nonneg hw] using abs_re_le_norm (den w)
  have hleft (w : ℂ) (hw : a ≤ w.re) (hwr : w.re ≤ 2) : ‖F w‖ ≤ K * L := by
    have hhalf : (1 / 2 : ℝ) ≤ ‖den w‖ := (haq.le.trans hw).trans
      (hnorm w (by linarith))
    have ht' : |w.im - t| ≤ ‖den w‖ := by simpa [him] using abs_im_le_norm (den w)
    have hlog : 0 ≤ Real.log (q * (|t| + 2)) := by dsimp [L] at hL; linarith
    have hshift := log_height_shift (show 0 < q by linarith) w.im t
    have hlarge : Real.log (q * (|w.im| + 2)) ≤ (2 * L) * ‖den w‖ := by
      have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * ‖den w‖ by linarith) hlog
      dsimp [L]
      nlinarith
    rw [show ‖F w‖ = ‖g w‖ / ‖den w‖ by exact norm_div _ _, div_le_iff₀ (by linarith)]
    calc
      ‖g w‖ ≤ A * Real.log (q * (|w.im| + 2)) := hgl w hw hwr
      _ ≤ A * ((2 * L) * ‖den w‖) := mul_le_mul_of_nonneg_left hlarge hA.le
      _ = (2 * A * L) * ‖den w‖ := by ring
      _ ≤ K * L * ‖den w‖ := by gcongr; dsimp [K]; linarith
  have hright (w : ℂ) (hw : w.re = 2) : ‖F w‖ ≤ K := by
    have hd : (1 : ℝ) ≤ ‖den w‖ := by have := hnorm w (by linarith); linarith
    rw [show ‖F w‖ = ‖g w‖ / ‖den w‖ by exact norm_div _ _, div_le_iff₀ (by linarith)]
    calc
      ‖g w‖ ≤ B := hgr w hw
      _ ≤ K := by dsimp [K]; linarith
      _ ≤ K * ‖den w‖ := le_mul_of_one_le_right hK.le hd
  have hdiff (w : ℂ) (hw : a ≤ w.re) : DifferentiableAt ℂ F w :=
    (hg w (haq.trans_le hw)).div (differentiableAt_id.sub_const _)
      (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hnorm w (by linarith))))
  have hclosure : closure (verticalStrip a 2) ⊆ verticalClosedStrip a 2 :=
    closure_minimal (fun _ hw => ⟨hw.1.le, hw.2.le⟩) (isClosed_Icc.preimage continuous_re)
  have hD : DiffContOnCl ℂ F (verticalStrip a 2) :=
    ⟨fun w hw => (hdiff w hw.1.le).differentiableWithinAt,
      fun w hw => (hdiff w (hclosure hw).1).continuousAt.continuousWithinAt⟩
  have hs : s ∈ verticalClosedStrip a 2 := ⟨by dsimp [a]; linarith, hr⟩
  have hHad := norm_le_interp_of_mem_verticalClosedStrip' ha2 hs hD
    (show BddAbove ((norm ∘ F) '' verticalClosedStrip a 2) from
      ⟨K * L, by rintro _ ⟨w, hw, rfl⟩; exact hleft w hw.1 hw.2⟩)
    (fun w hw => by
      change w.re = a at hw
      exact hleft w hw.ge (hw.le.trans ha2.le))
    (fun w hw => by exact hright w hw)
  let θ : ℝ := (s.re - a) / (2 - a)
  have hθ : κ / 4 ≤ θ := by
    apply (le_div_iff₀ (sub_pos.mpr ha2)).mpr
    have ha0 : 0 ≤ a := by linarith
    have := mul_nonneg hκ.le ha0
    dsimp [a] at hl ⊢
    dsimp [a] at this
    nlinarith
  have hpow : (K * L) ^ (1 - θ) * K ^ θ ≤ K * L ^ (1 - κ / 4) := by
    rw [Real.mul_rpow hK.le (by linarith), mul_right_comm, ← Real.rpow_add hK]
    rw [show 1 - θ + θ = 1 by ring, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hK.le
  have hd : den s = (s.re : ℂ) := by
    apply Complex.ext
    · simp [hre]
    · simp [him, t]
  have hs0 : 0 < s.re := by linarith
  rw [show ‖F s‖ = ‖g s‖ / s.re by
    change ‖g s / den s‖ = _
    rw [_root_.norm_div, hd, Complex.norm_of_nonneg hs0.le]] at hHad
  calc
    ‖g s‖ ≤ (K * L ^ (1 - κ / 4)) * s.re :=
      (div_le_iff₀ hs0).mp (hHad.trans hpow)
    _ ≤ (K * L ^ (1 - κ / 4)) * 2 := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by dsimp [K, L, t]; ring

/-- The real logarithm of the norm has horizontal derivative `Re (f' / f)`.
The complex logarithm is used locally after normalizing its argument to 1. -/
theorem hasDerivAt_log_norm_line {f : ℂ → ℂ} {t x : ℝ}
    (hf : DifferentiableAt ℂ f ((x : ℂ) + (t : ℂ) * I))
    (hn : f ((x : ℂ) + (t : ℂ) * I) ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log ‖f ((u : ℂ) + (t : ℂ) * I)‖)
      (logDeriv f ((x : ℂ) + (t : ℂ) * I)).re x := by
  let z : ℂ := (x : ℂ) + (t : ℂ) * I
  have harg : HasDerivAt (fun w : ℂ => w + (t : ℂ) * I) 1 (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).add_const _
  have h1 : HasDerivAt (fun w : ℂ => f (w + (t : ℂ) * I)) (deriv f z) (x : ℂ) := by
    simpa only [Function.comp_def, mul_one, z] using! hf.hasDerivAt.comp (x : ℂ) harg
  have h2 := h1.comp_ofReal
  have h3 := h2.div_const (f z)
  have hslit : f ((x : ℂ) + (t : ℂ) * I) / f z ∈ slitPlane := by
    change f z / f z ∈ slitPlane
    rw [div_self hn]
    exact one_mem_slitPlane
  have hlog := h3.clog_real hslit
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hlog
  have h4 : HasDerivAt
      (fun u : ℝ => (Complex.log (f ((u : ℂ) + (t : ℂ) * I) / f z)).re + Real.log ‖f z‖)
      (logDeriv f z).re x := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, Complex.reCLM_apply, z,
      div_self hn, div_one, logDeriv_apply] using hreal.add_const (Real.log ‖f z‖)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [h2.continuousAt.eventually_ne hn] with u hu
  rw [Complex.log_re, _root_.norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hn)]
  ring

/-- A bound on the logarithmic derivative controls the change in log norm
along the horizontal segment to absolute convergence. -/
theorem log_norm_compare {f : ℂ → ℂ} {s : ℂ} {A : ℝ} (hs : s.re ≤ 2)
    (hf : ∀ u ∈ Icc s.re 2, DifferentiableAt ℂ f ((u : ℂ) + (s.im : ℂ) * I))
    (hn : ∀ u ∈ Icc s.re 2, f ((u : ℂ) + (s.im : ℂ) * I) ≠ 0)
    (hA : ∀ u ∈ Icc s.re 2, ‖logDeriv f ((u : ℂ) + (s.im : ℂ) * I)‖ ≤ A) :
    Real.log ‖f s‖ - Real.log ‖f (2 + (s.im : ℂ) * I)‖ ≤ A * (2 - s.re) := by
  have hdiff u (hu : u ∈ Icc s.re 2) := hasDerivAt_log_norm_line (hf u hu) (hn u hu)
  have hM := (convex_Icc s.re 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hdiff u hu).hasDerivWithinAt)
    (fun u hu => (abs_re_le_norm _).trans (hA u hu))
    (right_mem_Icc.mpr hs) (left_mem_Icc.mpr hs)
  rw [Complex.re_add_im, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs),
    neg_sub, Complex.ofReal_ofNat] at hM
  exact (le_abs_self _).trans hM

/-- The exponential of a smaller power of a logarithm grows subpolynomially. -/
theorem exp_log_rpow_subpower {A a ε : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (ha' : a < 1)
    (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q →
      Real.exp (A * (1 + Real.log Q) ^ a) ≤ C * Q ^ ε := by
  obtain ⟨U, hU⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (show 0 < 1 - a by linarith))
    (A / ε)
  let M : ℝ := max U 1
  have hM : 1 ≤ M := le_max_right _ _
  refine ⟨Real.exp (A * M ^ a + ε), Real.exp_pos _, fun Q hQ => ?_⟩
  let u : ℝ := 1 + Real.log Q
  have hu : 1 ≤ u := by dsimp [u]; linarith [Real.log_nonneg hQ]
  have hu0 : 0 < u := by linarith
  have hmain : A * u ^ a ≤ A * M ^ a + ε * u := by
    by_cases h : u ≤ M
    · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) h ha) hA).trans
        (le_add_of_nonneg_right (by positivity))
    · have hpower := hU u ((le_max_left U 1).trans (le_of_not_ge h))
      have h1 := (div_le_iff₀ hε).mp hpower
      have h2 : A * u ^ a ≤ ε * u := calc
        _ ≤ (u ^ (1 - a) * ε) * u ^ a :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu0.le _)
        _ = ε * u := by
          rw [mul_comm _ ε, mul_assoc, ← Real.rpow_add hu0, sub_add_cancel, Real.rpow_one]
      exact h2.trans (le_add_of_nonneg_left (by positivity))
  rw [Real.rpow_def_of_pos (by linarith : 0 < Q), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [u] at hmain
  linarith

end Goldbach.DS5LFunction
