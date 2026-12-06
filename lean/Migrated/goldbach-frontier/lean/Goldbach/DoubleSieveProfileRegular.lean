import Goldbach.DoubleSieveProfileWindows

/-! # Double sieve · A1: `ds_rho_regular`

PLAN Lemma M2 (i), (ii). With `Δ(y) = dsCont y - dsCont (y-1) = N4 (Dn y)`:
`0 ≤ Δ ≤ (765 / log Z) I⁴` and `Σ |Δ(m+2) - Δ(m+1)| ≤ (1207 · 765 / log Z) I⁴`, where
`I = ∫_Z^x dt/(t log t) = log (log x / log Z) ≤ 15/2`; the trapezoid is `1024/x`-Lipschitz.
Multiplying by `log x / 120` (`log x ≤ (15/2) log Z`) gives constants independent of `X`. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

lemma zR_facts {X : ℕ} (hX : 16 ≤ X) :
    2 ≤ zR X ∧ zR X ≤ x X ∧ 1 < x X ∧ 2 / 15 * Real.log (x X) ≤ Real.log (zR X) := by
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx1 : 1 < x X := by linarith
  have hv1 : 1 < x X ^ dsTheta := Real.one_lt_rpow hx1 (by norm_num [dsTheta])
  have hvx : x X ^ dsTheta ≤ x X := by
    calc x X ^ dsTheta ≤ x X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [dsTheta])
      _ = x X := Real.rpow_one _
  have hge : x X ^ dsTheta ≤ zR X := Nat.le_ceil _
  refine ⟨?_, ?_, hx1, ?_⟩
  · have : 1 < sr2Z X dsTheta := Nat.lt_ceil.mpr (by exact_mod_cast hv1)
    unfold zR
    exact_mod_cast this
  · unfold zR sr2Z
    have : ⌈x X ^ dsTheta⌉₊ ≤ X := Nat.ceil_le.mpr (by simpa [x] using hvx)
    unfold x
    exact_mod_cast this
  · have h := Real.log_le_log (by positivity) hge
    rw [Real.log_rpow (by linarith)] at h
    simpa [dsTheta] using h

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

lemma rho_eq (τ : DSTable) (hτ : dsTableOK τ) {X : ℕ} (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X)
    (n : ℕ) : dsRho τ X n = Real.log (x X) / 120 * dsRw X n * N4 (zR X) (x X) (Dn τ X n) := by
  unfold dsRho
  rw [dsCont_sub τ hτ hZ hZx]

lemma delta_bounds {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hZ : 2 ≤ zR X)
    (hZx : zR X ≤ x X) {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ N4 (zR X) (x X) (Dn τ X y) ∧
      N4 (zR X) (x X) (Dn τ X y) ≤ 765 / Real.log (zR X) * (∫ t in zR X..x X, hh t) ^ 4 := by
  constructor
  · have := N4_mono good4_zero (good4_Dn hτ hZ hZx y) hZx fun a ha b hb c hc d hd =>
      Dn_nonneg hτ hZ hZx hy ha.1 hb.1 hc.1 hd.1
    rwa [N4_zero] at this
  · rw [← N4_hp]
    exact N4_mono (good4_Dn hτ hZ hZx y) (good4_hp hZ _) hZx fun a ha b hb c hc d hd =>
      Dn_le hτ hZ hZx hy ha.1 hb.1 hc.1 hd.1

lemma delta_var {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X)
    (hZx : zR X ≤ x X) (N : ℕ) :
    ∑ m ∈ range N, |N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 2)) - N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 1))|
      ≤ 1207 * 765 / Real.log (zR X) * (∫ t in zR X..x X, hh t) ^ 4 := by
  have hg : ∀ m : ℕ, Good4 (zR X) (x X) (fun a b c d =>
      Dn τ X ((m : ℝ) + 2) a b c d - Dn τ X ((m : ℝ) + 1) a b c d) := fun m =>
    (good4_Dn hτ hZ hZx _).sub (good4_Dn hτ hZ hZx _)
  calc _ = ∑ m ∈ range N, |N4 (zR X) (x X) (fun a b c d =>
        Dn τ X ((m : ℝ) + 2) a b c d - Dn τ X ((m : ℝ) + 1) a b c d)| :=
        sum_congr rfl fun m _ => by
          rw [N4_sub (good4_Dn hτ hZ hZx _) (good4_Dn hτ hZ hZx _) hZx]
    _ ≤ ∑ m ∈ range N, N4 (zR X) (x X) (fun a b c d =>
        |Dn τ X ((m : ℝ) + 2) a b c d - Dn τ X ((m : ℝ) + 1) a b c d|) :=
        sum_le_sum fun m _ => N4_abs_le (hg m) hZx
    _ = N4 (zR X) (x X) (fun a b c d => ∑ m ∈ range N,
        |Dn τ X ((m : ℝ) + 2) a b c d - Dn τ X ((m : ℝ) + 1) a b c d|) :=
        (N4_sum (range N) (fun m _ => (hg m).abs) hZx).symm
    _ ≤ N4 (zR X) (x X) (fun a b c d => 1207 * 765 / Real.log (zR X) * hp a b c d) :=
        N4_mono (Good4.sum (range N) fun m _ => (hg m).abs) (good4_hp hZ _) hZx
          fun a ha b hb c hc d hd => Dn_var_le hτ hx hZ hZx N ha.1 hb.1 hc.1 hd.1
    _ = _ := N4_hp _ _ _

lemma I_bounds {X : ℕ} (hX : 16 ≤ X) :
    0 ≤ ∫ t in zR X..x X, hh t ∧ ∫ t in zR X..x X, hh t ≤ 15 / 2 ∧
      Real.log (x X) / 120 * (765 / Real.log (zR X)) ≤ 765 / 120 * (15 / 2) := by
  obtain ⟨hZ, hZx, hx, hlog⟩ := zR_facts hX
  have l := logZ_pos hZ
  have hl : Real.log (zR X) ≤ Real.log (x X) := Real.log_le_log (by linarith) hZx
  have hratio : Real.log (x X) / Real.log (zR X) ≤ 15 / 2 := by
    rw [div_le_iff₀ l]; linarith
  rw [integral_hh hZ hZx]
  refine ⟨sub_nonneg.mpr (Real.log_le_log l hl), ?_, ?_⟩
  · rw [← Real.log_div (by linarith) l.ne']
    have := Real.log_le_sub_one_of_pos (div_pos (l.trans_le hl) l)
    linarith
  · calc Real.log (x X) / 120 * (765 / Real.log (zR X)) =
        765 / 120 * (Real.log (x X) / Real.log (zR X)) := by ring
      _ ≤ _ := by gcongr

end DsA1

open DsA1

/-- PLAN Lemma M2 (i), (ii): the profile is nonnegative, bounded, of bounded variation,
supported like `R'`. -/
theorem ds_rho_regular_of : ds_rho_regular := by
  refine ⟨10 ^ 9, by norm_num, fun τ hτ => ⟨16, by norm_num, fun X hX => ?_⟩⟩
  obtain ⟨hZ, hZx, hx, -⟩ := zR_facts hX
  obtain ⟨hI0, hI, hc⟩ := I_bounds hX
  have hx0 : 0 < x X := by linarith
  set I := ∫ t in zR X..x X, DsA1.hh t with hIdef
  set c := Real.log (x X) / 120 with hcdef
  have hc0 : 0 ≤ c := div_nonneg (Real.log_nonneg hx.le) (by norm_num)
  have l := logZ_pos hZ
  set B := 765 / Real.log (zR X) * I ^ 4 with hB
  have hI4 : I ^ 4 ≤ (15 / 2) ^ 4 := pow_le_pow_left₀ hI0 hI 4
  have hcB : c * B ≤ 765 / 120 * (15 / 2) * (15 / 2) ^ 4 := by
    rw [hB, ← mul_assoc]
    exact mul_le_mul hc hI4 (pow_nonneg hI0 4) (by norm_num)
  -- size of `ρ`
  have hsize : ∀ n : ℕ, 0 ≤ dsRho τ X n ∧ dsRho τ X n ≤ c * B := by
    intro n
    by_cases hw : dsRw X n = 0
    · unfold dsRho; rw [hw]; simp only [mul_zero, zero_mul, le_refl, true_and]
      have : 0 ≤ B := by rw [hB]; positivity
      positivity
    · obtain ⟨h1, -⟩ := DsM1.dsRw_support (by omega) hw
      have hx16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
      have hn : (1 : ℝ) ≤ n := by
        have : (3 : ℝ) < n := by linarith
        linarith
      obtain ⟨d0, d1⟩ := delta_bounds hτ hZ hZx hn
      rw [rho_eq τ hτ hZ hZx]
      have w0 := DsM1.dsRw_nonneg X n
      have w1 := DsM1.dsRw_le_one X n
      constructor
      · positivity
      · calc c * dsRw X n * N4 (zR X) (x X) (Dn τ X n) ≤ c * 1 * B := by gcongr
          _ = c * B := by ring
  refine ⟨fun n => ⟨(hsize n).1, (hsize n).2.trans (hcB.trans (by norm_num)), fun h => ?_⟩, ?_⟩
  · have hw : dsRw X n ≠ 0 := by
      intro h0; apply h; unfold dsRho; rw [h0]; ring
    obtain ⟨h1, h2⟩ := DsM1.dsRw_support (by omega) hw
    have hx16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
    constructor
    · by_contra hle
      have : n ≤ X / 8 := not_lt.mp hle
      have h8 : (n : ℝ) * 8 ≤ x X := by
        have : n * 8 ≤ X := by omega
        unfold x
        exact_mod_cast this
      linarith
    · by_contra hle
      have : X + 1 ≤ n := by omega
      have h8 : x X + 1 ≤ (n : ℝ) := by
        unfold x
        exact_mod_cast this
      linarith
  · -- variation
    rw [sum_Icc_one_eq (fun n => |dsRho τ X (n + 1) - dsRho τ X n|)]
    have hstep : ∀ m : ℕ, |dsRho τ X (m + 1 + 1) - dsRho τ X (m + 1)| ≤
        c * (1024 / x X * B) + c * |N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 2)) -
          N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 1))| := by
      intro m
      have e2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have e1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [rho_eq τ hτ hZ hZx, rho_eq τ hτ hZ hZx, e2, e1]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hm2 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      obtain ⟨a0, a1⟩ := delta_bounds hτ hZ hZx hm2
      set D2 := N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 2))
      set D1 := N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 1))
      set w2 := dsRw X ((m : ℝ) + 2)
      set w1 := dsRw X ((m : ℝ) + 1)
      have hw : |w2 - w1| ≤ 1024 / x X := by
        have := dsRw_lip X hx0 ((m : ℝ) + 2) ((m : ℝ) + 1)
        rw [show (m : ℝ) + 2 - ((m : ℝ) + 1) = 1 by ring, abs_one, mul_one] at this
        exact this
      have w0 : 0 ≤ w1 := DsM1.dsRw_nonneg X _
      have w1' : w1 ≤ 1 := DsM1.dsRw_le_one X _
      have e : c * w2 * D2 - c * w1 * D1 = c * ((w2 - w1) * D2 + w1 * (D2 - D1)) := by ring
      rw [e, abs_mul, abs_of_nonneg hc0, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      calc |(w2 - w1) * D2 + w1 * (D2 - D1)| ≤ |w2 - w1| * D2 + w1 * |D2 - D1| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg w0]
        _ ≤ 1024 / x X * B + 1 * |D2 - D1| := by
            gcongr
        _ = _ := by rw [one_mul]
    have hvar := delta_var hτ hx hZ hZx (Y X)
    have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
    calc ∑ m ∈ range (Y X), |dsRho τ X (m + 1 + 1) - dsRho τ X (m + 1)| ≤
          ∑ m ∈ range (Y X), (c * (1024 / x X * B) + c * |N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 2)) -
            N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 1))|) := sum_le_sum fun m _ => hstep m
      _ = (Y X : ℝ) * (c * (1024 / x X * B)) + c * ∑ m ∈ range (Y X),
            |N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 2)) - N4 (zR X) (x X) (Dn τ X ((m : ℝ) + 1))| := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
      _ ≤ (Y X : ℝ) * (c * (1024 / x X * B)) + c * (1207 * 765 / Real.log (zR X) * I ^ 4) := by
          gcongr
      _ = 2048 * (c * B) + 1207 * (c * B) := by
          rw [hY, hB]; field_simp; ring
      _ ≤ 2048 * (765 / 120 * (15 / 2) * (15 / 2) ^ 4) + 1207 * (765 / 120 * (15 / 2) * (15 / 2) ^ 4) := by
          gcongr
      _ ≤ 10 ^ 9 := by norm_num

end

end Goldbach
