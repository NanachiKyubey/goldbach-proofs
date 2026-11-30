import Conjectures.Cuts.Taskec8ca83430e2a9ce530c235f

open Finset MeasureTheory Filter
open GoldbachTransitionSquare GoldbachBandExponent
open scoped Topology

namespace Conjectures.Goldbach.B22ExtendedExteriorReduction_aux

noncomputable section

/-- Sum the one-shell estimate by doubling the lower endpoint until the upper endpoint
is reached. The two terms account for the spectrum length and point separation. -/
theorem dyadic_shell_bound (shell : ℕ → ℕ → ℂ) (length scale : ℝ)
    (hlength : 0 ≤ length) (hscale : 0 ≤ scale)
    (split : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → shell a c = shell a b + shell b c)
    (estimate : ∀ {a b : ℕ}, 1 ≤ a →
      ‖shell a b‖ ≤ scale * (length / a + (b : ℝ)^2 / a))
    {lo hi : ℕ} (hlo : 1 ≤ lo) (horder : lo ≤ hi) :
    ‖shell lo hi‖ ≤ scale * (2 * length / lo + 4 * (2 * (hi : ℝ) - lo)) := by
  have induct (remaining : ℕ) : ∀ a : ℕ, 1 ≤ a → a ≤ hi → hi - a = remaining →
      ‖shell a hi‖ ≤ scale * (2 * length / a + 4 * (2 * (hi : ℝ) - a)) := by
    induction remaining using Nat.strong_induction_on with
    | ind remaining ih =>
      intro a ha hahi hremaining
      have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      by_cases hend : hi ≤ 2 * a
      · have hsize : (hi : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hend
        have hquad : (hi : ℝ)^2 / a ≤ 2 * hi := (div_le_iff₀ ha').mpr (by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hsize) (Nat.cast_nonneg hi : (0 : ℝ) ≤ hi)])
        have hahi' : (a : ℝ) ≤ hi := by exact_mod_cast hahi
        refine (estimate ha).trans (mul_le_mul_of_nonneg_left ?_ hscale)
        rw [mul_div_assoc]
        linarith [div_nonneg hlength ha'.le]
      · have hstep : 2 * a ≤ hi := by omega
        have hfirst := estimate (a := a) (b := 2 * a) ha
        have hrest := ih (hi - 2 * a) (by omega) (2 * a) (by omega) hstep rfl
        calc
          ‖shell a hi‖ ≤ ‖shell a (2 * a)‖ + ‖shell (2 * a) hi‖ := by
            rw [split (show a ≤ 2 * a by omega) hstep]
            exact norm_add_le ..
          _ ≤ _ := add_le_add hfirst hrest
          _ = _ := by
            push_cast
            field_simp [ha'.ne']
            ring
  exact induct (hi - lo) lo hlo horder rfl

private theorem wide_mono (n H : ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    wide n lo H ⊆ wide n hi H := by
  rintro x ⟨q, a, hq, hqlo, ha, hcop, hnear⟩
  exact ⟨q, a, hq, hqlo.trans h, ha, hcop, hnear⟩

theorem pairIntegral_diff_split (n : ℕ) (w : ℕ → ℝ) {A B C : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAB : A ⊆ B) (hBC : B ⊆ C) :
    pairIntegral (C \ A) n w w = pairIntegral (B \ A) n w w + pairIntegral (C \ B) n w w := by
  let f := fun x : ℝ => fourierSum n w x * fourierSum n w x *
    GoldbachTransitionSquare.phase (-(n : ℝ) * x)
  have hleft := integrable_pair _ (hB.diff hA) n w w
  have hright := integrable_pair _ (hC.diff hB) n w w
  change (∫ x in (0 : ℝ)..1, (C \ A).indicator f x) =
    (∫ x in (0 : ℝ)..1, (B \ A).indicator f x) + ∫ x in (0 : ℝ)..1, (C \ B).indicator f x
  rw [← intervalIntegral.integral_add hleft hright]
  apply intervalIntegral.integral_congr
  intro x _
  have hUnion : (B \ A) ∪ (C \ B) = C \ A := by
    ext y
    have hAB' := @hAB y
    have hBC' := @hBC y
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  have hDisjoint : Disjoint (B \ A) (C \ B) :=
    Set.disjoint_left.mpr fun _ hy hz => hz.2 hy.1
  simpa only [hUnion, Pi.add_apply] using
    congrFun (Set.indicator_union_of_disjoint (f := f) hDisjoint) x

/-- An integrated large-sieve allowance for a whole denominator range at the original
arc radii. The upper endpoint has linear cost after subdivision. -/
theorem denominator_shell_bound (n H lo hi : ℕ) (hn : 0 < n) (hlo : 1 ≤ lo)
    (horder : lo ≤ hi) (w : ℕ → ℝ) :
    ‖pairIntegral (wide n hi H \ wide n lo H) n w w‖ ≤
      2 * ((H : ℝ) / n) * (∑ k ∈ range (n + 1), (w k)^2) *
        (2 * (Real.pi * (n + 1 : ℕ)) / lo + 4 * (2 * (hi : ℝ) - lo)) := by
  let E := ∑ k ∈ range (n + 1), (w k)^2
  let A := Real.pi * (n + 1 : ℕ)
  let K := 2 * ((H : ℝ) / n) * E
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  apply dyadic_shell_bound (fun lo hi => pairIntegral (wide n hi H \ wide n lo H) n w w)
    A K hA hK _ _ hlo horder
  · intro a b c hab hbc
    exact pairIntegral_diff_split n w (wide_measurable ..) (wide_measurable ..)
      (wide_measurable ..) (wide_mono n H hab) (wide_mono n H hbc)
  · intro a b ha
    have har : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hdenom : (H : ℝ) / (((a + 1 : ℕ) : ℝ) * n) ≤ (H : ℝ) / ((a : ℝ) * n) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos har hnr)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ a) hnr.le)
    calc
      _ ≤ 2 * ((H : ℝ) / (((a + 1 : ℕ) : ℝ) * n)) * ((A + (b : ℝ)^2) * E) :=
        GoldbachB22Band.shell_pair_bound n H b a hn ha w
      _ ≤ 2 * ((H : ℝ) / ((a : ℝ) * n)) * ((A + (b : ℝ)^2) * E) := by gcongr
      _ = K * (A / a + (b : ℝ)^2 / a) := by
        dsimp only [K]
        field_simp [har.ne', hnr.ne']

/-- Keep the frozen height, and stop a logarithmic factor below the Dirichlet cutoff. -/
def extendedDenom (n : ℕ) : ℕ :=
  max (ceilingDenom n) ⌊(n : ℝ) / ((height n : ℝ) * (logScale n)^6)⌋₊

def extendedShellAt (n D : ℕ) : ℂ :=
  pairIntegral (wide n D (height n) \ wide n (ceilingDenom n) (height n))
    n (weight n) (weight n)

def extendedShell (n : ℕ) : ℂ := extendedShellAt n (extendedDenom n)

theorem logScale_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ logScale n := by
  unfold logScale
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]

private theorem cutoffB_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cutoffB n :=
  (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

theorem height_pos {n : ℕ} (hn : 2 ≤ n) : 0 < height n := by
  unfold height
  have hc : 0 < cutoffB n := cutoffB_ge_one (by omega)
  have hl : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
  positivity

theorem height_bound {n : ℕ} (hn : 2 ≤ n) :
    (height n : ℝ) ≤ 4096 * (n : ℝ)^(1/3 : ℝ) * (logScale n)^2 := by
  have hraw := Real.natLog_le_logb (n + 2) 2
  rw [Real.logb] at hraw
  push_cast at hraw
  have hlogTwo : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsquare : (n : ℝ) + 2 ≤ (n : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) hsquare
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hbase := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hraw
  have hfactor := mul_le_mul_of_nonneg_left hlogTwo
    (Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)
  have hb : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * logScale n := by
    unfold logScale
    linarith only [hbase, hfactor, hlog]
  have hc : (cutoffB n : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
  unfold height
  push_cast
  calc
    _ ≤ 256 * (n : ℝ)^(1/3 : ℝ) * (4 * logScale n)^2 := by gcongr
    _ = _ := by ring

private theorem ceiling_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^(5/12 : ℝ) / 2 ≤ (ceilingDenom n : ℝ) ∧
      (ceilingDenom n : ℝ) ≤ (n : ℝ)^(5/12 : ℝ) := by
  have hb : 1 ≤ ceilingDenom n := (cutoffB_ge_one hn).trans (le_max_left ..)
  have hb' : (1 : ℝ) ≤ ceilingDenom n := by exact_mod_cast hb
  have hfloor : (⌊(n : ℝ)^(5/12 : ℝ)⌋₊ : ℝ) ≤ ceilingDenom n := by
    exact_mod_cast le_max_right (cutoffB n) ⌊(n : ℝ)^(5/12 : ℝ)⌋₊
  constructor
  · linarith [Nat.lt_floor_add_one ((n : ℝ)^(5/12 : ℝ))]
  · unfold ceilingDenom
    rw [Nat.cast_max]
    apply max_le _ (Nat.floor_le (by positivity))
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))

private theorem height_budget {n : ℕ} (hn : 2 ≤ n) :
    (height n : ℝ) / (ceilingDenom n : ℝ) ≤
        8192 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 ∧
    (height n : ℝ) * (ceilingDenom n : ℝ) / n ≤
        4096 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hnr
  obtain ⟨hlower, hupper⟩ := ceiling_bounds hn1
  have hheight := height_bound hn
  constructor
  · calc
      _ ≤ (4096 * (n : ℝ)^(1/3 : ℝ) * (logScale n)^2) / ((n : ℝ)^(5/12 : ℝ) / 2) :=
        div_le_div₀ (by positivity) hheight (by positivity) hlower
      _ = 8192 * ((n : ℝ)^(1/3 : ℝ) / (n : ℝ)^(5/12 : ℝ)) * (logScale n)^2 := by ring
      _ = _ := by rw [← Real.rpow_sub hpos]; norm_num
  · calc
      _ ≤ ((4096 * (n : ℝ)^(1/3 : ℝ) * (logScale n)^2) * (n : ℝ)^(5/12 : ℝ)) / n := by
        gcongr
      _ = 4096 * ((n : ℝ)^((1/3 : ℝ) + 5/12) / (n : ℝ)^((1 : ℝ))) * (logScale n)^2 := by
        rw [Real.rpow_add hpos, Real.rpow_one]
        ring
      _ ≤ 4096 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 := by
        rw [← Real.rpow_sub hpos]
        gcongr
        norm_num

private theorem extendedDenom_budget {n : ℕ} (hn : 2 ≤ n) :
    (height n : ℝ) / n * (extendedDenom n : ℝ) ≤
      (height n : ℝ) * (ceilingDenom n : ℝ) / n + 1 / (logScale n)^6 := by
  have hH : (0 : ℝ) < height n := by exact_mod_cast height_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < logScale n := zero_lt_one.trans_le (logScale_ge_one (by omega))
  let x := (n : ℝ) / ((height n : ℝ) * (logScale n)^6)
  have hx : 0 ≤ x := by positivity
  have hD : (extendedDenom n : ℝ) ≤ (ceilingDenom n : ℝ) + x := by
    change (max (ceilingDenom n) ⌊x⌋₊ : ℕ) ≤ ((ceilingDenom n : ℝ) + x)
    rw [Nat.cast_max]
    exact max_le (le_add_of_nonneg_right hx)
      ((Nat.floor_le hx).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  calc
    _ ≤ (height n : ℝ) / n * ((ceilingDenom n : ℝ) + x) := by gcongr
    _ = _ := by
      dsimp only [x]
      field_simp [hH.ne', hn'.ne', hL.ne']

/-- The band between the verified cutoff and the enlarged cutoff contributes a uniform
sublinear error. This estimate keeps both the original weight and the original height. -/
theorem extendedShellAt_bound {n D : ℕ} (hn : 2 ≤ n) (hBD : ceilingDenom n ≤ D)
    (hD : D ≤ extendedDenom n) :
    ‖extendedShellAt n D‖ ≤ (n : ℝ) *
      (327680 * (logScale n)^7 * (n : ℝ)^(-(1/12 : ℝ)) + 16 / logScale n) := by
  let B := ceilingDenom n
  let L := logScale n
  let E := ∑ k ∈ range (n + 1), (weight n k)^2
  have hn1 : 1 ≤ n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnp : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hB : 1 ≤ B := (cutoffB_ge_one hn1).trans (le_max_left ..)
  have hBp : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hBD' : (B : ℝ) ≤ D := by exact_mod_cast hBD
  have hL : 0 < L := zero_lt_one.trans_le (logScale_ge_one hn1)
  have hE : E ≤ (n : ℝ) * L^5 := GoldbachB22Band.full_weight_log_energy n _ _ _ hn1
  have inner := denominator_shell_bound n (height n) B D (by omega) hB hBD (weight n)
  obtain ⟨hHB, hHBN⟩ := height_budget hn
  have hDC : (height n : ℝ) / n * D ≤ (height n : ℝ) / n * extendedDenom n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by positivity)
  have hcap := (hDC.trans (extendedDenom_budget hn)).trans
    (add_le_add hHBN le_rfl)
  have hpi : Real.pi * (n + 1 : ℕ) ≤ 8 * (n : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have hs : 0 ≤ 2 * (Real.pi * (n + 1 : ℕ)) / (B : ℝ) + 4 * (2 * (D : ℝ) - B) := by
    apply add_nonneg (by positivity)
    apply mul_nonneg (by norm_num)
    linarith [Nat.cast_nonneg D (α := ℝ)]
  unfold extendedShellAt
  calc
    _ ≤ 2 * ((height n : ℝ) / n) * E *
        (2 * (Real.pi * (n + 1 : ℕ)) / B + 4 * (2 * (D : ℝ) - B)) := inner
    _ ≤ 2 * ((height n : ℝ) / n) * ((n : ℝ) * L^5) * (16 * (n : ℝ) / B + 8 * (D : ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) _ hs (by positivity)
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ hBp.le
        linarith only [hpi]
      · linarith [Nat.cast_nonneg B (α := ℝ)]
    _ = (n : ℝ) * (32 * L^5 * ((height n : ℝ) / B) +
        16 * L^5 * ((height n : ℝ) / n * D)) := by field_simp [hBp.ne', hnp.ne']; ring
    _ ≤ (n : ℝ) * (32 * L^5 * (8192 * (n : ℝ)^(-(1/12 : ℝ)) * L^2) +
        16 * L^5 * (4096 * (n : ℝ)^(-(1/12 : ℝ)) * L^2 + 1 / L^6)) := by
      apply mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hHB (by positivity))
        (mul_le_mul_of_nonneg_left hcap (by positivity))) (Nat.cast_nonneg n)
    _ = _ := by
      change _ = (n : ℝ) * (327680 * L^7 * (n : ℝ)^(-(1/12 : ℝ)) + 16 / L)
      field_simp [hL.ne']
      ring

theorem extendedShell_bound {n : ℕ} (hn : 2 ≤ n) :
    ‖extendedShell n‖ ≤ (n : ℝ) *
      (327680 * (logScale n)^7 * (n : ℝ)^(-(1/12 : ℝ)) + 16 / logScale n) :=
  extendedShellAt_bound hn (le_max_left ..) le_rfl

private theorem logScale_tendsto : Tendsto logScale atTop atTop :=
  tendsto_atTop_mono (fun n => by
    change Real.log (n : ℝ) ≤ 1 + Real.log (n : ℝ)
    linarith)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem div_logScale_tendsto (c : ℝ) :
    Tendsto (fun n : ℕ => c / logScale n) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (logScale n)⁻¹) atTop (𝓝 0) :=
    logScale_tendsto.inv_tendsto_atTop
  simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := c)).mul hinv

private theorem logScale_power_bound {n : ℕ} (hn : 1 ≤ n) :
    (logScale n)^7 * (n : ℝ)^(-(1/12 : ℝ)) ≤
      (169 : ℝ)^7 * (n : ℝ)^(-(1/24 : ℝ)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_le_rpow_div (x := (n : ℝ)) hp.le (by norm_num : (0 : ℝ) < 1/168)
  have h1 : 1 ≤ (n : ℝ)^(1/168 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hL : logScale n ≤ 169 * (n : ℝ)^(1/168 : ℝ) := by
    unfold logScale
    linarith
  have hpow : ((n : ℝ)^(1/168 : ℝ))^7 = (n : ℝ)^(1/24 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  calc
    _ ≤ (169 * (n : ℝ)^(1/168 : ℝ))^7 * (n : ℝ)^(-(1/12 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans (logScale_ge_one hn)) hL 7)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = _ := by
      rw [mul_pow, hpow, mul_assoc, ← Real.rpow_add hp]
      norm_num

theorem extendedShellAt_small (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ D : ℕ, ceilingDenom n ≤ D → D ≤ extendedDenom n →
      ‖extendedShellAt n D‖ ≤ e * (n : ℝ) := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ)^(-(1/24 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 327680 * (169 : ℝ)^7 * (n : ℝ)^(-(1/24 : ℝ)) +
      16 / logScale n) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_const_nhds (x := (327680 * (169 : ℝ)^7))).mul hp).add (div_logScale_tendsto 16)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 e he)
  refine ⟨max 2 N, fun n hn D hBD hD => ?_⟩
  have hn2 := (le_max_left 2 N).trans hn
  have herr := hN n ((le_max_right 2 N).trans hn)
  apply (extendedShellAt_bound hn2 hBD hD).trans
  rw [mul_comm e]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  calc
    _ ≤ 327680 * ((169 : ℝ)^7 * (n : ℝ)^(-(1/24 : ℝ))) + 16 / logScale n := by
      simpa only [mul_assoc] using add_le_add
        (mul_le_mul_of_nonneg_left (logScale_power_bound (show 1 ≤ n by omega))
          (by norm_num : (0 : ℝ) ≤ 327680)) (le_rfl (a := 16 / logScale n))
    _ ≤ e := by rw [← mul_assoc]; exact herr.le

theorem extendedShell_small : smallEven extendedShell := by
  intro e he
  obtain ⟨N, hN⟩ := extendedShellAt_small e he
  exact ⟨N, fun n hn _ => hN n hn (extendedDenom n) (le_max_left ..) le_rfl⟩

private theorem smallEven_add {f g : ℕ → ℂ} (hf : smallEven f) (hg : smallEven g) :
    smallEven (fun n => f n + g n) := by
  intro e he
  obtain ⟨N, hN⟩ := hf (e / 2) (half_pos he)
  obtain ⟨M, hM⟩ := hg (e / 2) (half_pos he)
  refine ⟨max N M, fun n hn heven => ?_⟩
  calc
    _ ≤ ‖f n‖ + ‖g n‖ := norm_add_le ..
    _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) := by
      exact add_le_add (hN n ((le_max_left ..).trans hn) heven)
        (hM n ((le_max_right ..).trans hn) heven)
    _ = _ := by ring

private theorem smallEven_iff_of_difference {f g : ℕ → ℂ}
    (h : smallEven (fun n => f n - g n)) : smallEven f ↔ smallEven g := by
  have swap : smallEven (fun n => g n - f n) := by
    intro e he
    obtain ⟨N, hN⟩ := h e he
    exact ⟨N, fun n hn heven => by rw [norm_sub_rev]; exact hN n hn heven⟩
  exact ⟨fun hf => by simpa only [sub_add_cancel] using smallEven_add swap hf,
    fun hg => by simpa only [sub_add_cancel] using smallEven_add h hg⟩

def exteriorAt (n D : ℕ) : Set ℝ := (wide n D (height n))ᶜ

def exterior (n : ℕ) : Set ℝ := exteriorAt n (extendedDenom n)

def exteriorValue (n : ℕ) : ℂ := pairIntegral (exterior n) n (weight n) (weight n)

theorem fullValue_eq_shells_add_exteriorAt (n D : ℕ) (hBD : ceilingDenom n ≤ D) :
    fullValue n = GoldbachB22Band.shellValue n (cutoffB n) + extendedShellAt n D +
      pairIntegral (exteriorAt n D) n (weight n) (weight n) := by
  let A := wide n (cutoffB n) (height n)
  let B := wide n (ceilingDenom n) (height n)
  let C := wide n D (height n)
  have hAB : A ⊆ B := wide_mono n (height n) (le_max_left ..)
  have hBC : B ⊆ C := wide_mono n (height n) hBD
  have hA : MeasurableSet A := wide_measurable ..
  have hB : MeasurableSet B := wide_measurable ..
  have hC : MeasurableSet C := wide_measurable ..
  have hb := pairIntegral_diff_split n (weight n) hA hB hC hAB hBC
  have hc := pairIntegral_diff_split n (weight n) hA hC MeasurableSet.univ
    (hAB.trans hBC) (Set.subset_univ C)
  change pairIntegral Aᶜ n (weight n) (weight n) =
    pairIntegral (B \ A) n (weight n) (weight n) +
      pairIntegral (C \ B) n (weight n) (weight n) + pairIntegral Cᶜ n (weight n) (weight n)
  rw [← hb]
  simpa only [← Set.compl_eq_univ_sdiff] using hc

theorem fullValue_eq_shells_add_exterior (n : ℕ) :
    fullValue n = GoldbachB22Band.shellValue n (cutoffB n) + extendedShell n + exteriorValue n :=
  fullValue_eq_shells_add_exteriorAt n (extendedDenom n) (le_max_left ..)

theorem full_iff_extended_exterior : smallEven fullValue ↔ smallEven exteriorValue := by
  have hb : smallEven (fun n => GoldbachB22Band.shellValue n (cutoffB n)) :=
    Conjectures.Cuts.Taskec8ca83430e2a9ce530c235f
  apply smallEven_iff_of_difference
  have h : (fun n => fullValue n - exteriorValue n) =
      fun n => GoldbachB22Band.shellValue n (cutoffB n) + extendedShell n := by
    funext n
    rw [fullValue_eq_shells_add_exterior, add_sub_cancel_right]
  rw [h]
  exact smallEven_add hb extendedShell_small

/-- The additive summands below this cutoff have sublinear square-comparison error. -/
def endpointLimit (n : ℕ) : ℕ := ⌊(n : ℝ) / (logScale n)^12⌋₊

def interiorWeight (n k : ℕ) : ℝ :=
  if endpointLimit n < k then weight n k else 0

private theorem removed_energy {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), (weight n k - interiorWeight n k)^2) ≤
      (n : ℝ) / (logScale n)^7 := by
  let T := endpointLimit n
  let L := logScale n
  have hL := logScale_ge_one hn
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hT : (T : ℝ) ≤ (n : ℝ) / L^12 := Nat.floor_le (by positivity)
  have hTnR : (T : ℝ) ≤ (n : ℝ) := hT.trans
    (div_le_self (Nat.cast_nonneg n) (one_le_pow₀ hL))
  have hTn : T ≤ n := by exact_mod_cast hTnR
  have hsum : (∑ k ∈ range (n + 1), (weight n k - interiorWeight n k)^2) =
      ∑ k ∈ range (T + 1), (weight n k)^2 := by
    calc
      _ = ∑ k ∈ range (T + 1), (weight n k - interiorWeight n k)^2 := by
        symm
        apply sum_subset (range_mono (Nat.succ_le_succ hTn))
        intro k _ hk
        have hk' : endpointLimit n < k := by
          change T < k
          simpa only [mem_range, Nat.lt_succ_iff, not_le] using hk
        simp [interiorWeight, hk']
      _ = _ := by
        apply sum_congr rfl
        intro k hk
        have hk' : ¬endpointLimit n < k := not_lt_of_ge (Nat.le_of_lt_succ (mem_range.mp hk))
        simp [interiorWeight, hk']
  rw [hsum]
  by_cases hzero : T = 0
  · have h0 : weight n 0 = 0 := by simp [weight, band]
    rw [hzero]
    simpa [h0] using (div_nonneg (Nat.cast_nonneg n) (pow_nonneg hLp.le 7))
  · have ht1 : 1 ≤ T := by omega
    have htpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hlog : logScale T ≤ L := by
      unfold logScale
      dsimp only [L]
      exact add_le_add le_rfl (Real.log_le_log htpos hTnR)
    calc
      _ ≤ (T : ℝ) * (logScale T)^5 := GoldbachB22Band.full_weight_log_energy T _ _ _ ht1
      _ ≤ ((n : ℝ) / L^12) * L^5 := by
        exact mul_le_mul hT (pow_le_pow_left₀ (zero_le_one.trans (logScale_ge_one ht1)) hlog 5)
          (pow_nonneg (zero_le_one.trans (logScale_ge_one ht1)) _) (by positivity)
      _ = _ := by
        change ((n : ℝ) / L^12) * L^5 = (n : ℝ) / L^7
        field_simp [hLp.ne']

private theorem combined_energy {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), (weight n k + interiorWeight n k)^2) ≤
      4 * ((n : ℝ) * (logScale n)^5) := by
  calc
    _ ≤ ∑ k ∈ range (n + 1), 4 * (weight n k)^2 := by
      apply sum_le_sum
      intro k _
      by_cases hk : endpointLimit n < k
      · have hv : interiorWeight n k = weight n k := by simp [interiorWeight, hk]
        rw [hv, ← two_mul, mul_pow]
        norm_num
      · have hv : interiorWeight n k = 0 := by simp [interiorWeight, hk]
        rw [hv, add_zero]
        nlinarith only [sq_nonneg (weight n k)]
    _ = 4 * ∑ k ∈ range (n + 1), (weight n k)^2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (GoldbachB22Band.full_weight_log_energy n _ _ _ hn) (by norm_num)

/-- The same restriction of the two summands works on every measurable arc mask. -/
theorem endpointRemoval_bound (s : Set ℝ) (hs : MeasurableSet s) {n : ℕ} (hn : 1 ≤ n) :
    ‖pairIntegral s n (weight n) (weight n) -
      pairIntegral s n (interiorWeight n) (interiorWeight n)‖ ≤ 2 * (n : ℝ) / logScale n := by
  let L := logScale n
  have hL : 0 < L := zero_lt_one.trans_le (logScale_ge_one hn)
  let scale := 2 * L^6
  have hscl : 0 < scale := by positivity
  rw [pairIntegral_sub_squares s hs]
  apply (pairIntegral_le_energy s hs n _ _ hscl).trans
  calc
    _ ≤ (1/2 : ℝ) * (scale * ((n : ℝ) / L^7) + scale⁻¹ * (4 * ((n : ℝ) * L^5))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left (removed_energy hn) hscl.le)
        (mul_le_mul_of_nonneg_left (combined_energy hn) (inv_nonneg.mpr hscl.le))
    _ = _ := by
      change _ = 2 * (n : ℝ) / L
      dsimp only [scale]
      field_simp [hL.ne']
      ring

set_option maxHeartbeats 800000 in
/-- Both errors fit in one budget uniformly over the allowed denominator cutoffs. -/
theorem uniform_reduction :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ D : ℕ, ceilingDenom n ≤ D → D ≤ extendedDenom n →
        let J := pairIntegral (exteriorAt n D) n (weight n) (weight n)
        let R := pairIntegral (exteriorAt n D) n (interiorWeight n) (interiorWeight n)
        ‖fullValue n - J‖ + ‖J - R‖ ≤ e * (n : ℝ) := by
  intro e he
  have he' : 0 < e / 3 := by positivity
  have hprevious : smallEven (fun n => GoldbachB22Band.shellValue n (cutoffB n)) :=
    Conjectures.Cuts.Taskec8ca83430e2a9ce530c235f
  obtain ⟨N₀, hN₀⟩ := hprevious (e / 3) he'
  obtain ⟨N₁, hN₁⟩ := extendedShellAt_small (e / 3) he'
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp (div_logScale_tendsto 2)).2 _ he')
  refine ⟨max 1 (max N₀ (max N₁ N₂)), ?_⟩
  intro n hn heven D hlo hhi
  dsimp only
  rw [fullValue_eq_shells_add_exteriorAt n D hlo, add_sub_cancel_right]
  have hn1 : 1 ≤ n := by omega
  have htail := endpointRemoval_bound (n := n) (exteriorAt n D) (wide_measurable ..).compl hn1
  have hscaled : 2 * (n : ℝ) / logScale n ≤ (e / 3) * (n : ℝ) := by
    rw [show 2 * (n : ℝ) / logScale n = (2 / logScale n) * (n : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (hN₂ n (by omega)).le (Nat.cast_nonneg n)
  calc
    _ ≤ (‖GoldbachB22Band.shellValue n (cutoffB n)‖ + ‖extendedShellAt n D‖) + _ :=
      (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ ((e / 3) * (n : ℝ) + (e / 3) * (n : ℝ)) + (e / 3) * (n : ℝ) :=
      (add_le_add (add_le_add (hN₀ n (by omega) heven) (hN₁ n (by omega) D hlo hhi))
        (htail.trans hscaled))
    _ = _ := by ring

def interiorExteriorValue (n : ℕ) : ℂ :=
  pairIntegral (exterior n) n (interiorWeight n) (interiorWeight n)

theorem full_iff_interior_exterior : smallEven fullValue ↔ smallEven interiorExteriorValue := by
  refine full_iff_extended_exterior.trans (smallEven_iff_of_difference ?_)
  intro e he
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (div_logScale_tendsto 2)).2 e he)
  refine ⟨max 1 N, fun n hn _ => ?_⟩
  have hmeas : MeasurableSet (exterior n) := (wide_measurable ..).compl
  have h1 := endpointRemoval_bound (exterior n) hmeas ((le_max_left ..).trans hn)
  have h2 := hN n ((le_max_right ..).trans hn)
  exact h1.trans (calc
    _ = (2 / logScale n) * (n : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2.le (Nat.cast_nonneg n))

/-- Dirichlet approximation at the same height used in the frozen arcs. -/
def dirichletDenom (n : ℕ) : ℕ := max 1 ⌈(n : ℝ) / (height n : ℝ)⌉₊

theorem unit_subset_dirichlet_wide {n : ℕ} (hn : 2 ≤ n) :
    Set.Icc (0 : ℝ) 1 ⊆ wide n (dirichletDenom n) (height n) := by
  intro x hx
  let N := dirichletDenom n
  have hN : 0 < N := Nat.succ_le_iff.mp (show 1 ≤ N from le_max_left ..)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hH : (0 : ℝ) < height n := by exact_mod_cast height_pos hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨r, happrox, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le x hN
  have hdenpos : 0 < r.den := Rat.pos r
  have hq : (0 : ℝ) < r.den := by exact_mod_cast hdenpos
  have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def _
  have hdist : |x - (r : ℝ)| < 1 / (r.den : ℝ) := happrox.trans_lt
    (one_div_lt_one_div_of_lt hq (by nlinarith [mul_pos hNr hq]))
  have hscaledEq : (x - (r : ℝ)) * (r.den : ℝ) =
      x * (r.den : ℝ) - (r.num : ℝ) := by
    rw [hcast, sub_mul, div_mul_cancel₀ _ hq.ne']
  have hscaled : |x * (r.den : ℝ) - (r.num : ℝ)| < 1 := by
    calc
      _ = |x - (r : ℝ)| * (r.den : ℝ) := by rw [← hscaledEq, abs_mul, abs_of_pos hq]
      _ < (1 / (r.den : ℝ)) * (r.den : ℝ) := mul_lt_mul_of_pos_right hdist hq
      _ = 1 := by field_simp [hq.ne']
  have hxq0 := mul_nonneg hx.1 hq.le
  have hxq1 : x * (r.den : ℝ) ≤ r.den := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.2 hq.le
  have hnumlo : (-1 : ℤ) < r.num := by
    exact_mod_cast (show (-1 : ℝ) < (r.num : ℝ) by linarith [(abs_lt.mp hscaled).2])
  have hnumhi : r.num < (r.den : ℤ) + 1 := by
    exact_mod_cast (show (r.num : ℝ) < (r.den : ℝ) + 1 by linarith [(abs_lt.mp hscaled).1])
  have hAbs : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (by omega)
  have hnum : r.num.natAbs ≤ r.den := by
    exact_mod_cast (hAbs.trans_le (show r.num ≤ (r.den : ℤ) by omega))
  have hcastNum : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hAbs
  have hceil : (n : ℝ) / (height n : ℝ) ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈(n : ℝ) / (height n : ℝ)⌉₊ ≤ N from le_max_right ..))
  have hheight : (n : ℝ) ≤ (height n : ℝ) * ((N : ℝ) + 1) := by
    linarith [(div_le_iff₀ hH).mp hceil]
  have hwidth : 1 / (((N : ℝ) + 1) * (r.den : ℝ)) ≤
      (height n : ℝ) / ((r.den : ℝ) * (n : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (mul_pos hq hnr)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hheight hq.le]
  refine ⟨r.den, r.num.natAbs, hdenpos, hden, hnum, r.reduced, ?_⟩
  rw [hcastNum, ← hcast]
  exact happrox.trans hwidth

/-- Each remaining angle admits a reduced fraction in the final denominator window. -/
theorem exterior_denominator_window {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hext : x ∈ exterior n) :
    ∃ q a : ℕ, extendedDenom n < q ∧ q ≤ dirichletDenom n ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ) / q| ≤ (height n : ℝ) / ((q : ℝ) * n) := by
  obtain ⟨q, a, hq, hhi, ha, hc, hw⟩ := unit_subset_dirichlet_wide hn hx
  refine ⟨q, a, ?_, hhi, ha, hc, hw⟩
  by_contra! hlo
  exact hext ⟨q, a, hq, hlo, ha, hc, hw⟩

theorem interiorExterior_eq_dirichlet_shell {n : ℕ} (hn : 2 ≤ n) :
    interiorExteriorValue n = pairIntegral
      (wide n (dirichletDenom n) (height n) \ wide n (extendedDenom n) (height n))
      n (interiorWeight n) (interiorWeight n) := by
  unfold interiorExteriorValue exterior exteriorAt pairIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  have hunit : x ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le zero_le_one] using hx
  have hcovered := unit_subset_dirichlet_wide hn hunit
  by_cases h : x ∈ wide n (extendedDenom n) (height n)
  · have hout : x ∉ (wide n (extendedDenom n) (height n))ᶜ := fun hx' => hx' h
    have hshell : x ∉ wide n (dirichletDenom n) (height n) \ wide n (extendedDenom n) (height n) :=
      fun hx' => hx'.2 h
    rw [Set.indicator_of_notMem hout, Set.indicator_of_notMem hshell]
  · have hin : x ∈ (wide n (extendedDenom n) (height n))ᶜ := h
    have hshell : x ∈ wide n (dirichletDenom n) (height n) \ wide n (extendedDenom n) (height n) :=
      ⟨hcovered, h⟩
    rw [Set.indicator_of_mem hin, Set.indicator_of_mem hshell]

end
end Conjectures.Goldbach.B22ExtendedExteriorReduction_aux

open Conjectures.Goldbach.B22ExtendedExteriorReduction_aux in
/-- The exact frozen statement of the Type-II cell B22 reduces in both directions. -/
theorem Conjectures.Goldbach.B22ExtendedExteriorReduction_aux.frozen_iff_interior_exterior :
    (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
    let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t));
    let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
    let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
    let H := fun n : ℕ => 256 * Q₁ n * Q n;
    let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
    let Λ := ArithmeticFunction.vonMangoldt;
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ);
    let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊;
    let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊;
    let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
    let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a);
    let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume;
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₂ n)‖ ≤ e * (n : ℝ)) ↔ smallEven interiorExteriorValue :=
  full_iff_interior_exterior

set_option maxHeartbeats 1200000 in
/-- Uniform signed-error reduction for the Type-II cell B22. -/
theorem Conjectures.Goldbach.B22ExtendedExteriorReduction :
    let Q := fun n : ℕ => ⌊(n : ℝ)^(1/3 : ℝ)⌋₊;
    let H : ℕ → ℕ := fun n => 256 * Q n * (Nat.log 2 (n+2))^2;
    let B := fun n : ℕ => max (Q n) ⌊(n : ℝ)^(5/12 : ℝ)⌋₊;
    let L := fun n : ℕ => 1 + Real.log (n : ℝ);
    let M := fun n : ℕ => max (B n) ⌊(n : ℝ) / ((H n : ℝ) * (L n)^6)⌋₊;
    let U := fun n : ℕ => ⌊(n : ℝ)^(1/16 : ℝ)⌋₊;
    let A := fun n : ℕ => ⌊(n : ℝ)^(1/4 : ℝ)⌋₊;
    let w := fun n m : ℕ =>
      ∑ a ∈ m.divisors.filter (fun a => A n < a ∧ a ≤ Q n ∧ U n < m/a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (m/a);
    let v := fun n m : ℕ => if ⌊(n : ℝ)/(L n)^12⌋₊ < m then w n m else 0;
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I);
    let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n+1), (u k : ℂ) * E ((k : ℝ)*t);
    let W := fun n D : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t-(a : ℝ)/(q : ℝ)| ≤ (H n : ℝ)/((q : ℝ)*(n : ℝ))};
    let J := fun (n D : ℕ) (u : ℕ → ℝ) =>
      intervalIntegral ((W n D)ᶜ.indicator fun t => S n u t * S n u t * E (-(n : ℝ)*t))
        (0 : ℝ) 1 MeasureTheory.volume;
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ D : ℕ, B n ≤ D → D ≤ M n →
        ‖J n (Q n) (w n) - J n D (w n)‖ + ‖J n D (w n) - J n D (v n)‖ ≤ e * (n : ℝ) :=
  Conjectures.Goldbach.B22ExtendedExteriorReduction_aux.uniform_reduction
