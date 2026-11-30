import BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedPrep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Coarse-Step Plain-Linear Switched Non-Principal Remainder Soundness (`CoarseSwitchedRem.lean`)

Defines the `1 / 100_000`-unit coarse family prime windows (`coarseWinQ`, `coarseWinR`,
`coarseWinS`, `coarseWinWS`) and proves the pure-GRH non-principal (`χ ≠ 1`) remainder
soundness of `foldCoarseFamiliesCheckedDP`:
1. `indicator_natAbs_sub_eq_char_sum`: unconditional `ZMod d` character expansion for `d ∣ |N - m|`.
2. `window_char_l2_bound`: `L²` character average over `χ mod d` via `mixed_char_l2_bound`
   (`U_h = ∅`, `D_t = d.primeFactors`), `odd_prime_2g_spacing_bound`, `spacing_peak_identity_and_bound`,
   and `SciHi.checkSqrt_mem`.
3. `window_nonprincipal_bound`: per-window critical-line Mellin factorization, primitive-character
   reduction, `computeEnvAlpha1U_sound`, Cauchy-Schwarz, `single_spectral_integral_le`, and
   `evalCoarseSingleEnv_sound`.
4. `foldCoarseFamiliesCheckedDP_sound`: folds the per-window bounds across `c.families` and `wins`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical
open Complex MeasureTheory Set

/-! ## 1. Coarse Family Prime Windows & Auxiliary Helpers -/

noncomputable def coarseWinQ (N : ℕ) (w : CoarseWindowU) : Finset ℕ :=
  (Finset.Ioc (Nat.floor (Real.exp ((w.qLoU : ℝ) / 100000)))
              (Nat.floor (Real.exp ((w.qHiU : ℝ) / 100000)))).filter
    (fun p => p.Prime ∧ ¬ p ∣ N)

noncomputable def coarseWinR (N : ℕ) (w : CoarseWindowU) : Finset ℕ :=
  (Finset.Ioc (Nat.floor (Real.exp ((w.rLoU : ℝ) / 100000)))
              (Nat.floor (Real.exp ((w.rHiU : ℝ) / 100000)))).filter
    (fun p => p.Prime ∧ ¬ p ∣ N)

noncomputable def coarseWinS (N : ℕ) (w : CoarseWindowU) : Finset ℕ :=
  (Finset.Ioc (Nat.floor (Real.exp ((w.sLoU : ℝ) / 100000 - 1 / 100)))
              (Nat.floor (Real.exp ((w.sHiU : ℝ) / 100000 + 1 / 100)))).filter
    (fun p => p.Prime ∧ ¬ p ∣ N)

noncomputable def coarseWinWS (w : CoarseWindowU) (s : ℕ) : ℝ :=
  trapezoidWindow ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100) (Real.log (s : ℝ))

/-- Clean `harmonicsHiU` bound working for BOTH `bU ≤ aU` (empty set!) and `aU < bU` (`< 2^20 * aU`). -/
theorem sum_inv_primes_Ioc_le_harmonicsHiU_any
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {aU bU : ℕ} (ha60 : 6000000 ≤ aU) (hratio : bU < 2 ^ 20 * aU) :
    0 ≤ harmonicsHiU aU bU ∧
    (∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp ((aU : ℝ) / 100000)))
                       (Nat.floor (Real.exp ((bU : ℝ) / 100000)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤
      (harmonicsHiU aU bU : ℝ) / (SCALE : ℝ) := by
  by_cases hle : aU ≤ bU
  · have hbd := sum_inv_primes_Ioc_le_harmonicsHiU hGRH ha60 hle hratio.le
    exact ⟨nonneg_of_div_scale_nonneg ((Finset.sum_nonneg fun _ _ => by positivity).trans hbd), hbd⟩
  · have hlt : bU < aU := by omega
    have hfl : Nat.floor (Real.exp ((bU : ℝ) / 100000)) ≤ Nat.floor (Real.exp ((aU : ℝ) / 100000)) :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast hlt.le))
    have hhh : harmonicsHiU aU bU = 1 := by
      unfold harmonicsHiU logRatI
      simp [hlt]
    rw [Finset.Ioc_eq_empty (not_lt.mpr hfl), Finset.filter_empty, Finset.sum_empty, hhh]
    exact ⟨by decide, div_nonneg (by norm_num) SCALE_real_pos.le⟩

/-- Unconditional `ZMod d` Dirichlet character expansion for `d ∣ |N - m|`, valid for ALL `m : ℕ`
    (both `m ≤ N` and `m > N`, and both `Nat.Coprime m d` and `¬ Nat.Coprime m d`)! -/
theorem indicator_natAbs_sub_eq_char_sum {d N m : ℕ} [NeZero d] (hcopN : Nat.Coprime N d) :
    (if d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) then (1 : ℂ) else 0) =
      (1 / (Nat.totient d : ℂ)) *
        ((if Nat.Coprime m d then (1 : ℂ) else 0) +
         ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
           χ (N : ZMod d)⁻¹ * χ (m : ZMod d)) := by
  have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr (NeZero.pos d)
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  have hN_unit : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcopN
  by_cases hcopM : Nat.Coprime m d
  · have hm_unit : IsUnit (m : ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr hcopM
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hN_unit (m : ZMod d)
    have hsplit :
        (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ (m : ZMod d)) =
        1 + ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
              χ (N : ZMod d)⁻¹ * χ (m : ZMod d) := by
      have h1 : (1 : DirichletCharacter ℂ d) (N : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (m : ZMod d) = 1 := by
        obtain ⟨u, hu⟩ := hN_unit
        rw [← hu, ZMod.inv_coe_unit, MulChar.one_apply (Units.isUnit u⁻¹), MulChar.one_apply hm_unit, one_mul]
      have herase : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
          Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by
        ext χ; simp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d)), h1, herase]
    have hiff : d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) ↔ (N : ZMod d) = (m : ZMod d) := by
      rw [← Int.natCast_dvd]
      have hz := ZMod.intCast_eq_intCast_iff_dvd_sub (m : ℤ) (N : ℤ) d
      simpa [eq_comm] using hz.symm
    have hsum_eq : (1 : ℂ) + ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        χ (N : ZMod d)⁻¹ * χ (m : ZMod d) =
        if (N : ZMod d) = (m : ZMod d) then (Nat.totient d : ℂ) else 0 := by
      rw [← hsplit, horth]
    have h1_eq : (if Nat.Coprime m d then (1 : ℂ) else 0) = 1 := by split_ifs; rfl
    rw [h1_eq, hsum_eq]
    by_cases h2 : (N : ZMod d) = (m : ZMod d)
    · have h1 : d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) := hiff.mpr h2
      simp only [h1, h2, ↓reduceIte]
      field_simp [hphi_ne]
    · have h1 : ¬ d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) := fun h => h2 (hiff.mp h)
      simp only [h1, h2, ↓reduceIte, mul_zero]
  · have hndvd : ¬ d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) := by
      intro hd
      have hzd : (d : ℤ) ∣ (N : ℤ) - (m : ℤ) := Int.natCast_dvd.mpr hd
      set g := Nat.gcd m d
      have hg_m : (g : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m d)
      have hg_d : (g : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m d)
      have hg_sub : (g : ℤ) ∣ (N : ℤ) - (m : ℤ) := dvd_trans hg_d hzd
      have hg_N : (g : ℤ) ∣ (N : ℤ) := by
        have := dvd_add hg_sub hg_m; simpa using this
      have hg_N' : g ∣ N := Int.natCast_dvd_natCast.mp hg_N
      have hg_1 : g ∣ 1 := by
        have := Nat.dvd_gcd hg_N' (Nat.gcd_dvd_right m d)
        rwa [hcopN.gcd_eq_one] at this
      exact hcopM (Nat.eq_one_of_dvd_one hg_1)
    have hnu : ¬ IsUnit (m : ZMod d) := (ZMod.isUnit_iff_coprime m d).not.mpr hcopM
    have hsum0 : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        χ (N : ZMod d)⁻¹ * χ (m : ZMod d) = 0 := by
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [MulChar.map_nonunit χ hnu, mul_zero]
    simp [hndvd, hcopM, hsum0]

/-! ## 2. Mellin Kernel Evenness & `L¹` Moment Integrability -/

lemma norm_mellinLogSmoothLinear_even {Δ : ℝ} (t : ℝ) :
    ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ =
      ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
  have hconj : mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I) =
      starRingEnd ℂ (mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    unfold mellinLogSmoothLinear
    have hz : ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I) + 1 = starRingEnd ℂ (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) := by
      apply Complex.ext <;> simp
    rw [hz, map_div₀, map_sub, map_one, map_mul, map_pow, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  rw [hconj, Complex.norm_conj]

lemma integrableOn_mellinLogSmoothLinear_Ioi {Δ : ℝ} (hΔ : 0 < Δ) :
    IntegrableOn (fun t : ℝ => ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
      (Set.Ioi (0 : ℝ)) volume :=
  (verticalIntegrable_mellinLogSmoothLinear_half hΔ).norm.integrableOn

lemma integrableOn_log_mul_mellinLogSmoothLinear_Ioi {Δ : ℝ} (hΔ : 0 < Δ) :
    IntegrableOn (fun t : ℝ => Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
      (Set.Ioi (0 : ℝ)) volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hx; by_cases h1 : x ≤ 1; exact Or.inl ⟨hx, h1⟩; exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hx, _⟩ | hx); exact hx; linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcont_m : ContinuousOn (fun t : ℝ => Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
        (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun t ht => ?_
        have := ht.1; linarith
      · refine Continuous.continuousOn ?_
        unfold mellinLogSmoothLinear
        have hlin : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I) + 1) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
        exact (((Complex.continuous_exp.comp (hlin.mul continuous_const)).sub continuous_const).div
          (continuous_const.mul (hlin.pow 2)) fun t => mul_ne_zero (Complex.ofReal_ne_zero.mpr hΔ.ne')
            (pow_ne_zero 2 fun h0 => by
              have hre := congrArg Complex.re h0; simp at hre; norm_num at hre)).norm
    exact (hcont_m.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hmeas : AEStronglyMeasurable
        (fun t : ℝ => Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun t ht => ?_
        have := Set.mem_Ioi.mp ht; linarith
      · refine Continuous.continuousOn ?_
        unfold mellinLogSmoothLinear
        have hlin : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I) + 1) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
        exact (((Complex.continuous_exp.comp (hlin.mul continuous_const)).sub continuous_const).div
          (continuous_const.mul (hlin.pow 2)) fun t => mul_ne_zero (Complex.ofReal_ne_zero.mpr hΔ.ne')
            (pow_ne_zero 2 fun h0 => by
              have hre := congrArg Complex.re h0; simp at hre; norm_num at hre)).norm
    have hdom_int : IntegrableOn (fun t : ℝ => (12 * Real.exp (3 * Δ / 2) / Δ) * t ^ (-(3 / 2 : ℝ)))
        (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul _
    refine hdom_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
    have ht_pos : (0 : ℝ) < t := by linarith
    have hlog_nn : 0 ≤ Real.log (4 + t) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (norm_nonneg _))]
    have hmb := ((norm_mellinLogSmoothLinear_crit_bounds hΔ t).2 ht_pos.ne').2
    -- `Real.log (4 + t) ≤ 2 * √(4 + t) ≤ 6 * √t`
    have hlog_sq : Real.log (4 + t) ≤ 6 * Real.sqrt t := by
      have h1 : Real.log (4 + t) = 2 * Real.log (Real.sqrt (4 + t)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      have h2 : Real.log (Real.sqrt (4 + t)) ≤ Real.sqrt (4 + t) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      have h3 : Real.sqrt (4 + t) ≤ Real.sqrt (9 * t) := Real.sqrt_le_sqrt (by linarith)
      have h4 : Real.sqrt (9 * t) = 3 * Real.sqrt t := by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hpow_id : Real.sqrt t / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, show t ^ (2 : ℕ) = t ^ (2 : ℝ) by norm_num, ← Real.rpow_sub ht_pos]
      norm_num
    calc Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
        ≤ (6 * Real.sqrt t) * (Real.exp (3 * Δ / 2) * (2 / (Δ * t ^ 2))) :=
          mul_le_mul hlog_sq hmb (norm_nonneg _) (by positivity)
      _ = (12 * Real.exp (3 * Δ / 2) / Δ) * (Real.sqrt t / t ^ 2) := by ring
      _ = (12 * Real.exp (3 * Δ / 2) / Δ) * t ^ (-(3 / 2 : ℝ)) := by rw [hpow_id]

private lemma totient_prod_primes_c (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime) :
    (Nat.totient (∏ ℓ ∈ U, ℓ) : ℝ) = ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_pr : p.Prime := hU p (Finset.mem_insert_self p s)
    have hs_pr : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => hU ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime p (∏ ℓ ∈ s, ℓ) :=
      Nat.Coprime.prod_right fun ℓ hℓ =>
        (Nat.coprime_primes hp_pr (hs_pr ℓ hℓ)).mpr (fun heq => hp (heq ▸ hℓ))
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hp_pr,
      Nat.cast_mul, ih hs_pr, Finset.prod_insert hp, Nat.cast_sub hp_pr.one_le, Nat.cast_one]

private lemma continuous_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## 3. `L²` Character Mean Bound via `mixed_char_l2_bound` & `odd_prime_2g_spacing_bound` -/

/-- Exact `L²` Dirichlet character mean bound over `χ mod d` (squarefree odd `d ≥ 1`) for a prime
    window `P ⊆ (exp(loU/10^5), exp(hiU/10^5)]`, matching `foldCoarseFamiliesCheckedDP`'s
    `SciHi.checkSqrt` verification of `(f0, fh)`. -/
theorem window_char_l2_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {P : Finset ℕ} {loU hiU d : ℕ} [NeZero d]
    (hlo60 : 6000000 ≤ loU) (hratio : hiU < 2 ^ 20 * loU) (hhi65 : hiU ≤ 6553600000)
    (hd_odd : Odd d) (hd_sqf : Squarefree d)
    (hP_sub : ∀ p ∈ P, p.Prime ∧ Real.exp ((loU : ℝ) / 100000) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((hiU : ℝ) / 100000))
    {f0 fh : SciHi}
    (h0_chk : SciHi.checkSqrt (SciHi.normPos (harmonicsHiU loU hiU) (-10)) f0 = true)
    (hh_chk : SciHi.checkSqrt (((SciHi.normPos (harmonicsHiU loU hiU) (-10)).mul
      (expSciHiRat (hiU : ℤ) 100000)).divPosLo (2 * SCALE)) fh = true)
    (t : ℝ) :
    0 ≤ f0.mant ∧ 0 ≤ fh.mant ∧ 0 ≤ f0.val ∧ 0 ≤ fh.val ∧
    Real.sqrt ((1 / (Nat.totient d : ℝ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        ‖∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) ≤
      f0.val + fh.val / Real.sqrt (d : ℝ) := by
  have hS := SCALE_real_pos
  have hd_pos : 0 < d := NeZero.pos d
  have hharm := sum_inv_primes_Ioc_le_harmonicsHiU_any hGRH hlo60 hratio
  set M_diag : ℝ := (harmonicsHiU loU hiU : ℝ) / (SCALE : ℝ)
  set P₂ : ℝ := Real.exp ((hiU : ℝ) / 100000)
  set M_off : ℝ := M_diag * P₂ / 2
  have hMd_nn : 0 ≤ M_diag := div_nonneg (by exact_mod_cast hharm.1) hS.le
  have hP2_pos : 0 < P₂ := Real.exp_pos _
  have hMo_nn : 0 ≤ M_off := by positivity
  -- Verify `SciHi.MemUpper` for `M_diag` and `M_off` and extract `(f0, fh)` bounds via `SciHi.checkSqrt_mem`!
  have hpow10 : (10 : ℝ) ^ (-10 : ℤ) = (SCALE : ℝ)⁻¹ := by unfold SCALE; norm_num
  have hMd_mem : SciHi.MemUpper M_diag (SciHi.normPos (harmonicsHiU loU hiU) (-10)) :=
    SciHi.normPos_mem hMd_nn (harmonicsHiU loU hiU) (-10) (by dsimp [M_diag]; rw [hpow10, ← div_eq_mul_inv])
  have hP2_mem : SciHi.MemUpper P₂ (expSciHiRat (hiU : ℤ) 100000) := by
    have h := expSciHiRat_mem (num := (hiU : ℤ)) (den := 100000) (by decide)
      (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast (by omega : hiU ≤ 65536 * 100000))
    simpa [P₂] using h
  have hprod_mem : SciHi.MemUpper (M_diag * P₂)
      ((SciHi.normPos (harmonicsHiU loU hiU) (-10)).mul (expSciHiRat (hiU : ℤ) 100000)) :=
    SciHi.mul_mem hMd_nn hP2_pos.le hMd_mem hP2_mem
  have hMo_mem : SciHi.MemUpper M_off
      (((SciHi.normPos (harmonicsHiU loU hiU) (-10)).mul (expSciHiRat (hiU : ℤ) 100000)).divPosLo (2 * SCALE)) := by
    have h2S_pos : (0 : ℤ) < 2 * SCALE := by unfold SCALE; decide
    have h2_eq : ((2 * SCALE : ℤ) : ℝ) / (SCALE : ℝ) = 2 := by push_cast; field_simp [hS.ne']
    have h := SciHi.divPosLo_mem (mul_nonneg hMd_nn hP2_pos.le) h2S_pos (by rw [h2_eq]) hprod_mem
    simpa [M_off] using h
  have hf0_mem := SciHi.checkSqrt_mem hMd_nn hMd_mem h0_chk
  have hfh_mem := SciHi.checkSqrt_mem hMo_nn hMo_mem hh_chk
  have hf0_val_nn : 0 ≤ f0.val := (Real.sqrt_nonneg _).trans hf0_mem.2
  have hfh_val_nn : 0 ≤ fh.val := (Real.sqrt_nonneg _).trans hfh_mem.2
  refine ⟨hf0_mem.1, hfh_mem.1, hf0_val_nn, hfh_val_nn, ?_⟩
  -- Filter `P' = P.filter (fun p => ¬ p ∣ d)` (terms with `p ∣ d` vanish identically!)
  set P' := P.filter (fun p => ¬ p ∣ d)
  have hP'_sub_Ioc : P' ⊆ (Finset.Ioc (Nat.floor (Real.exp ((loU : ℝ) / 100000)))
      (Nat.floor (Real.exp ((hiU : ℝ) / 100000)))).filter Nat.Prime := fun p hp => by
    have hpP := (Finset.mem_filter.mp hp).1
    obtain ⟨hpr, hlo_p, hhi_p⟩ := hP_sub p hpP
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
    · exact Nat.floor_lt (Real.exp_pos _).le |>.mpr hlo_p
    · exact Nat.le_floor hhi_p
  have hP'_pos : ∀ p ∈ P', 0 < p := fun p hp => (hP_sub p (Finset.mem_filter.mp hp).1).1.pos
  have hP'_odd : ∀ p ∈ P', Odd p := fun p hp => by
    have h1 := hP_sub p (Finset.mem_filter.mp hp).1
    have hp_gt2 : 2 < p := by
      have h2 : (2 : ℝ) < Real.exp ((loU : ℝ) / 100000) := by
        have h60 : (60 : ℝ) ≤ (loU : ℝ) / 100000 := by
          have : (6000000 : ℝ) ≤ (loU : ℝ) := by exact_mod_cast hlo60
          linarith
        calc (2 : ℝ) < 60 + 1 := by norm_num
          _ ≤ Real.exp 60 := Real.add_one_le_exp 60
          _ ≤ Real.exp ((loU : ℝ) / 100000) := Real.exp_le_exp.mpr h60
      exact_mod_cast h2.trans h1.2.1
    exact h1.1.odd_of_ne_two (by omega)
  have hP'_le : ∀ p ∈ P', (p : ℝ) ≤ P₂ := fun p hp => (hP_sub p (Finset.mem_filter.mp hp).1).2.2
  have hDt_pr : ∀ ℓ ∈ d.primeFactors, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hDt3 : ∀ ℓ ∈ d.primeFactors, 3 ≤ ℓ := fun ℓ hℓ => by
    have hpr := Nat.prime_of_mem_primeFactors hℓ
    have hdvd := Nat.dvd_of_mem_primeFactors hℓ
    have hne2 : ℓ ≠ 2 := fun h2 => by
      subst h2; exact (Nat.not_even_iff_odd.mpr hd_odd) (even_iff_two_dvd.mpr hdvd)
    have := hpr.two_le; omega
  have hprod_Dt : ∏ ℓ ∈ d.primeFactors, ℓ = d := Nat.prod_primeFactors_of_squarefree hd_sqf
  have hP'_cop : ∀ p ∈ P', Nat.Coprime p ((∏ ℓ ∈ (∅ : Finset ℕ), ℓ) * (∏ ℓ ∈ d.primeFactors, ℓ)) := fun p hp => by
    rw [Finset.prod_empty, one_mul, hprod_Dt]
    exact (hP_sub p (Finset.mem_filter.mp hp).1).1.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2
  have hdiag : ∑ p ∈ P', (1 : ℝ) ^ 2 / (p : ℝ) ≤ M_diag := by
    simp only [one_pow]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hP'_sub_Ioc fun _ _ _ => by positivity).trans hharm.2
  have hoff : ∀ G ∈ (∅ : Finset ℕ).powerset,
      ∑ p ∈ P', ∑ q ∈ P'.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ d.primeFactors, ℓ)) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          (1 : ℝ) * 1 / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        M_off / ((∏ ℓ ∈ G, (ℓ : ℝ)) * (∏ ℓ ∈ d.primeFactors, (ℓ : ℝ))) := by
    intro G hG
    have hG_eq : G = ∅ := Finset.mem_powerset.mp hG |> Finset.subset_empty.mp
    subst hG_eq
    simp only [Finset.prod_empty, one_mul]
    rw [hprod_Dt]
    have hcast_prod : (∏ ℓ ∈ d.primeFactors, (ℓ : ℝ)) = (d : ℝ) := by
      rw [← Nat.cast_prod, hprod_Dt]
    rw [hcast_prod]
    have hsp := odd_prime_2g_spacing_bound P' (P₂ := P₂) (g := d) hd_pos hd_odd
      hP'_odd hP'_pos hP'_le (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    have hsp' :
        ∑ p ∈ P', ∑ q ∈ P'.filter (fun q => q ≠ p ∧ d ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            (1 : ℝ) / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
          (1 / (d : ℝ)) * (2 * ∑ p ∈ P', (Real.sqrt (P₂ / (p : ℝ)) - 1)) := by
      simpa only [one_mul] using hsp
    refine hsp'.trans ?_
    rw [one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
    have hsum_pk : 2 * ∑ p ∈ P', (Real.sqrt (P₂ / (p : ℝ)) - 1) ≤ M_off := by
      have hle_sum : ∑ p ∈ P', (Real.sqrt (P₂ / (p : ℝ)) - 1) ≤ (P₂ / 4) * ∑ p ∈ P', (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP'_pos p hp)
        have hpk := spacing_peak_identity_and_bound hp_pos (hP'_le p hp)
        rw [hpk.1]
        calc (P₂ / (p : ℝ)) * (Real.exp ((Real.log (p : ℝ) - Real.log P₂) / 2) - Real.exp (Real.log (p : ℝ) - Real.log P₂))
            ≤ (P₂ / (p : ℝ)) * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hpk.2 (div_nonneg hP2_pos.le hp_pos.le)
          _ = (P₂ / 4) * (1 / (p : ℝ)) := by ring
      have hsum_inv : ∑ p ∈ P', (1 : ℝ) / (p : ℝ) ≤ M_diag := by simpa using hdiag
      calc 2 * ∑ p ∈ P', (Real.sqrt (P₂ / (p : ℝ)) - 1)
          ≤ 2 * ((P₂ / 4) * ∑ p ∈ P', (1 : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_left hle_sum (by norm_num)
        _ ≤ 2 * ((P₂ / 4) * M_diag) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_inv (by positivity)) (by norm_num)
        _ = M_off := by dsimp [M_off]; ring
    exact hsum_pk
  -- Invoke `mixed_char_l2_bound (prim := false) (U_h := ∅) (D_t := d.primeFactors)`!
  have hmix := (mixed_char_l2_bound false ∅ d.primeFactors
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    hDt_pr hDt3 (Finset.disjoint_empty_left _)
    P' hP'_pos hP'_cop (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    M_diag M_off hMd_nn hMo_nn hdiag hoff t).2
  have htot_d : (Nat.totient d : ℝ) = ∏ ℓ ∈ d.primeFactors, ((ℓ : ℝ) - 1) := by
    have := totient_prod_primes_c d.primeFactors hDt_pr
    rwa [hprod_Dt] at this
  have hsum_P_eq : ∀ χ : DirichletCharacter ℂ d,
      (∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) =
      primeCharSum P' (fun _ => 1) χ t := fun χ => by
    unfold primeCharSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hdvd : p ∣ d
    · have hnu : ¬ IsUnit (p : ZMod d) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have h1 := Nat.dvd_gcd (dvd_refl p) hdvd
        rw [hcop.gcd_eq_one] at h1
        exact (hP_sub p hp).1.ne_one (Nat.eq_one_of_dvd_one h1)
      simp [hdvd, MulChar.map_nonunit χ hnu]
    · simp [hdvd]
  have hprim1 : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    Nat.eq_one_of_dvd_one (1 : DirichletCharacter ℂ 1).conductor_dvd_level
  have h1_mem : (1 : DirichletCharacter ℂ 1) ∈
      (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim1⟩
  have hchar_eq_1 : ∀ χ : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
      primeCharSum P' (fun _ => 1) (coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ) t =
      primeCharSum P' (fun _ => 1) χ t := fun χ => by
    unfold primeCharSum
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : Nat.Coprime p 1 := Nat.coprime_one_right _
    have hpd1 : Nat.Coprime p (1 * ∏ ℓ ∈ d.primeFactors, ℓ) := by
      simpa only [Finset.prod_empty] using hP'_cop p hp
    have hev := coprimeDirichletCharMul_eval_nat (1 : DirichletCharacter ℂ 1) χ hpd1
    have h1ev : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p 1).mpr hp1)]
    rw [hev, h1ev, one_mul]
  have havg_le_mix :
      (1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
      (1 / ((∏ ℓ ∈ (∅ : Finset ℕ), ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ d.primeFactors, ((ℓ : ℝ) - 1)))) *
        ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ (∅ : Finset ℕ), ℓ))).filter (·.IsPrimitive),
          ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
            ‖primeCharSum P' (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := by
    have hsub_all :
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
        ∑ χ : DirichletCharacter ℂ d, ‖primeCharSum P' (fun _ => 1) χ t‖ ^ 2 := by
      simp_rw [hsum_P_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hinner_ge :
        ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
          ‖primeCharSum P' (fun _ => 1) χ_t t‖ ^ 2 ≤
        ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
          ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
            ‖primeCharSum P' (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := by
      have hsing := Finset.single_le_sum
        (f := fun ψ_h : DirichletCharacter ℂ 1 =>
          ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
            ‖primeCharSum P' (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) h1_mem
      simpa only [hchar_eq_1] using hsing
    have hcast_sum :
        (∑ χ : DirichletCharacter ℂ d, ‖primeCharSum P' (fun _ => 1) χ t‖ ^ 2) =
        (∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ), ‖primeCharSum P' (fun _ => 1) χ_t t‖ ^ 2) := by
      revert hprod_Dt
      generalize ∏ ℓ ∈ d.primeFactors, ℓ = d'
      intro heq; subst heq; rfl
    simp only [Finset.prod_empty, one_mul]
    rw [← htot_d]
    exact mul_le_mul_of_nonneg_left (hsub_all.trans (hcast_sum.le.trans hinner_ge)) (by positivity)
  have heffD : effDiagFactor false ∅ = 1 := by simp [effDiagFactor]
  have heffS : effSpaceFactor false ∅ = 1 := by simp [effSpaceFactor]
  calc Real.sqrt ((1 / (Nat.totient d : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2)
      ≤ Real.sqrt (effDiagFactor false ∅) * Real.sqrt M_diag +
        Real.sqrt (effSpaceFactor false ∅ / ((∏ ℓ ∈ d.primeFactors, ℓ : ℕ) : ℝ)) * Real.sqrt M_off :=
        (Real.sqrt_le_sqrt havg_le_mix).trans hmix
    _ = Real.sqrt M_diag + Real.sqrt M_off / Real.sqrt (d : ℝ) := by
        rw [heffD, heffS, hprod_Dt, Real.sqrt_one, one_mul, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_mul_eq_div]
    _ ≤ f0.val + fh.val / Real.sqrt (d : ℝ) :=
        add_le_add hf0_mem.2 (div_le_div_of_nonneg_right hfh_mem.2 (Real.sqrt_nonneg _))

/-! ## 4. Per-Window Non-Principal Bound & `foldCoarseFamiliesCheckedDP_sound` -/

/-- The non-principal (`χ ≠ 1`) trilinear sum for a single window `w` and switched sieve `S_sw`. -/
noncomputable def coarseWinNonPrincipalSum (N : ℕ) (w : CoarseWindowU) (S_sw : FinDivSieve N) : ℂ :=
  ∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
      χ (N : ZMod d)⁻¹ *
        ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
          ((coarseWinWS w s : ℝ) : ℂ) * χ ((q * r * s : ℕ) : ZMod d) *
            logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))

/-- Exact reduction of the `S`-sum in `coarseWinS N w` to `trapezoidPrimeSum` at `χ.primitiveCharacter`. -/
lemma coarseWinS_sum_eq_trapezoidPrimeSum
    {N d : ℕ} [NeZero d] {w : CoarseWindowU}
    (hS_cop : ∀ s ∈ coarseWinS N w, Nat.Coprime s d)
    (χ : DirichletCharacter ℂ d) (t : ℝ) :
    (∑ s ∈ coarseWinS N w,
        ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) =
      trapezoidPrimeSum ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100)
        N χ.primitiveCharacter t := by
  unfold trapezoidPrimeSum
  set a : ℝ := (w.sLoU : ℝ) / 100000
  set b : ℝ := (w.sHiU : ℝ) / 100000
  set M := Nat.floor (Real.exp (b + 1 / 100))
  have hsub : coarseWinS N w ⊆ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N) := fun p hp => by
    simp only [coarseWinS, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.2.1.two_le, hp.1.2⟩, hp.2⟩
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hcop := hS_cop s hs
    have hcond_dvd := χ.conductor_dvd_level
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos hcond_dvd (NeZero.pos d)).ne'⟩
    have hprim_eq : χ (s : ZMod d) = χ.primitiveCharacter (s : ZMod χ.conductor) := by
      have hu : IsUnit (s : ZMod d) := (ZMod.isUnit_iff_coprime s d).mpr hcop
      obtain ⟨v, hv⟩ := hu
      conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
      rw [← hv, DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter hcond_dvd v,
        hv, ZMod.cast_natCast hcond_dvd]
    rw [hprim_eq]; rfl
  · intro p hp hnot
    have hpI := Finset.mem_filter.mp hp
    have hp_le_lo : p ≤ Nat.floor (Real.exp (a - 1 / 100)) := by
      by_contra hgt
      push Not at hgt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, (Finset.mem_Icc.mp hpI.1).2⟩, hpI.2⟩)
    have hlog_le : Real.log (p : ℝ) ≤ a - 1 / 100 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpI.2.1.pos
      exact (Real.log_le_iff_le_exp hp_pos).mpr ((Nat.cast_le.mpr hp_le_lo).trans (Nat.floor_le (Real.exp_pos _).le))
    rw [trapezoidWindow_eq_zero_of_le hlog_le, Complex.ofReal_zero, zero_mul, zero_mul]

private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun t => ∑ i ∈ s, f i t) volume :=
      integrable_finset_sum_c s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hpt : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hpt, integral_add hfa hfs, Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

set_option maxHeartbeats 800000 in
/-- Per-window pure-GRH non-principal remainder bound! -/
theorem window_nonprincipal_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {gs : CoarseSharedGrids} (hGrids : checkCoarseSharedGrids gs = true)
    {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hEnvSz : envTab.size = envs.length) (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {N cellB : ℕ} (hN_pos : 0 < N) (hlogN : Real.log (N : ℝ) ≤ (cellB : ℝ))
    {S_sw : FinDivSieve N} (hS_sqf : S_sw.sqfreeSupp)
    {m0S l0S mHS lHS m1S l1S : SciHi}
    (hm0 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d|) m0S)
    (hl0 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| * Real.log (d : ℝ)) l0S)
    (hmH : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ)) mHS)
    (hlH : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)) lHS)
    (hm1 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ)) m1S)
    (hl1 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)) l1S)
    {w : CoarseWindowU} {f : CoarseFamilyWitness} {intSci : SciHi}
    (hqLo : 6000000 ≤ w.qLoU) (hqRat : w.qHiU < 2 ^ 20 * w.qLoU) (hq65 : w.qHiU ≤ 6553600000)
    (hrLo : 6000000 ≤ w.rLoU) (hrRat : w.rHiU < 2 ^ 20 * w.rLoU) (hr65 : w.rHiU ≤ 6553600000)
    (hsLo : 30100000 ≤ w.sLoU) (hsRat : w.sHiU + 1000 ≤ 2 ^ 20 * (w.sLoU - 1000))
    (hS_cop : ∀ d ∈ S_sw.supp, ∀ s ∈ coarseWinS N w, Nat.Coprime s d)
    (hq0_chk : SciHi.checkSqrt (SciHi.normPos (harmonicsHiU w.qLoU w.qHiU) (-10)) f.q0 = true)
    (hqh_chk : SciHi.checkSqrt (((SciHi.normPos (harmonicsHiU w.qLoU w.qHiU) (-10)).mul
      (expSciHiRat (w.qHiU : ℤ) 100000)).divPosLo (2 * SCALE)) f.qh = true)
    (hr0_chk : SciHi.checkSqrt (SciHi.normPos (harmonicsHiU w.rLoU w.rHiU) (-10)) f.r0 = true)
    (hrh_chk : SciHi.checkSqrt (((SciHi.normPos (harmonicsHiU w.rLoU w.rHiU) (-10)).mul
      (expSciHiRat (w.rHiU : ℤ) 100000)).divPosLo (2 * SCALE)) f.rh = true)
    (heval : evalCoarseSingleEnv gs envTab cellB w.sLoU w.sHiU f.envIdx
      ((((f.q0.mul f.r0).mul m0S).add (((f.qh.mul f.r0).add (f.q0.mul f.rh)).mul mHS)).add ((f.qh.mul f.rh).mul m1S))
      ((((f.q0.mul f.r0).mul l0S).add (((f.qh.mul f.r0).add (f.q0.mul f.rh)).mul lHS)).add ((f.qh.mul f.rh).mul l1S))
      = some intSci) :
    0 ≤ intSci.mant ∧ ‖coarseWinNonPrincipalSum N w S_sw‖ ≤ Real.sqrt (N : ℝ) * intSci.val := by
  set Δ : ℝ := 1 / 1000
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Extract envelope entry `e` from `heval`
  have hex_e : ∃ e : CoarseEnvEntry, envTab.get f.envIdx = some e ∧
      e.cellB = cellB ∧ e.sLoU = w.sLoU ∧ e.sHiU = w.sHiU ∧
      (e.cSci, e.sSci, e.fSci) = computeEnvAlpha1U gs cellB w.sLoU w.sHiU ∧
      w.sLoU ≤ w.sHiU := by
    have hev' := heval
    unfold evalCoarseSingleEnv at hev'
    cases hget : envTab.get f.envIdx with
    | none => simp [hget, Bind.bind, Option.bind] at hev'
    | some e =>
      simp only [hget, Bind.bind, Option.bind] at hev'
      split_ifs at hev' with hbad1 _
      have hbad1' : e.cellB = cellB ∧ e.sLoU = w.sLoU ∧ e.sHiU = w.sHiU := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hbad1
        exact ⟨hbad1.1.1, hbad1.1.2, hbad1.2⟩
      obtain ⟨_, hle, hcomp⟩ := checkCoarseEnvList_mem_of_get hEnvSz hEnvs hget
      rw [hbad1'.2.1, hbad1'.2.2] at hle
      rw [hbad1'.1, hbad1'.2.1, hbad1'.2.2] at hcomp
      exact ⟨e, rfl, hbad1'.1, hbad1'.2.1, hbad1'.2.2, hcomp, hle⟩
  obtain ⟨e, hget_e, heB, heLo, heHi, heComp, hsLe⟩ := hex_e
  -- Extract `(q0, qh, r0, rh)` nonnegativity from `window_char_l2_bound` at `d = 1`!
  have hQ_sub : ∀ q ∈ coarseWinQ N w, q.Prime ∧ Real.exp ((w.qLoU : ℝ) / 100000) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp ((w.qHiU : ℝ) / 100000) := fun q hq => by
    simp only [coarseWinQ, Finset.mem_filter, Finset.mem_Ioc] at hq
    exact ⟨hq.2.1, (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hq.1.1),
      (Nat.cast_le.mpr hq.1.2).trans (Nat.floor_le (Real.exp_pos _).le)⟩
  have hR_sub : ∀ r ∈ coarseWinR N w, r.Prime ∧ Real.exp ((w.rLoU : ℝ) / 100000) < (r : ℝ) ∧
      (r : ℝ) ≤ Real.exp ((w.rHiU : ℝ) / 100000) := fun r hr => by
    simp only [coarseWinR, Finset.mem_filter, Finset.mem_Ioc] at hr
    exact ⟨hr.2.1, (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hr.1.1),
      (Nat.cast_le.mpr hr.1.2).trans (Nat.floor_le (Real.exp_pos _).le)⟩
  have hQ1 := window_char_l2_bound hGRH hqLo hqRat hq65 (d := 1) odd_one squarefree_one hQ_sub hq0_chk hqh_chk 0
  have hR1 := window_char_l2_bound hGRH hrLo hrRat hr65 (d := 1) odd_one squarefree_one hR_sub hr0_chk hrh_chk 0
  have hq0_nn : 0 ≤ f.q0.val := hQ1.2.2.1
  have hqh_nn : 0 ≤ f.qh.val := hQ1.2.2.2.1
  have hr0_nn : 0 ≤ f.r0.val := hR1.2.2.1
  have hrh_nn : 0 ≤ f.rh.val := hR1.2.2.2.1
  have hq0_mem : SciHi.MemUpper f.q0.val f.q0 := ⟨hQ1.1, le_rfl⟩
  have hqh_mem : SciHi.MemUpper f.qh.val f.qh := ⟨hQ1.2.1, le_rfl⟩
  have hr0_mem : SciHi.MemUpper f.r0.val f.r0 := ⟨hR1.1, le_rfl⟩
  have hrh_mem : SciHi.MemUpper f.rh.val f.rh := ⟨hR1.2.1, le_rfl⟩
  -- Nonnegativity of `e.cSci.val, e.sSci.val, e.fSci.val` via `computeEnvAlpha1U_sound` (or `heval`)
  have he_nn : 0 ≤ e.cSci.val ∧ 0 ≤ e.sSci.val ∧ 0 ≤ e.fSci.val := by
    have hev' := heval; unfold evalCoarseSingleEnv at hev'
    simp only [hget_e, Bind.bind, Option.bind] at hev'
    split_ifs at hev' with _ hbad2
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad2
    exact ⟨SciHi.val_nonneg_of_isWF hbad2.1.1, SciHi.val_nonneg_of_isWF hbad2.1.2, SciHi.val_nonneg_of_isWF hbad2.2⟩
  -- Step 1: Rewrite `coarseWinNonPrincipalSum` as `(1 / (2 * π)) * ∫ t : ℝ, F t`!
  let F : ℝ → ℂ := fun t =>
    (∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        χ (N : ZMod d)⁻¹ *
          (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
      mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  -- Helper: integrability of any single `(d, χ)` Mellin integrand!
  have hterm_int : ∀ (d : ℕ) (χ : DirichletCharacter ℂ d),
      Integrable (fun t : ℝ =>
        (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := fun d χ => by
    have hcont_pow : ∀ p : ℕ, 0 < p → Continuous (fun t : ℝ => (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) := fun p hp =>
      Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
        (Or.inl (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne')))
    have hcont_Q : Continuous (fun t : ℝ => ∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) :=
      continuous_finset_sum_c _ _ fun q hq => continuous_const.mul (hcont_pow q (hQ_sub q hq).1.pos)
    have hcont_R : Continuous (fun t : ℝ => ∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) :=
      continuous_finset_sum_c _ _ fun r hr => continuous_const.mul (hcont_pow r (hR_sub r hr).1.pos)
    have hcont_S : Continuous (fun t : ℝ => ∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) :=
      continuous_finset_sum_c _ _ fun s hs =>
        (continuous_const.mul continuous_const).mul (hcont_pow s (Finset.mem_filter.mp hs).2.1.pos)
    have hcont_N : Continuous (fun t : ℝ => (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
      Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        (Or.inl (Complex.ofReal_ne_zero.mpr hNR.ne'))
    have hcont_m : Continuous (fun t : ℝ => mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      unfold mellinLogSmoothLinear
      have hlin : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I) + 1) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
      exact ((Complex.continuous_exp.comp (hlin.mul continuous_const)).sub continuous_const).div
        (continuous_const.mul (hlin.pow 2)) fun t => mul_ne_zero (Complex.ofReal_ne_zero.mpr hΔ_pos.ne')
          (pow_ne_zero 2 fun h0 => by have hre := congrArg Complex.re h0; simp at hre; norm_num at hre)
    have hmeas : AEStronglyMeasurable (fun t : ℝ =>
        (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) volume :=
      ((((hcont_Q.mul hcont_R).mul hcont_S).mul hcont_m).mul hcont_N).aestronglyMeasurable
    set B : ℝ := ((coarseWinQ N w).card : ℝ) * ((coarseWinR N w).card : ℝ) * ((coarseWinS N w).card : ℝ) * Real.sqrt (N : ℝ)
    refine ((verticalIntegrable_mellinLogSmoothLinear_half hΔ_pos).norm.const_mul B).mono' hmeas ?_
    refine Filter.Eventually.of_forall fun t => ?_
    have hnorm_p : ∀ p : ℕ, 0 < p → ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ 1 := fun p hp => by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpR]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by norm_num)
    have hQ_bd : ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ ((coarseWinQ N w).card : ℝ) := by
      calc _ ≤ ∑ q ∈ coarseWinQ N w, ‖χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := norm_sum_le _ _
        _ ≤ ∑ _q ∈ coarseWinQ N w, (1 : ℝ) := Finset.sum_le_sum fun q hq => by
            rw [norm_mul]
            exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) (hnorm_p q (hQ_sub q hq).1.pos) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = _ := by simp
    have hR_bd : ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ ((coarseWinR N w).card : ℝ) := by
      calc _ ≤ ∑ r ∈ coarseWinR N w, ‖χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ coarseWinR N w, (1 : ℝ) := Finset.sum_le_sum fun r hr => by
            rw [norm_mul]
            exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) (hnorm_p r (hR_sub r hr).1.pos) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = _ := by simp
    have hS_bd : ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ ((coarseWinS N w).card : ℝ) := by
      calc _ ≤ ∑ s ∈ coarseWinS N w, ‖((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ coarseWinS N w, (1 : ℝ) := Finset.sum_le_sum fun s hs => by
            rw [norm_mul, norm_mul, Complex.norm_real]
            have hw1 : |coarseWinWS w s| ≤ 1 := by
              dsimp [coarseWinWS]; rw [abs_of_nonneg (trapezoidWindow_nonneg _ _ _ _ _)]; exact trapezoidWindow_le_one _ _ _ _ _
            have h12 : |coarseWinWS w s| * ‖χ (s : ZMod d)‖ ≤ 1 :=
              (mul_le_mul hw1 (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            exact (mul_le_mul h12 (hnorm_p s (Finset.mem_filter.mp hs).2.1.pos) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = _ := by simp
    have hN_bd : ‖(N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (N : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR, Real.sqrt_eq_rpow]
      congr 1; simp
    simp only [norm_mul, hN_bd]
    have h1 : ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
        ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
        ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        ((coarseWinQ N w).card : ℝ) * ((coarseWinR N w).card : ℝ) * ((coarseWinS N w).card : ℝ) :=
      mul_le_mul (mul_le_mul hQ_bd hR_bd (norm_nonneg _) (Nat.cast_nonneg _)) hS_bd (norm_nonneg _) (by positivity)
    calc _ = (‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
              ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
              ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖) *
              Real.sqrt (N : ℝ) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by ring
      _ ≤ (((coarseWinQ N w).card : ℝ) * ((coarseWinR N w).card : ℝ) * ((coarseWinS N w).card : ℝ)) *
            Real.sqrt (N : ℝ) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by gcongr
      _ = B * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := rfl
  have hF_int : Integrable F := by
    have hF_eq : F = fun t : ℝ =>
        ∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ *
              ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
               (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      ext t; dsimp [F]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [hF_eq]
    exact integrable_finset_sum_c _ _ fun d _ => (integrable_finset_sum_c _ _ fun χ _ => (hterm_int d χ).const_mul _).const_mul _
  have hrem_eq : coarseWinNonPrincipalSum N w S_sw = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, F t := by
    unfold coarseWinNonPrincipalSum
    have hfac : ∀ (d : ℕ) (χ : DirichletCharacter ℂ d),
        (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            ((coarseWinWS w s : ℝ) : ℂ) * χ ((q * r * s : ℕ) : ZMod d) *
              logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ,
            (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
            (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := fun d χ => by
      have h := trilinear_mellin_factorization_linear hΔ_pos χ
        (coarseWinQ N w) (coarseWinR N w) (coarseWinS N w)
        (fun q hq => (hQ_sub q hq).1.pos) (fun r hr => (hR_sub r hr).1.pos)
        (fun s hs => (Finset.mem_filter.mp hs).2.1.pos)
        (fun _ => 1) (fun _ => 1) (fun s => ((coarseWinWS w s : ℝ) : ℂ)) hNR
      have hlhs :
          (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            ((coarseWinWS w s : ℝ) : ℂ) * χ ((q * r * s : ℕ) : ZMod d) *
              logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))) =
          ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            1 * 1 * ((coarseWinWS w s : ℝ) : ℂ) * χ ((q : ZMod d) * (r : ZMod d) * (s : ZMod d)) *
              logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [one_mul, Nat.cast_mul]
      rw [hlhs, h]
      simp only [one_mul, Complex.ofReal_natCast]
    have hΔ_eq : (1 / 1000 : ℝ) = Δ := rfl
    simp_rw [hΔ_eq, hfac]
    have hpull :
        (∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ * ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ,
                (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
                (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, F t := by
      have hint_d : ∀ d ∈ S_sw.supp,
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ * ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ,
                (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
                (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) =
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ,
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                χ (N : ZMod d)⁻¹ *
                  ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                   (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                   (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                   mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
                   (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := fun d _ => by
        let g : DirichletCharacter ℂ d → ℝ → ℂ := fun χ t =>
          χ (N : ZMod d)⁻¹ *
            ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
             (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
             (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
             mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
             (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
        have hgs := integral_finset_sum_c (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)) g
          (fun χ _ => (hterm_int d χ).const_mul _)
        rw [hgs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        dsimp [g]; rw [integral_const_mul]; ring
      rw [Finset.sum_congr rfl fun d hd => by rw [hint_d d hd]]
      let gd : ℕ → ℝ → ℂ := fun d t =>
        (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ *
              ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
               (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
      have hpull2 :
          (∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ,
                ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  χ (N : ZMod d)⁻¹ *
                    ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                     (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                     (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                     mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
                     (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)))) =
          (1 / (2 * (Real.pi : ℂ))) * ∑ d ∈ S_sw.supp, ∫ t : ℝ, gd d t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp [gd]; rw [integral_const_mul]; ring
      rw [hpull2, ← integral_finset_sum_c S_sw.supp gd
        (fun d _ => (integrable_finset_sum_c _ _ fun χ _ => (hterm_int d χ).const_mul _).const_mul _)]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp [F, gd]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => by ring
    exact hpull
  -- Step 2: Pointwise bound on `‖F t‖ / √N` via `computeEnvAlpha1U_sound` + Cauchy-Schwarz + `window_char_l2_bound`!
  let wD : ℕ → ℝ := fun d =>
    |S_sw.wt d| * ((f.q0.val * f.r0.val) +
      (f.qh.val * f.r0.val + f.q0.val * f.rh.val) / Real.sqrt (d : ℝ) +
      (f.qh.val * f.rh.val) / (d : ℝ))
  have hwD_nn : ∀ d ∈ S_sw.supp, 0 ≤ wD d := fun d _ => by dsimp [wD]; positivity
  have hlogD_nn : ∀ d ∈ S_sw.supp, 0 ≤ Real.log (d : ℝ) := fun d hd =>
    Real.log_nonneg (by exact_mod_cast S_sw.hpos d hd)
  have hF_pt : ∀ t : ℝ, ‖F t‖ / Real.sqrt (N : ℝ) ≤
      ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ *
        ∑ d ∈ S_sw.supp, wD d * (e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|)) := by
    intro t
    have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
    have hN_norm : ‖(N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (N : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR, Real.sqrt_eq_rpow]; congr 1; simp
    dsimp [F]
    rw [norm_mul, norm_mul, hN_norm, mul_div_cancel_right₀ _ hsqN_pos.ne', mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    have hd_pos : 0 < d := S_sw.hpos d hd
    have : NeZero d := ⟨hd_pos.ne'⟩
    have hd_odd : Odd d := S_sw.hodd d hd
    have hd_sqf : Squarefree d := hS_sqf d hd
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
    rw [norm_mul, norm_mul, Complex.norm_real, norm_div, norm_one, Complex.norm_natCast]
    have hsum_chi :
        ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (N : ZMod d)⁻¹ *
            (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ≤
        (e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
      have hχ_ne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      have hcond_pos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hd_pos
      have : NeZero χ.conductor := ⟨hcond_pos.ne'⟩
      have hprim_ne1 : χ.primitiveCharacter ≠ 1 := by
        intro h1
        have hcond1 : χ.conductor = 1 := by
          have := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
          rwa [χ.primitiveCharacter_isPrimitive] at this
        exact hχ_ne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hcond1)
      have hS_eq := coarseWinS_sum_eq_trapezoidPrimeSum (hS_cop d hd) χ t
      have henv := (computeEnvAlpha1U_sound hGRH hGrids hsLo hsLe hsRat hN_pos hlogN
        χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hprim_ne1 t).2.2.2.2.2.2
      have hlog_cond : Real.log (χ.conductor : ℝ) ≤ Real.log (d : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hcond_pos) (Nat.cast_le.mpr (Nat.le_of_dvd hd_pos χ.conductor_dvd_level))
      have hS_env : ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) *
            (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
          e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|) := by
        rw [hS_eq]
        have hce : (computeEnvAlpha1U gs cellB w.sLoU w.sHiU).1 = e.cSci := by rw [← heComp]
        have hse : (computeEnvAlpha1U gs cellB w.sLoU w.sHiU).2.1 = e.sSci := by rw [← heComp]
        have hfe : (computeEnvAlpha1U gs cellB w.sLoU w.sHiU).2.2 = e.fSci := by rw [← heComp]
        rw [hce, hse, hfe] at henv
        have hsm := mul_le_mul_of_nonneg_left hlog_cond he_nn.2.1
        linarith only [henv, hsm]
      simp only [norm_mul]
      have h1 : ‖χ (N : ZMod d)⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hqr_nn : 0 ≤ ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
          ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := by positivity
      calc ‖χ (N : ZMod d)⁻¹‖ *
            ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖
          ≤ 1 * ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            (e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|)) := by
              have hleft : ‖χ (N : ZMod d)⁻¹‖ *
                  ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
                  ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
                  1 * ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
                  ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := by gcongr
              exact mul_le_mul hleft hS_env (norm_nonneg _) (by positivity)
        _ = (e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|)) *
            (‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
             ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖) := by ring
    -- Cauchy-Schwarz over `χ ≠ 1 mod d` + `window_char_l2_bound`!
    have hcs :
        (1 / (Nat.totient d : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        (f.q0.val + f.qh.val / Real.sqrt (d : ℝ)) * (f.r0.val + f.rh.val / Real.sqrt (d : ℝ)) := by
      have hcs0 := Real.sum_mul_le_sqrt_mul_sqrt
        (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1))
        (fun χ => ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖)
        (fun χ => ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖)
      have hQ_l2 := (window_char_l2_bound hGRH hqLo hqRat hq65 (d := d) hd_odd hd_sqf hQ_sub hq0_chk hqh_chk t).2.2.2.2
      have hR_l2 := (window_char_l2_bound hGRH hrLo hrRat hr65 (d := d) hd_odd hd_sqf hR_sub hr0_chk hrh_chk t).2.2.2.2
      have hphi_sq : (1 / (Nat.totient d : ℝ)) = Real.sqrt (1 / (Nat.totient d : ℝ)) * Real.sqrt (1 / (Nat.totient d : ℝ)) :=
        (Real.mul_self_sqrt (by positivity)).symm
      calc (1 / (Nat.totient d : ℝ)) * _
          ≤ (1 / (Nat.totient d : ℝ)) *
              (Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) *
               Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs0 (by positivity)
        _ = Real.sqrt ((1 / (Nat.totient d : ℝ)) *
                ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) *
            Real.sqrt ((1 / (Nat.totient d : ℝ)) *
                ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
            conv_lhs => rw [hphi_sq]
            ring
        _ ≤ (f.q0.val + f.qh.val / Real.sqrt (d : ℝ)) * (f.r0.val + f.rh.val / Real.sqrt (d : ℝ)) :=
            mul_le_mul hQ_l2 hR_l2 (Real.sqrt_nonneg _) (by positivity)
    have hprod_eq : |S_sw.wt d| * ((f.q0.val + f.qh.val / Real.sqrt (d : ℝ)) * (f.r0.val + f.rh.val / Real.sqrt (d : ℝ))) = wD d := by
      dsimp [wD]
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
      have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
      have h1 : (f.q0.val + f.qh.val / Real.sqrt (d : ℝ)) * (f.r0.val + f.rh.val / Real.sqrt (d : ℝ)) =
          f.q0.val * f.r0.val + (f.qh.val * f.r0.val + f.q0.val * f.rh.val) / Real.sqrt (d : ℝ) +
          (f.qh.val * f.rh.val) / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
        field_simp [hsq_pos.ne']; ring
      rw [h1, hsq]
    have henv_nn : 0 ≤ e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|) := by
      have := hlogD_nn d hd
      have : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      have := he_nn.1; have := he_nn.2.1; have := he_nn.2.2
      positivity
    calc |S_sw.wt d| * (1 / (Nat.totient d : ℝ)) * _
        ≤ |S_sw.wt d| * (1 / (Nat.totient d : ℝ)) *
            ((e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|)) *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
                ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖) :=
          mul_le_mul_of_nonneg_left hsum_chi (by positivity)
      _ = |S_sw.wt d| * ((1 / (Nat.totient d : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
              ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
              ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖) *
            (e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|)) := by ring
      _ ≤ |S_sw.wt d| * ((f.q0.val + f.qh.val / Real.sqrt (d : ℝ)) * (f.r0.val + f.rh.val / Real.sqrt (d : ℝ))) *
            (e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)) henv_nn
      _ = wD d * (e.cSci.val + e.sSci.val * Real.log (d : ℝ) + e.fSci.val * Real.log (4 + |t|)) := by rw [hprod_eq]
  -- Step 3: Apply `single_spectral_integral_le` + `evalCoarseSingleEnv_sound`!
  set m0R : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d|
  set l0R : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| * Real.log (d : ℝ)
  set mHR : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ)
  set lHR : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)
  set m1R : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ)
  set l1R : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)
  have hm0_nn : 0 ≤ m0R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hl0_nn : 0 ≤ l0R := Finset.sum_nonneg fun d hd => mul_nonneg (abs_nonneg _) (hlogD_nn d hd)
  have hmH_nn : 0 ≤ mHR := Finset.sum_nonneg fun _ _ => by positivity
  have hlH_nn : 0 ≤ lHR := Finset.sum_nonneg fun d hd => mul_nonneg (by positivity) (hlogD_nn d hd)
  have hm1_nn : 0 ≤ m1R := Finset.sum_nonneg fun _ _ => by positivity
  have hl1_nn : 0 ≤ l1R := Finset.sum_nonneg fun d hd => mul_nonneg (by positivity) (hlogD_nn d hd)
  set massR : ℝ := (f.q0.val * f.r0.val) * m0R + (f.qh.val * f.r0.val + f.q0.val * f.rh.val) * mHR + (f.qh.val * f.rh.val) * m1R
  set logMR : ℝ := (f.q0.val * f.r0.val) * l0R + (f.qh.val * f.r0.val + f.q0.val * f.rh.val) * lHR + (f.qh.val * f.rh.val) * l1R
  have hmass_eq : ∑ d ∈ S_sw.supp, wD d = massR := by
    dsimp [wD, massR, m0R, mHR, m1R]
    have hrew : ∀ d ∈ S_sw.supp,
        |S_sw.wt d| * (f.q0.val * f.r0.val + (f.qh.val * f.r0.val + f.q0.val * f.rh.val) / Real.sqrt (d : ℝ) +
          f.qh.val * f.rh.val / (d : ℝ)) =
        (f.q0.val * f.r0.val) * |S_sw.wt d| +
        (f.qh.val * f.r0.val + f.q0.val * f.rh.val) * (|S_sw.wt d| / Real.sqrt (d : ℝ)) +
        (f.qh.val * f.rh.val) * (|S_sw.wt d| / (d : ℝ)) := fun d _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hlogM_eq : ∑ d ∈ S_sw.supp, wD d * Real.log (d : ℝ) = logMR := by
    dsimp [wD, logMR, l0R, lHR, l1R]
    have hrew : ∀ d ∈ S_sw.supp,
        |S_sw.wt d| * (f.q0.val * f.r0.val + (f.qh.val * f.r0.val + f.q0.val * f.rh.val) / Real.sqrt (d : ℝ) +
          f.qh.val * f.rh.val / (d : ℝ)) * Real.log (d : ℝ) =
        (f.q0.val * f.r0.val) * (|S_sw.wt d| * Real.log (d : ℝ)) +
        (f.qh.val * f.r0.val + f.q0.val * f.rh.val) * (|S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)) +
        (f.qh.val * f.rh.val) * (|S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)) := fun d _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  set ksc : ℝ := Real.exp (3 * Δ / 2)
  set km0 : ℝ := (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / ksc
  set km1 : ℝ := (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / ksc
  have hspec := single_spectral_integral_le S_sw.supp wD (fun d => Real.log (d : ℝ)) hwD_nn hlogD_nn
    (K := fun t => ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
    (fun _ => norm_nonneg _) norm_mellinLogSmoothLinear_even
    (integrableOn_mellinLogSmoothLinear_Ioi hΔ_pos)
    (integrableOn_log_mul_mellinLogSmoothLinear_Ioi hΔ_pos)
    (m0 := km0) (m1 := km1) (scale := ksc)
    (by dsimp [km0]; rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'])
    (by dsimp [km1]; rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'])
    he_nn.1 he_nn.2.1 he_nn.2.2 hmass_eq.le hlogM_eq.le
    (G := fun t => ‖F t‖ / Real.sqrt (N : ℝ)) (hF_int.norm.div_const _) hF_pt
  have hdiag_mem := SciHi.mul_mem hq0_nn hr0_nn hq0_mem hr0_mem
  have hmix_mem := SciHi.add_mem (mul_nonneg hqh_nn hr0_nn) (mul_nonneg hq0_nn hrh_nn)
    (SciHi.mul_mem hqh_nn hr0_nn hqh_mem hr0_mem) (SciHi.mul_mem hq0_nn hrh_nn hq0_mem hrh_mem)
  have hoff_mem := SciHi.mul_mem hqh_nn hrh_nn hqh_mem hrh_mem
  have hmass_mem : SciHi.MemUpper massR
      ((((f.q0.mul f.r0).mul m0S).add (((f.qh.mul f.r0).add (f.q0.mul f.rh)).mul mHS)).add ((f.qh.mul f.rh).mul m1S)) :=
    SciHi.add_mem (by positivity) (by positivity)
      (SciHi.add_mem (by positivity) (by positivity)
        (SciHi.mul_mem (by positivity) hm0_nn hdiag_mem hm0)
        (SciHi.mul_mem (by positivity) hmH_nn hmix_mem hmH))
      (SciHi.mul_mem (by positivity) hm1_nn hoff_mem hm1)
  have hlogM_mem : SciHi.MemUpper logMR
      ((((f.q0.mul f.r0).mul l0S).add (((f.qh.mul f.r0).add (f.q0.mul f.rh)).mul lHS)).add ((f.qh.mul f.rh).mul l1S)) :=
    SciHi.add_mem (by positivity) (by positivity)
      (SciHi.add_mem (by positivity) (by positivity)
        (SciHi.mul_mem (by positivity) hl0_nn hdiag_mem hl0)
        (SciHi.mul_mem (by positivity) hlH_nn hmix_mem hlH))
      (SciHi.mul_mem (by positivity) hl1_nn hoff_mem hl1)
  have hint_mem := evalCoarseSingleEnv_sound hGrids heval he_nn.1 he_nn.2.1 he_nn.2.2
    (by positivity) (by positivity)
    (fun e' hget' => by
      have : e' = e := Option.some.inj (hget'.symm.trans hget_e)
      subst this; exact ⟨le_rfl, le_rfl, le_rfl⟩)
    hmass_mem hlogM_mem
  refine ⟨hint_mem.1, ?_⟩
  rw [hrem_eq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
  have hnorm_int : ‖∫ t : ℝ, F t‖ ≤ Real.sqrt (N : ℝ) * ∫ t : ℝ, ‖F t‖ / Real.sqrt (N : ℝ) := by
    rw [integral_div, mul_div_cancel₀ _ hsqN_pos.ne']
    exact norm_integral_le_integral_norm F
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, F t‖
      ≤ (1 / (2 * Real.pi)) * (Real.sqrt (N : ℝ) * ∫ t : ℝ, ‖F t‖ / Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = Real.sqrt (N : ℝ) * ((1 / (2 * Real.pi)) * ∫ t : ℝ, ‖F t‖ / Real.sqrt (N : ℝ)) := by ring
    _ ≤ Real.sqrt (N : ℝ) * singleEnvReal km0 km1 ksc e.cSci.val e.sSci.val e.fSci.val massR logMR :=
        mul_le_mul_of_nonneg_left hspec hsqN_pos.le
    _ ≤ Real.sqrt (N : ℝ) * intSci.val := mul_le_mul_of_nonneg_left hint_mem.2 hsqN_pos.le

/-- Inductive soundness of `foldCoarseFamiliesCheckedDP` across all family windows! -/
theorem foldCoarseFamiliesCheckedDP_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {gs : CoarseSharedGrids} (hGrids : checkCoarseSharedGrids gs = true)
    {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hEnvSz : envTab.size = envs.length) (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {c : CoarseCellCertDP} {N : ℕ} (hN_pos : 0 < N) (hlogN : Real.log (N : ℝ) ≤ (c.b : ℝ))
    {S_sw : FinDivSieve N} (hS_sqf : S_sw.sqfreeSupp)
    (hm0 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d|) c.m0.1)
    (hl0 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| * Real.log (d : ℝ)) c.m0.2)
    (hmH : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ)) c.mHalf.1)
    (hlH : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)) c.mHalf.2)
    (hm1 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ)) c.m1.1)
    (hl1 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)) c.m1.2)
    (fs : List CoarseFamilyWitness) (ws : List CoarseWindowU)
    (hws_ok : ∀ w ∈ ws,
      0 < w.facDen ∧
      6000000 ≤ w.qLoU ∧ w.qHiU < 2 ^ 20 * w.qLoU ∧ w.qHiU ≤ 6553600000 ∧
      6000000 ≤ w.rLoU ∧ w.rHiU < 2 ^ 20 * w.rLoU ∧ w.rHiU ≤ 6553600000 ∧
      30100000 ≤ w.sLoU ∧ w.sHiU + 1000 ≤ 2 ^ 20 * (w.sLoU - 1000) ∧
      ∀ d ∈ S_sw.supp, ∀ s ∈ coarseWinS N w, Nat.Coprime s d)
    (acc : SciHi) (accR : ℝ) (hacc0 : 0 ≤ accR) (hacc : SciHi.MemUpper accR acc)
    {outSci : SciHi}
    (hfold : foldCoarseFamiliesCheckedDP gs envTab c fs ws acc = some outSci) :
    SciHi.MemUpper
      (accR + (ws.map fun w => (1 / (w.facDen : ℝ)) * (‖coarseWinNonPrincipalSum N w S_sw‖ / Real.sqrt (N : ℝ))).sum)
      outSci := by
  induction fs generalizing ws acc accR with
  | nil =>
    cases ws with
    | nil =>
      simp only [foldCoarseFamiliesCheckedDP, Option.some.injEq] at hfold
      subst hfold; simpa using hacc
    | cons _ _ => simp [foldCoarseFamiliesCheckedDP] at hfold
  | cons f fRest ih =>
    cases ws with
    | nil => simp [foldCoarseFamiliesCheckedDP] at hfold
    | cons w wRest =>
      unfold foldCoarseFamiliesCheckedDP at hfold
      dsimp only at hfold
      split_ifs at hfold with hfac hchk
      have hfac_eq : f.facDen = w.facDen := by simpa [bne_iff_ne] using hfac
      have hchk_all :
          SciHi.checkSqrt (SciHi.normPos (harmonicsHiU w.qLoU w.qHiU) (-10)) f.q0 = true ∧
          SciHi.checkSqrt (((SciHi.normPos (harmonicsHiU w.qLoU w.qHiU) (-10)).mul
            (expSciHiRat (w.qHiU : ℤ) 100000)).divPosLo (2 * SCALE)) f.qh = true ∧
          SciHi.checkSqrt (SciHi.normPos (harmonicsHiU w.rLoU w.rHiU) (-10)) f.r0 = true ∧
          SciHi.checkSqrt (((SciHi.normPos (harmonicsHiU w.rLoU w.rHiU) (-10)).mul
            (expSciHiRat (w.rHiU : ℤ) 100000)).divPosLo (2 * SCALE)) f.rh = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hchk
        exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2, hchk.2⟩
      cases hev : evalCoarseSingleEnv gs envTab c.b w.sLoU w.sHiU f.envIdx
          ((((f.q0.mul f.r0).mul c.m0.1).add (((f.qh.mul f.r0).add (f.q0.mul f.rh)).mul c.mHalf.1)).add ((f.qh.mul f.rh).mul c.m1.1))
          ((((f.q0.mul f.r0).mul c.m0.2).add (((f.qh.mul f.r0).add (f.q0.mul f.rh)).mul c.mHalf.2)).add ((f.qh.mul f.rh).mul c.m1.2)) with
      | none => simp [hev] at hfold
      | some intSci =>
        simp only [hev] at hfold
        obtain ⟨hfd_pos, hqLo, hqRat, hq65, hrLo, hrRat, hr65, hsLo, hsRat, hScop⟩ := hws_ok w (List.mem_cons_self ..)
        obtain ⟨hint_nn, hwin_bd⟩ := window_nonprincipal_bound hGRH hGrids hEnvSz hEnvs hN_pos hlogN hS_sqf
          hm0 hl0 hmH hlH hm1 hl1 hqLo hqRat hq65 hrLo hrRat hr65 hsLo hsRat hScop
          hchk_all.1 hchk_all.2.1 hchk_all.2.2.1 hchk_all.2.2.2 hev
        have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
        have hterm_le : ‖coarseWinNonPrincipalSum N w S_sw‖ / Real.sqrt (N : ℝ) ≤ intSci.val :=
          (div_le_iff₀ hsqN_pos).mpr (by linarith only [hwin_bd])
        have hint_mem : SciHi.MemUpper (‖coarseWinNonPrincipalSum N w S_sw‖ / Real.sqrt (N : ℝ)) intSci :=
          ⟨hint_nn, hterm_le⟩
        have hfac_mem : SciHi.MemUpper (1 / (w.facDen : ℝ)) (SciHi.ofScaled12 (GridI.ofRatParts 1 f.facDen).hi) := by
          rw [hfac_eq]
          have h1 := (GridI.ofRatParts_mem 1 hfd_pos).2
          have h1' : (1 : ℝ) / (w.facDen : ℝ) ≤ ((GridI.ofRatParts 1 w.facDen).hi : ℝ) / (SCALE : ℝ) := by simpa using h1
          exact SciHi.ofScaled12_mem (by positivity) h1'
        have hprod_mem := SciHi.mul_mem (by positivity) (by positivity) hfac_mem hint_mem
        have hadd_mem := SciHi.add_mem hacc0 (by positivity) hacc hprod_mem
        have hstep := ih wRest (fun w' hw' => hws_ok w' (List.mem_cons_of_mem w hw'))
          (acc.add ((SciHi.ofScaled12 (GridI.ofRatParts 1 f.facDen).hi).mul intSci))
          (accR + (1 / (w.facDen : ℝ)) * (‖coarseWinNonPrincipalSum N w S_sw‖ / Real.sqrt (N : ℝ)))
          (by positivity) hadd_mem hfold
        simpa only [List.map_cons, List.sum_cons, add_assoc] using hstep

end BuchstabSwitchingK2.FiniteSlabs
