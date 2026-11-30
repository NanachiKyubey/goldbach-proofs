import BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedPrincipal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Coarse-Step Plain-Linear Switched Soundness (`CoarseSwitchedSoundness.lean`)

Assembles `CoarseHeadSoundness.coarse_sieve_switched_of_snap`, `CoarseSwitchedPrep.computeVolumeRatioHi_sound`,
`CoarseSwitchedMass.coarse_windows_cover_switchedTripleSum`,
`CoarseSwitchedMass.coarseWindowTotalWeight_le_principal_add_nonprincipal`,
`CoarseSwitchedPrincipal.computeCoarseSmoothedMass_sound`, and
`CoarseSwitchedRem.foldCoarseFamiliesCheckedDP_sound` into the master pure-GRH theorem
`coarseSwitchedHiDP_sound`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

/-- Exact integer-scaled switched cost `(mainHi + remHi + swEndHi : ℤ)` computed by `checkCoarseCellDP`. -/
def coarseSwitchedHiDP (gs : CoarseSharedGrids) (envTab : CoarseEnvTab)
    (c : CoarseCellCertDP) : Option Int := do
  let pmHi := ceilDiv (c.volumeRatioHi * (SCALE + c.sieveGapHi)) SCALE
  let mainHi := ceilDiv (c.smoothedMassHi * pmHi) SCALE
  let wins := buildCoarseFamilyWindows c.b c.step c.zBin c.yBin
  let combSci ← foldCoarseFamiliesCheckedDP gs envTab c c.families wins SciHi.zero
  let remHi ← (c.swNormSci.mul combSci).toScaleHi
  some (mainHi + remHi + c.swEndHi)

/-- Elementary monotone decay `log x / √x ≤ a * exp (-a / 2)` for `2 ≤ a ≤ log x`. -/
private lemma log_div_sqrt_le_of_ge_two {a x : ℝ} (ha : 2 ≤ a) (hx_pos : 0 < x)
    (hx : a ≤ Real.log x) :
    Real.log x / Real.sqrt x ≤ a * Real.exp (-a / 2) := by
  set t : ℝ := Real.log x
  have hsq_eq : Real.sqrt x = Real.exp (t / 2) := by
    rw [Real.exp_half, Real.exp_log hx_pos]
  rw [hsq_eq]
  have hlin : t ≤ a * (1 + (t - a) / 2) := by nlinarith
  have hexp : 1 + (t - a) / 2 ≤ Real.exp ((t - a) / 2) := by
    linarith [Real.add_one_le_exp ((t - a) / 2)]
  have h1 : t ≤ a * Real.exp ((t - a) / 2) :=
    hlin.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hdiv := div_le_div_of_nonneg_right h1 (Real.exp_pos (t / 2)).le
  have hrew : a * Real.exp ((t - a) / 2) / Real.exp (t / 2) = a * Real.exp (-a / 2) := by
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2; ring
  rwa [hrew] at hdiv

/-- **Master Coarse Plain-Linear Switched Soundness Theorem (`coarseSwitchedHiDP_sound`)**:
    For every self-verified `CoarseCellCertDP` cell `c` and every even `N` with `c.a ≤ Real.log N ≤ c.b`,
    `switchedTripleSum .linear N Z Y ≤ ((swHi : ℝ) / SCALE) * (modeVolumeX .linear N * sieveVolume N Z)`. -/
theorem coarseSwitchedHiDP_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hEnvSz : envTab.size = envs.length)
    (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {c : CoarseCellCertDP}
    (hGridMax : ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hok : checkCoarseCellDP gs trajs envTab c = true)
    (hRight : c.b ≤ 57600)
    (hZ300 : 300 ≤ c.zBin * c.step)
    {swHi : ℤ} (hsw : coarseSwitchedHiDP gs envTab c = some swHi)
    {N : ℕ} (heven : Even N)
    (hlo : (c.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (c.b : ℝ)) :
    let Z := Real.exp ((c.zBin * c.step : ℕ) : ℝ)
    let Y := Real.exp ((c.yBin * c.step : ℕ) : ℝ)
    switchedTripleSum .linear N Z Y ≤
      ((swHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
  intro Z Y
  have hS := SCALE_real_pos
  have hS_posZ : (0 : ℤ) < SCALE := SCALE_pos
  have hGrids' := hGrids
  unfold checkCoarseSharedGrids at hGrids'
  simp only [Bool.and_eq_true] at hGrids'
  have hprimes : checkOddPrimes2980 gs.primes2980 = true := hGrids'.1.1.1.1.1.1.1.1
  have hall_grids : ∀ gr ∈ gs.grids, checkSingleCoarseGrid gs.primes2980 gr = true :=
    List.all_eq_true.mp hGrids'.2
  obtain ⟨u⟩ := unpack_checkCoarseCellDP hok
  set wins := buildCoarseFamilyWindows c.b c.step c.zBin c.yBin
  set pmHi : ℤ := ceilDiv (c.volumeRatioHi * (SCALE + c.sieveGapHi)) SCALE
  set mainHi : ℤ := ceilDiv (c.smoothedMassHi * pmHi) SCALE
  have hsw_eq : swHi = mainHi + u.remHi + c.swEndHi := by
    unfold coarseSwitchedHiDP at hsw
    simp only [u.hfold, u.hrem_to, Bind.bind, Option.bind, Option.some.injEq] at hsw
    exact hsw.symm
  have hfg_find : gs.grids.find? (fun g => g.step == c.step) = some u.g := u.hfg
  have hfgDp_find : gs.grids.find? (fun g => g.step == c.dpStep) = some u.gDp := u.hfgDp
  have hftr_find : trajs.find? (fun t => t.dpStep == c.dpStep) = some u.traj := u.hftr
  have hg_mem : u.g ∈ gs.grids := List.mem_of_find?_eq_some hfg_find
  have hgDp_mem : u.gDp ∈ gs.grids := List.mem_of_find?_eq_some hfgDp_find
  have hgDp_valid : checkSingleCoarseGrid gs.primes2980 u.gDp = true := hall_grids u.gDp hgDp_mem
  have hg_step : u.g.step = c.step := by simpa using List.find?_some hfg_find
  have hgDp_step : u.gDp.step = c.dpStep := by simpa using List.find?_some hfgDp_find
  have htr_step : u.traj.dpStep = c.dpStep := by simpa using List.find?_some hftr_find
  have htr_valid := hTrajs u.traj (List.mem_of_find?_eq_some hftr_find)
  rcases htr_valid with ⟨gDp', hfgDp', htr_gap, htr_cnt⟩
  rw [htr_step, u.hfgDp, Option.some.injEq] at hfgDp'
  subst hfgDp'
  have hdpEq : c.dpStep = u.dpRatio * c.step := by
    rcases u.hdpRatio_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hstep_ge2 : 2 ≤ c.step := by rcases u.hstep_valid with h | h | h | h | h <;> omega
  have hdpStep_ge2 : 2 ≤ c.dpStep := by rcases u.hdpRatio_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  set zDp := c.zBin / u.dpRatio
  set cutDp := c.cutoff / u.dpRatio
  set swDp := c.swCap / u.dpRatio
  have hzDp_mul : zDp * u.dpRatio = c.zBin := by
    rcases u.hdpRatio_cases with ⟨h1, _⟩ | ⟨h1, _⟩
    · dsimp [zDp]; rw [h1]; omega
    · dsimp [zDp]; rw [h1]; have := u.hz_mod4; omega
  have hcutDp_mul : cutDp * u.dpRatio = c.cutoff := by
    rcases u.hdpRatio_cases with ⟨h1, _⟩ | ⟨h1, _⟩
    · dsimp [cutDp]; rw [h1]; omega
    · dsimp [cutDp]; rw [h1]; have := u.hcut_mod4; omega
  have hz_eq : zDp * c.dpStep = c.zBin * c.step := by rw [hdpEq, ← Nat.mul_assoc, hzDp_mul]
  have hcut_eq : cutDp * c.dpStep = c.cutoff * c.step := by rw [hdpEq, ← Nat.mul_assoc, hcutDp_mul]
  have h2_zDp : 2 * (zDp / 2) = zDp := by have := u.hzDp_even; omega
  have h2_cutDp : 2 * (cutDp / 2) = cutDp := by have := u.hcutDp_even; omega
  have hzIdx_le_c : zDp / 2 ≤ u.traj.cMaxIdx :=
    (Nat.div_le_div_right (Nat.div_le_div_right u.hz_cut)).trans u.hcutIdx_le
  obtain ⟨stGZ, hstGZ_get, hstGZ_run⟩ := htr_gap (zDp / 2) hzIdx_le_c
  rw [u.hgz, Option.some.injEq] at hstGZ_get; subst hstGZ_get; rw [h2_zDp] at hstGZ_run
  obtain ⟨stCZ, hstCZ_get, hstCZ_run⟩ := htr_cnt (zDp / 2) u.hzIdx_le
  rw [u.hcz, Option.some.injEq] at hstCZ_get; subst hstCZ_get; rw [h2_zDp] at hstCZ_run
  obtain ⟨stGC, hstGC_get, hstGC_run⟩ := htr_gap (cutDp / 2) u.hcutIdx_le
  rw [u.hgc, Option.some.injEq] at hstGC_get; subst hstGC_get; rw [h2_cutDp] at hstGC_run
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; rw [Nat.cast_zero, Real.log_zero] at hlo
    have ha_pos : (0 : ℝ) < (c.a : ℝ) := by exact_mod_cast (by have := u.ha3684; omega : 0 < c.a)
    linarith only [hlo, ha_pos]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast (by have := u.ha3684; omega : 0 < c.a)) hlo
  have hV_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hX_pos : 0 < modeVolumeX .linear (N : ℝ) := modeVolumeX_pos .linear hNR
  have hXV_pos : 0 < modeVolumeX .linear (N : ℝ) * sieveVolume N Z := mul_pos hX_pos hV_pos
  -- Geometric bin bounds for `zDp`, `cutDp`, `swDp`
  have hzDp_ge1 : 1 ≤ zDp := by
    have := u.hz4
    rcases u.hdpRatio_cases with ⟨hr1, _⟩ | ⟨hr2, _⟩ <;> [rw [show zDp = c.zBin / 1 by simp [zDp, hr1]]; rw [show zDp = c.zBin / 2 by simp [zDp, hr2]]] <;> omega
  have hz_le_cutDp : zDp ≤ cutDp := Nat.div_le_div_right u.hz_cut
  have hcutDp_ge1 : 1 ≤ cutDp := hzDp_ge1.trans hz_le_cutDp
  have hcap_57600 : 5 * (c.ordCap * c.step) ≤ 3 * 57600 := by
    have hc := u.hcap_bound; have hb := u.hab; rw [Nat.mul_assoc] at hc; omega
  have hcut_le_ord : cutDp * c.dpStep ≤ c.ordCap * c.step := by
    rw [hcut_eq]
    have h1 : c.cutoff * c.step ≤ c.yBin * c.step := by have := u.hcut_lt_y; omega
    have h2 : c.yBin * c.step ≤ c.ordCap * c.step := Nat.mul_le_mul_right c.step u.hy_ord
    omega
  have hcut_le_gDp : cutDp ≤ u.gDp.maxBin := by
    have hm := hGridMax u.gDp hgDp_mem (Or.inr hgDp_step)
    have hc := u.hcap_bound; have hb := u.hab; rw [Nat.mul_assoc] at hc
    rw [hgDp_step, Nat.mul_assoc] at hm
    have hmul : cutDp * c.dpStep ≤ u.gDp.maxBin * c.dpStep := by omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hcut60 : cutDp * c.dpStep ≤ 60000 := by omega
  have hz_le_gDp : zDp ≤ u.gDp.maxBin := hz_le_cutDp.trans hcut_le_gDp
  have hz60 : zDp * c.dpStep ≤ 60000 := by
    have : zDp * c.dpStep ≤ cutDp * c.dpStep := Nat.mul_le_mul_right c.dpStep hz_le_cutDp
    omega
  -- 1. Lower bound on `sieveVolume N Z` from `u.hvol_eq`
  have hvol_le : (c.volumeLo : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z := by
    have hlow := coarse_sieve_lower_of_snap hGRH hprimes hgDp_valid heven
      hzDp_ge1 hz_le_gDp (hgDp_step ▸ hz60) u.hlow_ge_z (by have := u.hlow_lt_sz; omega)
      hstGZ_run u.hvolZ_pos hstCZ_run
    have hZ_eq : Real.exp ((zDp * u.gDp.step : ℕ) : ℝ) = Z := by rw [hgDp_step, hz_eq]
    rw [hZ_eq] at hlow
    exact u.hvol_eq ▸ hlow.1
  -- 2. Switched upper sieve `S_sw` at `(cutDp, swDp)` via `coarse_sieve_switched_of_snap`
  have hmaxLog_le : swDp * u.gDp.step + u.gDp.head.thetaCap ≤ 65536 := by
    have h1 : swDp * u.dpRatio ≤ c.ordCap := by
      have hsw_le := u.hsw_le_ord
      rcases u.hdpRatio_cases with ⟨hr1, _⟩ | ⟨hr2, _⟩
      · dsimp [swDp]; rw [hr1]; omega
      · dsimp [swDp]; rw [hr2]; omega
    have h2 : swDp * c.dpStep ≤ c.ordCap * c.step := by
      rw [hdpEq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right c.step h1
    have hc := u.hcap_bound; have hb := u.hab; rw [Nat.mul_assoc] at hc
    rw [hgDp_step]; omega
  have hsw_snap := coarse_sieve_switched_of_snap hGRH hprimes hgDp_valid heven
    hcutDp_ge1 hcut_le_gDp (hgDp_step ▸ hcut60) (by have := u.hsw_lt_sz; omega)
    hstGC_run u.hvolCut_pos hmaxLog_le
  set Zc := Real.exp ((c.cutoff * c.step : ℕ) : ℝ)
  have hZc_eq : Real.exp ((cutDp * u.gDp.step : ℕ) : ℝ) = Zc := by rw [hgDp_step, hcut_eq]
  rw [hZc_eq] at hsw_snap
  obtain ⟨_, hsg_nn_raw, S_sw, hS_pr, hS_sqf, _, _, hS_ev, _, hm0_raw, hl0_raw, hmH_raw, hlH_raw, hm1_raw, hl1_raw, hS_mainQ_raw⟩ := hsw_snap
  have hsg_nn : 0 ≤ c.sieveGapHi := u.hsg_eq ▸ hsg_nn_raw
  have hm0 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d|) c.m0.1 := by
    rw [u.hm0_eq]; simpa only [hgDp_step] using hm0_raw
  have hl0 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| * Real.log (d : ℝ)) c.m0.2 := by
    rw [u.hm0_eq]; simpa only [hgDp_step] using hl0_raw
  have hmH : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ)) c.mHalf.1 := by
    rw [u.hmHalf_eq]; simpa only [hgDp_step] using hmH_raw
  have hlH : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)) c.mHalf.2 := by
    rw [u.hmHalf_eq]; simpa only [hgDp_step] using hlH_raw
  have hm1 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ)) c.m1.1 := by
    rw [u.hm1_eq]; simpa only [hgDp_step] using hm1_raw
  have hl1 : SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)) c.m1.2 := by
    rw [u.hm1_eq]; simpa only [hgDp_step] using hl1_raw
  have hS_mainQ : ∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ N → Z < (q : ℝ) →
      0 ≤ S_sw.mainNotDvd q ∧
      S_sw.mainNotDvd q ≤
        sieveVolume N Zc * (if (q : ℝ) ≤ Zc then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) *
          (1 + (c.sieveGapHi : ℝ) / (SCALE : ℝ)) := by
    intro q hqp hq3 hqnd hqZ
    have hstep_le_z : u.gDp.step ≤ c.zBin * c.step := by
      rw [hgDp_step, hdpEq]
      have hz4 := u.hz4
      rcases u.hdpRatio_cases with ⟨hr1, _⟩ | ⟨hr2, _⟩
      · rw [hr1]; exact Nat.mul_le_mul_right c.step (by omega)
      · rw [hr2]; exact Nat.mul_le_mul_right c.step (by omega)
    have hq_gt : Real.exp ((u.gDp.step : ℕ) : ℝ) < (q : ℝ) :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by exact_mod_cast hstep_le_z)) hqZ
    rw [u.hsg_eq]; exact hS_mainQ_raw q hqp hq3 hqnd hq_gt
  -- 3. Volume ratio bound `sieveVolume N Zc * (1 + sieveGapHi / SCALE) ≤ (pmHi / SCALE) * sieveVolume N Z`
  have hvr_bd : sieveVolume N Zc / sieveVolume N Z ≤ (c.volumeRatioHi : ℝ) / (SCALE : ℝ) := by
    have h := computeVolumeRatioHi_sound hGRH hprimes hgDp_valid heven hN_pos hhi (by omega)
      (by rw [hgDp_step, hz_eq]; omega) hz_le_cutDp hcut_le_gDp (hgDp_step ▸ hcut60) (hgDp_step ▸ u.hvr_eq)
    have hZ_eq : Real.exp ((zDp * u.gDp.step : ℕ) : ℝ) = Z := by rw [hgDp_step, hz_eq]
    rw [hZ_eq, hZc_eq] at h
    exact h
  have hvr_nn : (0 : ℝ) ≤ (c.volumeRatioHi : ℝ) / (SCALE : ℝ) :=
    (div_nonneg (sieveVolume_pos_of_even heven Zc).le hV_pos.le).trans hvr_bd
  have hMsw_le_pm :
      sieveVolume N Zc * (1 + (c.sieveGapHi : ℝ) / (SCALE : ℝ)) ≤
        ((pmHi : ℝ) / (SCALE : ℝ)) * sieveVolume N Z := by
    have hVc_le : sieveVolume N Zc ≤ ((c.volumeRatioHi : ℝ) / (SCALE : ℝ)) * sieveVolume N Z :=
      (div_le_iff₀ hV_pos).mp hvr_bd
    have hsg_fac_nn : 0 ≤ 1 + (c.sieveGapHi : ℝ) / (SCALE : ℝ) :=
      add_nonneg zero_le_one (div_nonneg (by exact_mod_cast hsg_nn) hS.le)
    have h1 : sieveVolume N Zc * (1 + (c.sieveGapHi : ℝ) / (SCALE : ℝ)) ≤
        (((c.volumeRatioHi : ℝ) / (SCALE : ℝ)) * (1 + (c.sieveGapHi : ℝ) / (SCALE : ℝ))) * sieveVolume N Z :=
      (mul_le_mul_of_nonneg_right hVc_le hsg_fac_nn).trans_eq (by ring)
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (c.volumeRatioHi * (SCALE + c.sieveGapHi)) hS_posZ) hS.le
    have hrew : ((c.volumeRatioHi : ℝ) / (SCALE : ℝ)) * (1 + (c.sieveGapHi : ℝ) / (SCALE : ℝ)) =
        ((c.volumeRatioHi * (SCALE + c.sieveGapHi) : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by
      push_cast; field_simp [hS.ne']
    exact h1.trans (mul_le_mul_of_nonneg_right (hrew.le.trans hcd) hV_pos.le)
  -- 4. Window geometry & coprimality
  have hsLe : ∀ w ∈ wins, w.sLoU ≤ w.sHiU :=
    foldCoarseFamiliesCheckedDP_sLoU_le_sHiU hEnvSz hEnvs u.hfold
  have hy_le_b : c.yBin * c.step ≤ c.b := by
    have h1 : c.yBin * c.step ≤ c.ordCap * c.step := Nat.mul_le_mul_right c.step u.hy_ord
    have hc := u.hcap_bound; have hb := u.hab; rw [Nat.mul_assoc] at hc; omega
  have hw_props := buildCoarseFamilyWindows_props (N := N) hstep_ge2 hZ300 u.hzy4 hy_le_b hRight u.hcut_lt_y hS_pr hsLe
  -- 5. Cover + algebraic split into principal & non-principal
  have hcut_le_a : c.cutoff * c.step ≤ c.a := by
    have hc := u.hcap_bound; rw [Nat.mul_assoc] at hc
    rw [← hcut_eq]; omega
  have hcov := coarse_windows_cover_switchedTripleSum u hN_pos hlo hhi hvol_le hS_ev hcut_le_a (by have := u.hab; omega)
  have hsplit := coarseWindowTotalWeight_le_principal_add_nonprincipal (N := N) (wins := wins) (S_sw := S_sw)
    (fun w hw => (hw_props.2 w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  -- 6. Principal bound via `computeCoarseSmoothedMass_sound` + `pmHi` + `ceilDiv`
  have hprin_raw := computeCoarseSmoothedMass_sound hGRH hGrids hg_mem
    hg_step (hGridMax u.g hg_mem (Or.inl hg_step)) hstep_ge2 u.ha3684 (by have := u.hab; omega) hRight u.hz4 u.hz_mod4 u.hy_mod4 u.hcut_mod4
    u.hzy4 u.hy_ord (by have hc := u.hcap_bound; omega) hZ300 u.hcut_lt_y heven hN_pos hlo hhi
    hsg_nn hS_pr hS_mainQ hsLe
  dsimp only at hprin_raw
  rw [← u.hsm_eq] at hprin_raw
  have hprin_nn : 0 ≤ coarseWindowPrincipalSum N wins S_sw := by
    unfold coarseWindowPrincipalSum
    refine List.sum_nonneg fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_)
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hq_nd : ¬ q ∣ N := (Finset.mem_filter.mp hq).2.2
    have hq_gtZ : Z < (q : ℝ) := by
      have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
      have hgt : Real.exp ((w.qLoU : ℝ) / 100000) < (q : ℝ) := (Nat.lt_floor_add_one (Real.exp ((w.qLoU : ℝ) / 100000))).trans_le (by exact_mod_cast Nat.succ_le_of_lt hqI.1)
      have hqLo := (hw_props.2 w hw).2.1
      have hle : Z ≤ Real.exp ((w.qLoU : ℝ) / 100000) := by
        apply Real.exp_le_exp.mpr
        have hR : (100000 : ℝ) * ((c.zBin * c.step : ℕ) : ℝ) ≤ (w.qLoU : ℝ) := by
          have : 100000 * (c.zBin * c.step) ≤ w.qLoU := by rw [Nat.mul_assoc] at hqLo; exact hqLo
          exact_mod_cast this
        linarith
      exact hle.trans_lt hgt
    have hq3 : 3 ≤ q := by
      have hZ3 : (3 : ℝ) < Z := by
        have h1 : (3 : ℝ) < (20 : ℝ) ^ 1 := by norm_num
        exact h1.trans_le ((twenty_pow_le_exp_three_mul 1).trans (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : 3 * 1 ≤ c.zBin * c.step))))
      have : (3 : ℝ) < (q : ℝ) := hZ3.trans hq_gtZ
      exact_mod_cast this.le
    exact mul_nonneg (mul_nonneg (trapezoidWindow_nonneg _ _ _ _ _)
      (logSmoothLinearKernelC_re_nonneg (by norm_num) _)) (hS_mainQ q hq_pr hq3 hq_nd hq_gtZ).1
  have hsm_nn : (0 : ℝ) ≤ (c.smoothedMassHi : ℝ) / (SCALE : ℝ) := by
    have hden_pos : 0 < modeVolumeX .linear (N : ℝ) * (sieveVolume N Zc * (1 + (c.sieveGapHi : ℝ) / (SCALE : ℝ))) :=
      mul_pos hX_pos (mul_pos (sieveVolume_pos_of_even heven Zc)
        (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by exact_mod_cast hsg_nn) hS.le)))
    have h0 : 0 ≤ ((c.smoothedMassHi : ℝ) / (SCALE : ℝ)) *
        (modeVolumeX .linear (N : ℝ) * (sieveVolume N Zc * (1 + (c.sieveGapHi : ℝ) / (SCALE : ℝ)))) :=
      (mul_nonneg hlogN_pos.le hprin_nn).trans hprin_raw
    exact nonneg_of_mul_nonneg_left h0 hden_pos
  have hmain_bd :
      Real.log (N : ℝ) * coarseWindowPrincipalSum N wins S_sw ≤
        ((mainHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
    have hstep1 :
        ((c.smoothedMassHi : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX .linear (N : ℝ) * (sieveVolume N Zc * (1 + (c.sieveGapHi : ℝ) / (SCALE : ℝ)))) ≤
        (((c.smoothedMassHi : ℝ) / (SCALE : ℝ)) * ((pmHi : ℝ) / (SCALE : ℝ))) *
          (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
      have h1 := mul_le_mul_of_nonneg_left hMsw_le_pm hX_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hsm_nn
      exact h2.trans_eq (by ring)
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (c.smoothedMassHi * pmHi) hS_posZ) hS.le
    have hrew : ((c.smoothedMassHi : ℝ) / (SCALE : ℝ)) * ((pmHi : ℝ) / (SCALE : ℝ)) =
        ((c.smoothedMassHi * pmHi : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
    exact hprin_raw.trans (hstep1.trans (mul_le_mul_of_nonneg_right (hrew.le.trans hcd) hXV_pos.le))
  -- 7. Non-principal bound via `foldCoarseFamiliesCheckedDP_sound` + `c.swNormSci` + `u.hrem_to`
  have hfold_mem := foldCoarseFamiliesCheckedDP_sound hGRH hGrids hEnvSz hEnvs hN_pos hhi hS_sqf
    hm0 hl0 hmH hlH hm1 hl1 c.families wins
    (fun w hw => by
      have hp := hw_props.2 w hw
      exact ⟨hp.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun d hd s hs => (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 d hd).2 s hs⟩)
    SciHi.zero 0 le_rfl SciHi.zero_mem u.hfold
  rw [zero_add] at hfold_mem
  have hswNorm_mem : SciHi.MemUpper
      ((Real.log (N : ℝ) * Real.sqrt (N : ℝ)) / (modeVolumeX .linear (N : ℝ) * sieveVolume N Z))
      c.swNormSci := by
    rw [u.hswNorm_eq]
    have h2a_mem := SciHi.ofNat_mem (2 * c.a)
    have hexp_mem : SciHi.MemUpper (Real.exp (-(c.a : ℝ) / 2)) (expSciHiRat (-(c.a : ℤ)) 2) := by
      have h := expSciHiRat_mem (num := -(c.a : ℤ)) (den := 2) (by decide)
        (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; have := u.hab; omega)
      simpa [neg_div] using h
    have hnum_mem := SciHi.mul_mem (Nat.cast_nonneg _) (Real.exp_pos _).le h2a_mem hexp_mem
    have hdiv_mem := SciHi.divPosLo_mem (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (u.hvol_eq ▸ u.hvolZ_pos) hvol_le hnum_mem
    have hle : (Real.log (N : ℝ) * Real.sqrt (N : ℝ)) / (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) ≤
        (((2 * c.a : ℕ) : ℝ) * Real.exp (-(c.a : ℝ) / 2)) / sieveVolume N Z := by
      have hmode : modeVolumeX .linear (N : ℝ) = (N : ℝ) / 2 := by unfold modeVolumeX modeNormConst; ring
      rw [hmode]
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
      have hratio : (Real.log (N : ℝ) * Real.sqrt (N : ℝ)) / ((N : ℝ) / 2) = 2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
        field_simp [hNR.ne', hsq_pos.ne']; rw [Real.sq_sqrt hNR.le]
      have hdecay := log_div_sqrt_le_of_ge_two (by exact_mod_cast (by have := u.ha3684; omega : 2 ≤ c.a)) hNR hlo
      have hrew : (Real.log (N : ℝ) * Real.sqrt (N : ℝ)) / ((N : ℝ) / 2 * sieveVolume N Z) =
          ((Real.log (N : ℝ) * Real.sqrt (N : ℝ)) / ((N : ℝ) / 2)) / sieveVolume N Z := by ring
      rw [hrew, hratio]
      refine div_le_div_of_nonneg_right ?_ hV_pos.le
      have : ((2 * c.a : ℕ) : ℝ) * Real.exp (-(c.a : ℝ) / 2) = 2 * ((c.a : ℝ) * Real.exp (-(c.a : ℝ) / 2)) := by
        push_cast; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdecay (by norm_num)
    exact ⟨hdiv_mem.1, hle.trans hdiv_mem.2⟩
  have hsum_nn : 0 ≤ (wins.map fun w => (1 / (w.facDen : ℝ)) * (‖coarseWinNonPrincipalSum N w S_sw‖ / Real.sqrt (N : ℝ))).sum :=
    List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨w, _, rfl⟩; positivity
  have hrem_to := SciHi.toScaleHi_mem (SciHi.mul_mem (by positivity) hsum_nn hswNorm_mem hfold_mem) u.hrem_to
  have hrem_pull :
      Real.log (N : ℝ) * (wins.map fun w => (1 / (w.facDen : ℝ)) * ‖coarseWinNonPrincipalSum N w S_sw‖).sum =
      ((Real.log (N : ℝ) * Real.sqrt (N : ℝ)) / (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) *
        (wins.map fun w => (1 / (w.facDen : ℝ)) * (‖coarseWinNonPrincipalSum N w S_sw‖ / Real.sqrt (N : ℝ))).sum) *
        (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
    have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR).ne'
    have hlist_div : ∀ ws : List CoarseWindowU,
        (ws.map fun w => (1 / (w.facDen : ℝ)) * (‖coarseWinNonPrincipalSum N w S_sw‖ / Real.sqrt (N : ℝ))).sum =
        (ws.map fun w => (1 / (w.facDen : ℝ)) * ‖coarseWinNonPrincipalSum N w S_sw‖).sum / Real.sqrt (N : ℝ) := by
      intro ws; induction ws with
      | nil => simp
      | cons w tl ih => simp only [List.map_cons, List.sum_cons, ih, add_div, mul_div_assoc]
    rw [hlist_div wins]
    field_simp [hXV_pos.ne', hsq_ne]
  have hrem_bd :
      Real.log (N : ℝ) * (wins.map fun w => (1 / (w.facDen : ℝ)) * ‖coarseWinNonPrincipalSum N w S_sw‖).sum ≤
        ((u.remHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
    rw [hrem_pull]
    exact mul_le_mul_of_nonneg_right hrem_to hXV_pos.le
  -- 8. Combine `swEndHi + mainHi + remHi = swHi`!
  have hsplit_log := mul_le_mul_of_nonneg_left hsplit hlogN_pos.le
  rw [mul_add] at hsplit_log
  rw [hsw_eq]
  have hcast : ((mainHi + u.remHi + c.swEndHi : ℤ) : ℝ) / (SCALE : ℝ) =
      (mainHi : ℝ) / (SCALE : ℝ) + (u.remHi : ℝ) / (SCALE : ℝ) + (c.swEndHi : ℝ) / (SCALE : ℝ) := by
    push_cast; ring
  rw [hcast, add_mul, add_mul]
  linarith only [hcov, hsplit_log, hmain_bd, hrem_bd]

end BuchstabSwitchingK2.FiniteSlabs
