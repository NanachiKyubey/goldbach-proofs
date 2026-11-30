import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

noncomputable section

private theorem offS_round_gap {a x p q r e : ℝ} (hp : a - e < p)
    (hq : q < x + e) (hr : r + x ≤ a) (hr19 : 19 ≤ r) (he : e + e < 1) :
    18 < p - q := by linarith

set_option maxHeartbeats 2000000 in
private theorem offS_kept_abel (hGRH : CitedPremises.UpstreamGRHPremise)
    {isLin : Bool} {fsiR ksplit k0 kmax kA0 yfR dlt expAtUmin18 aSubLo18 : ℕ}
    {aSubR : ℝ} {bQ yQ : RatQ} {Ai : QuadCoeff4Nat}
    (hfsiR : 0 < fsiR) (hkA0_19 : 19 * fsiR < kA0) (hA : kA0 ≤ kmax)
    (hk0_A : k0 ≤ kA0) (hk0_yf : yfR + 1 ≤ k0)
    (hyfR : (yfR : ℝ) / (fsiR : ℝ) = yQ.val) (hb1 : 1 ≤ bQ.val)
    (hksplit_bd : ∀ m : ℕ, k0 ≤ m → m ≤ ksplit - 1 →
      ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ) + (m : ℝ) / (fsiR : ℝ) ≤ aSubR)
    (haSubLo_spec : kA0 < ksplit →
      (aSubLo18 : ℝ) / (S18N : ℝ) ≤ aSubR ∧ aSubR - 1 / (S18N : ℝ) < (aSubLo18 : ℝ) / (S18N : ℝ))
    (hbound : ∀ {u : ℝ} {uLo18 : ℕ}, yQ.val ≤ u → 0 < uLo18 → (uLo18 : ℝ) / (S18N : ℝ) ≤ u →
      keptEnv isLin bQ.val u ≤ (keptBoundNat18 Ai isLin expAtUmin18 uLo18 : ℝ) / (S18N : ℝ))
    (hdlt_ge : abelDeltaReal (((kA0 - 1 : ℕ) : ℝ) / (fsiR : ℝ)) ((kmax : ℝ) / (fsiR : ℝ)) ≤ (dlt : ℝ) / (S18N : ℝ)) :
    let rLo : ℕ → ℝ := fun m => ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    let rHi : ℕ → ℝ := fun m => (m : ℝ) / (fsiR : ℝ)
    let uBin : ℕ → ℝ := fun m => if m < ksplit then aSubR - rHi m else rLo m
    let K : ℕ → ℝ := fun m => keptEnv isLin bQ.val (uBin m)
    let pair := if ksplit ≤ kA0 then (1, ((kA0 - 1) * S18N) / fsiR)
                  else if ksplit > kmax then (2, aSubLo18 - ceilDivN (kmax * S18N) fsiR)
                  else (2, min (((ksplit - 1) * S18N) / fsiR) (aSubLo18 - ceilDivN ((ksplit - 1) * S18N) fsiR))
    let facTV := pair.1
    let uPeakLo18 := pair.2
    let vPeak := keptBoundNat18 Ai isLin expAtUmin18 uPeakLo18
    (∀ m ∈ Finset.Icc kA0 kmax, 0 ≤ K m) →
    ∑ m ∈ Finset.Icc kA0 kmax, K m * (binVonMangoldtMass fsiR m - binLogMass m) ≤
      (mulHiN (facTV * vPeak) dlt : ℝ) / (S18N : ℝ) := by
  intro rLo rHi uBin K pair facTV uPeakLo18 vPeak hK_nn
  have hfsiRR : (0 : ℝ) < fsiR := Nat.cast_pos.mpr hfsiR
  have hS := S18N_real_pos
  set Δ := abelDeltaReal (rLo kA0) (rHi kmax)
  have hΔ_nn : 0 ≤ Δ := abelDeltaReal_nonneg
    (div_pos (by exact_mod_cast (show 0 < kA0 - 1 by omega)) hfsiRR)
    (div_le_div_of_nonneg_right (by exact_mod_cast (show kA0 - 1 ≤ kmax by omega)) hfsiRR.le)
  have hK_dec_ge : ∀ m ∈ Finset.Icc kA0 kmax, ksplit ≤ m → m + 1 ≤ kmax → K (m + 1) ≤ K m := by
    intro m hm hge _; have hm' := Finset.mem_Icc.mp hm
    have h1 : ¬ m < ksplit := by lia
    have h2 : ¬ m + 1 < ksplit := by lia
    dsimp [K, uBin]; simp only [h1, h2, ↓reduceIte]
    have hr8 : 8 ≤ rLo m := by dsimp [rLo]; rw [le_div_iff₀ hfsiRR]; exact_mod_cast (show 8 * fsiR ≤ m - 1 by lia)
    exact keptEnv_anti isLin hb1 hr8 (div_le_div_of_nonneg_right (by exact_mod_cast (show m - 1 ≤ m by lia)) hfsiRR.le)
  have hK_inc_lt : ∀ m ∈ Finset.Icc kA0 kmax, m + 1 < ksplit → K m ≤ K (m + 1) := by
    intro m hm hlt; have hm' := Finset.mem_Icc.mp hm
    have h1 : m < ksplit := by lia
    dsimp [K, uBin]; simp only [h1, hlt, ↓reduceIte]
    have hu8 : 8 ≤ aSubR - rHi (m + 1) := by
      have hbd := hksplit_bd (m + 1) (by lia) (by lia)
      have hr8 : (8 : ℝ) ≤ rLo (m + 1) := by dsimp [rLo]; rw [le_div_iff₀ hfsiRR]; exact_mod_cast (show 8 * fsiR ≤ m by lia)
      dsimp [rLo, rHi] at hbd hr8 ⊢; linarith
    have hr_le : rHi m ≤ rHi (m + 1) := div_le_div_of_nonneg_right (by exact_mod_cast (show m ≤ m + 1 by lia)) hfsiRR.le
    exact keptEnv_anti isLin hb1 hu8 (by linarith)
  have hceil_lt : ∀ n : ℕ, (ceilDivN (n * S18N) fsiR : ℝ) / (S18N : ℝ) < (n : ℝ) / (fsiR : ℝ) + 1 / (S18N : ℝ) := by
    intro n; unfold ceilDivN
    have h2 : ((n * S18N + fsiR - 1) / fsiR) * fsiR < n * S18N + fsiR := by
      exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (Nat.sub_lt (Nat.add_pos_right _ hfsiR) (by decide))
    have h2R : (((n * S18N + fsiR - 1) / fsiR : ℕ) : ℝ) * (fsiR : ℝ) < (n : ℝ) * (S18N : ℝ) + (fsiR : ℝ) := by
      have : ((((n * S18N + fsiR - 1) / fsiR) * fsiR : ℕ) : ℝ) < ((n * S18N + fsiR : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith
    rw [div_add_div _ _ hfsiRR.ne' hS.ne', div_lt_div_iff₀ hS (mul_pos hfsiRR hS)]
    nlinarith only [h2R, hS]
  have hceil_ge : ∀ n : ℕ, (n : ℝ) / (fsiR : ℝ) ≤ (ceilDivN (n * S18N) fsiR : ℝ) / (S18N : ℝ) := by
    intro n
    have h1 := div_le_div_of_nonneg_right (le_ceilDivN (n * S18N) hfsiR) hS.le
    refine le_trans (le_of_eq ?_) h1; push_cast; field_simp [hS.ne', hfsiRR.ne']
  by_cases hc1 : ksplit ≤ kA0
  · have hpair : pair = (1, ((kA0 - 1) * S18N) / fsiR) := by dsimp [pair]; simp [hc1]
    have hfac : facTV = 1 := by dsimp [facTV]; rw [hpair]
    have huP : uPeakLo18 = ((kA0 - 1) * S18N) / fsiR := by dsimp [uPeakLo18]; rw [hpair]
    have huP_pos : 0 < uPeakLo18 := by
      rw [huP]
      have : 19 * S18N ≤ ((kA0 - 1) * S18N) / fsiR := by
        rw [Nat.le_div_iff_mul_le hfsiR, Nat.mul_right_comm]; exact Nat.mul_le_mul_right S18N (show 19 * fsiR ≤ kA0 - 1 by omega)
      have := S18N_pos; lia
    have huP_le : (uPeakLo18 : ℝ) / (S18N : ℝ) ≤ rLo kA0 := by
      rw [huP]; dsimp [rLo]
      have h1 := div_le_div_of_nonneg_right (floorDivN_le ((kA0 - 1) * S18N) hfsiR) hS.le
      refine h1.trans (le_of_eq ?_); push_cast; field_simp [hS.ne', hfsiRR.ne']
    have hu_ge_y : yQ.val ≤ rLo kA0 := by
      dsimp [rLo]; rw [← hyfR]; exact div_le_div_of_nonneg_right (by exact_mod_cast (show yfR ≤ kA0 - 1 by lia)) hfsiRR.le
    have hKa_le : K kA0 ≤ (vPeak : ℝ) / (S18N : ℝ) := by
      have hnlt : ¬ kA0 < ksplit := by lia
      dsimp [K, uBin]; simp only [hnlt, ↓reduceIte]
      exact hbound hu_ge_y huP_pos huP_le
    have hab := abel_sum_mono_dec_le hGRH hfsiR hkA0_19 hA (hK_nn kmax (Finset.mem_Icc.mpr ⟨hA, le_rfl⟩))
      (fun m hm => hK_dec_ge m (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩)
        (by have := (Finset.mem_Ico.mp hm).1; lia) (Finset.mem_Ico.mp hm).2)
    rw [hfac, one_mul]
    exact hab.trans (mulHiN_sound (hK_nn kA0 (Finset.mem_Icc.mpr ⟨le_rfl, hA⟩)) hΔ_nn hKa_le hdlt_ge)
  · by_cases hc2 : ksplit > kmax
    · have hpair : pair = (2, aSubLo18 - ceilDivN (kmax * S18N) fsiR) := by dsimp [pair]; simp [hc1, hc2]
      have hfac : facTV = 2 := by dsimp [facTV]; rw [hpair]
      have huP : uPeakLo18 = aSubLo18 - ceilDivN (kmax * S18N) fsiR := by dsimp [uPeakLo18]; rw [hpair]
      have haSubS := haSubLo_spec (by lia)
      have hbd_max := hksplit_bd kmax (hk0_A.trans hA) (by lia)
      have hr_max19 : (19 : ℝ) ≤ rLo kmax := by dsimp [rLo]; rw [le_div_iff₀ hfsiRR]; exact_mod_cast (show 19 * fsiR ≤ kmax - 1 by lia)
      have hce_lt := hceil_lt kmax; have hce_ge := hceil_ge kmax
      have hdiff_gt : (18 : ℝ) < (aSubLo18 : ℝ) / (S18N : ℝ) - (ceilDivN (kmax * S18N) fsiR : ℝ) / (S18N : ℝ) := by
        have hS2 : (1 : ℝ) / (S18N : ℝ) + 1 / (S18N : ℝ) < 1 := by unfold S18N; norm_num
        exact offS_round_gap haSubS.2 hce_lt hbd_max hr_max19 hS2
      have huP_pos : 0 < uPeakLo18 := by
        rw [huP]
        have hlt : (ceilDivN (kmax * S18N) fsiR : ℝ) < (aSubLo18 : ℝ) := by
          have : (0 : ℝ) < ((aSubLo18 : ℝ) - (ceilDivN (kmax * S18N) fsiR : ℝ)) / (S18N : ℝ) := by rw [sub_div]; linarith
          have := (div_pos_iff_of_pos_right hS).mp this; linarith
        have hltN : ceilDivN (kmax * S18N) fsiR < aSubLo18 := by exact_mod_cast hlt
        lia
      have huP_le : (uPeakLo18 : ℝ) / (S18N : ℝ) ≤ aSubR - rHi kmax := by
        rw [huP]; have hleN : ceilDivN (kmax * S18N) fsiR ≤ aSubLo18 := by have := huP_pos; rw [huP] at this; lia
        rw [Nat.cast_sub hleN, sub_div]; dsimp [rHi]; linarith
      have hu_ge_y : yQ.val ≤ aSubR - rHi kmax := by
        have hr_ge : yQ.val ≤ rLo kmax := by dsimp [rLo]; rw [← hyfR]; exact div_le_div_of_nonneg_right (by exact_mod_cast (show yfR ≤ kmax - 1 by lia)) hfsiRR.le
        dsimp [rLo, rHi] at hbd_max hr_ge ⊢; linarith
      have hKm_le : K kmax ≤ (vPeak : ℝ) / (S18N : ℝ) := by
        dsimp [K, uBin]; simp only [hc2, ↓reduceIte]
        exact hbound hu_ge_y huP_pos huP_le
      have hab := abel_sum_unimodal_le hGRH hfsiR hkA0_19 hA le_rfl hK_nn
        (fun m hm => hK_inc_lt m (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩) (by have := (Finset.mem_Ico.mp hm).2; lia))
        (fun m hm => by simp only [Finset.Ico_self, Finset.notMem_empty] at hm)
        hKm_le
      rw [hfac]
      have h2v : (2 : ℝ) * ((vPeak : ℝ) / (S18N : ℝ)) = ((2 * vPeak : ℕ) : ℝ) / (S18N : ℝ) := by push_cast; ring
      rw [h2v] at hab; exact hab.trans (mulHiN_sound (by positivity) hΔ_nn le_rfl hdlt_ge)
    · have hpair : pair = (2, min (((ksplit - 1) * S18N) / fsiR) (aSubLo18 - ceilDivN ((ksplit - 1) * S18N) fsiR)) := by
        dsimp [pair]; simp [hc1, hc2]
      have hfac : facTV = 2 := by dsimp [facTV]; rw [hpair]
      have huP : uPeakLo18 = min (((ksplit - 1) * S18N) / fsiR) (aSubLo18 - ceilDivN ((ksplit - 1) * S18N) fsiR) := by
        dsimp [uPeakLo18]; rw [hpair]
      have haSubS := haSubLo_spec (by lia)
      have hbd_sp := hksplit_bd (ksplit - 1) (by lia) le_rfl
      have hr_sp19 : (19 : ℝ) ≤ rLo (ksplit - 1) := by dsimp [rLo]; rw [le_div_iff₀ hfsiRR]; exact_mod_cast (show 19 * fsiR ≤ ksplit - 1 - 1 by lia)
      have hce_lt := hceil_lt (ksplit - 1); have hce_ge := hceil_ge (ksplit - 1)
      have hpos1 : 0 < ((ksplit - 1) * S18N) / fsiR := by
        have : 19 * S18N ≤ ((ksplit - 1) * S18N) / fsiR := by
          rw [Nat.le_div_iff_mul_le hfsiR, Nat.mul_right_comm]; exact Nat.mul_le_mul_right S18N (show 19 * fsiR ≤ ksplit - 1 by omega)
        have := S18N_pos; lia
      have hpos2 : 0 < aSubLo18 - ceilDivN ((ksplit - 1) * S18N) fsiR := by
        have hS2 : (1 : ℝ) / (S18N : ℝ) + 1 / (S18N : ℝ) < 1 := by unfold S18N; norm_num
        have hdiff_gt : (18 : ℝ) < (aSubLo18 : ℝ) / (S18N : ℝ) - (ceilDivN ((ksplit - 1) * S18N) fsiR : ℝ) / (S18N : ℝ) := by
          exact offS_round_gap haSubS.2 hce_lt hbd_sp hr_sp19 hS2
        have hlt : (ceilDivN ((ksplit - 1) * S18N) fsiR : ℝ) < (aSubLo18 : ℝ) := by
          have : (0 : ℝ) < ((aSubLo18 : ℝ) - (ceilDivN ((ksplit - 1) * S18N) fsiR : ℝ)) / (S18N : ℝ) := by rw [sub_div]; linarith
          have := (div_pos_iff_of_pos_right hS).mp this; linarith
        have hltN : ceilDivN ((ksplit - 1) * S18N) fsiR < aSubLo18 := by exact_mod_cast hlt
        lia
      have huP_pos : 0 < uPeakLo18 := by rw [huP]; exact lt_min hpos1 hpos2
      have huP_le1 : (uPeakLo18 : ℝ) / (S18N : ℝ) ≤ rLo ksplit := by
        have h1 : (uPeakLo18 : ℝ) ≤ ((((ksplit - 1) * S18N) / fsiR : ℕ) : ℝ) := by rw [huP]; exact_mod_cast min_le_left _ _
        have h2 := div_le_div_of_nonneg_right (floorDivN_le ((ksplit - 1) * S18N) hfsiR) hS.le
        refine (div_le_div_of_nonneg_right h1 hS.le).trans (h2.trans (le_of_eq ?_))
        dsimp [rLo]; push_cast; field_simp [hS.ne', hfsiRR.ne']
      have huP_le2 : (uPeakLo18 : ℝ) / (S18N : ℝ) ≤ aSubR - rHi (ksplit - 1) := by
        have h1 : (uPeakLo18 : ℝ) ≤ ((aSubLo18 - ceilDivN ((ksplit - 1) * S18N) fsiR : ℕ) : ℝ) := by rw [huP]; exact_mod_cast min_le_right _ _
        have hleN : ceilDivN ((ksplit - 1) * S18N) fsiR ≤ aSubLo18 := by lia
        have h2 : ((aSubLo18 - ceilDivN ((ksplit - 1) * S18N) fsiR : ℕ) : ℝ) / (S18N : ℝ) ≤ aSubR - rHi (ksplit - 1) := by
          rw [Nat.cast_sub hleN, sub_div]; dsimp [rHi]; linarith
        exact (div_le_div_of_nonneg_right h1 hS.le).trans h2
      have hK_sp_le : K ksplit ≤ (vPeak : ℝ) / (S18N : ℝ) := by
        have hnlt : ¬ ksplit < ksplit := lt_irrefl _
        dsimp [K, uBin]; simp only [hnlt, ↓reduceIte]
        have hu_ge : yQ.val ≤ rLo ksplit := by
          dsimp [rLo]; rw [← hyfR]; exact div_le_div_of_nonneg_right (by exact_mod_cast (show yfR ≤ ksplit - 1 by lia)) hfsiRR.le
        exact hbound hu_ge huP_pos huP_le1
      have hK_sp1_le : K (ksplit - 1) ≤ (vPeak : ℝ) / (S18N : ℝ) := by
        have hlt' : ksplit - 1 < ksplit := by lia
        dsimp [K, uBin]; simp only [hlt', ↓reduceIte]
        have hu_ge : yQ.val ≤ aSubR - rHi (ksplit - 1) := by
          have hr_ge : yQ.val ≤ rLo (ksplit - 1) := by
            dsimp [rLo]; rw [← hyfR]; exact div_le_div_of_nonneg_right (by exact_mod_cast (show yfR ≤ ksplit - 1 - 1 by lia)) hfsiRR.le
          dsimp [rLo, rHi] at hbd_sp hr_ge ⊢; linarith
        exact hbound hu_ge huP_pos huP_le2
      have hab : ∑ m ∈ Finset.Icc kA0 kmax, K m * (binVonMangoldtMass fsiR m - binLogMass m) ≤
          (2 * ((vPeak : ℝ) / (S18N : ℝ))) * Δ := by
        by_cases hcmp : K (ksplit - 1) ≤ K ksplit
        · exact abel_sum_unimodal_le hGRH hfsiR hkA0_19 (by lia : kA0 ≤ ksplit) (by lia : ksplit ≤ kmax) hK_nn
            (fun m hm => by
              have hm' := Finset.mem_Ico.mp hm
              by_cases hlast : m + 1 = ksplit
              · have hm_eq : m = ksplit - 1 := by lia
                rw [hlast, hm_eq]; exact hcmp
              · exact hK_inc_lt m (Finset.mem_Icc.mpr ⟨hm'.1, by lia⟩) (by lia))
            (fun m hm => hK_dec_ge m (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hm).1; lia, (Finset.mem_Ico.mp hm).2.le⟩) (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2)
            hK_sp_le
        · push Not at hcmp
          exact abel_sum_unimodal_le hGRH hfsiR hkA0_19 (by lia : kA0 ≤ ksplit - 1) (by lia : ksplit - 1 ≤ kmax) hK_nn
            (fun m hm => by
              obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
              exact hK_inc_lt m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩) (by omega))
            (fun m hm => by
              have hm' := Finset.mem_Ico.mp hm
              by_cases hfirst : m = ksplit - 1
              · rw [hfirst, show ksplit - 1 + 1 = ksplit by lia]; exact hcmp.le
              · exact hK_dec_ge m (Finset.mem_Icc.mpr ⟨by lia, hm'.2.le⟩) (by lia) hm'.2)
            hK_sp1_le
      rw [hfac]
      have h2v : (2 : ℝ) * ((vPeak : ℝ) / (S18N : ℝ)) = ((2 * vPeak : ℕ) : ℝ) / (S18N : ℝ) := by push_cast; ring
      rw [h2v] at hab; exact hab.trans (mulHiN_sound (by positivity) hΔ_nn le_rfl hdlt_ge)

set_option maxHeartbeats 2000000 in
private theorem offS_rem_abel (hGRH : CitedPremises.UpstreamGRHPremise)
    {isLin : Bool} {fsiR kStart tDen kLim k0 kmax kA0 loAct bMax blk1End h4fHi dlt : ℕ}
    {bSubQR h4fR : ℝ} {revRows : List RRow} {rowBlk1 : RRow} {blkSt1 : RemBlkExp}
    (hSteps : RTableRowSteps fsiR kStart tDen isLin kLim revRows)
    (hfsiR : 0 < fsiR) (hkStart : kStart ≤ kA0) (hk19 : 19 * fsiR < kA0)
    (hA : kA0 ≤ kmax) (hkmax_lim : kmax ≤ kLim)
    (h2kmax_lt : 2 * (((kmax - 1 : ℕ) : ℝ) / (fsiR : ℝ)) < bSubQR)
    (hh4f_nn : isLin = false → 0 ≤ h4fR)
    (h4fHi_ge : isLin = false → h4fR ≤ (h4fHi : ℝ) / (S18N : ℝ))
    (hdlt_ge : abelDeltaReal (((kA0 - 1 : ℕ) : ℝ) / (fsiR : ℝ)) ((kmax : ℝ) / (fsiR : ℝ)) ≤ (dlt : ℝ) / (S18N : ℝ)) :
    let rLo : ℕ → ℝ := fun m => ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    let rowMax := rowAtRev kLim revRows kmax
    let g : ℕ → ℝ := fun m =>
      let rw := rowAtRev kLim revRows m
      if isLin then
        Real.exp (-(2 * (bSubQR - 2 * rLo m))) * ((rw.p1LoAt : ℝ) / (S18N : ℝ))
      else
        h4fR * (Real.exp (-(2 * (bSubQR - 2 * rLo m))) * ((rw.p1LoAt : ℝ) / (S18N : ℝ)) -
                Real.exp (-(3 * (bSubQR - 2 * rLo m))) * ((rw.p2HiAt : ℝ) / (S18N : ℝ)))
    let Reff : ℕ → ℝ := fun m => if loAct ≤ m then max 0 (g m) else 0
    let remErr : ℕ :=
        if isLin then
          let f1 := rowMax.p1LoAt
          let f0 := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 rowBlk1.p1LoAt else 0
          mulHiN (f1 + f0) dlt
        else
          let gMaxOf (rw : RRow) : ℕ := if 3 * rw.p2HiAt ≤ 2 * rw.p1LoAt then rw.p1LoAt - rw.p2HiAt else rw.p1LoAt
          let g1Max := gMaxOf rowMax
          let g0Max := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 (gMaxOf rowBlk1) else 0
          mulHiN (mulHiN h4fHi (g1Max + g0Max)) dlt
    ∑ m ∈ Finset.Icc kA0 kmax, Reff m * (binLogMass m - binVonMangoldtMass fsiR m) ≤
      (remErr : ℝ) / (S18N : ℝ) := by
  intro rLo rowMax g Reff remErr
  have hfsiRR : (0 : ℝ) < fsiR := Nat.cast_pos.mpr hfsiR
  have hS := S18N_real_pos
  have hΔ_nn : 0 ≤ abelDeltaReal (rLo kA0) ((kmax : ℝ) / fsiR) := abelDeltaReal_nonneg
    (div_pos (by exact_mod_cast (show 0 < kA0 - 1 by omega)) hfsiRR)
    (div_le_div_of_nonneg_right (by exact_mod_cast (show kA0 - 1 ≤ kmax by omega)) hfsiRR.le)
  have hnn (m : ℕ) : 0 ≤ Reff m := by dsimp only [Reff]; split <;> first | exact le_max_left _ _ | exact le_rfl
  have hinc : ∀ m ∈ Finset.Icc (kA0 + 1) kmax, Reff (m - 1) ≤ Reff m := by
    intro m hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
    by_cases ha : loAct ≤ m - 1
    · rw [show Reff (m - 1) = max 0 (g (m - 1)) from ite_eq_left ha,
          show Reff m = max 0 (g m) from ite_eq_left (by omega)]
      apply max_le_max_left
      have hmono := hSteps.rem_mono (k1 := m - 1) (k2 := m) (by omega) (by omega) (by omega)
        (hmhi.trans hkmax_lim) (v := bSubQR) (by
          have hle := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hmhi 1) : ((m - 1 : ℕ) : ℝ) ≤ ((kmax - 1 : ℕ) : ℝ)) hfsiRR.le
          linarith only [hle,h2kmax_lt])
      cases isLin with
      | true => exact hmono
      | false => exact mul_le_mul_of_nonneg_left hmono (hh4f_nn rfl)
    · rw [show Reff (m - 1) = 0 from ite_eq_right ha]
      exact hnn m
  have hab := abel_sum_mono_inc_sub_le hGRH hfsiR hk19 hA (hnn kA0) hinc
  have hReff : Reff kmax ≤ max 0 (g kmax) := by
    dsimp only [Reff]; split <;> first | exact le_rfl | exact le_max_left _ _
  refine (hab.trans (mul_le_mul_of_nonneg_right hReff hΔ_nn)).trans ?_
  cases isLin with
  | true =>
    dsimp only [remErr]; simp only [↓reduceIte]
    have hg_le : max 0 (g kmax) ≤ ((rowMax.p1LoAt + (if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 rowBlk1.p1LoAt else 0) : ℕ) : ℝ) / (S18N : ℝ) := by
      refine max_le (by positivity) ?_
      dsimp [g]
      have h1 : Real.exp (-(2 * (bSubQR - 2 * rLo kmax))) * ((rowMax.p1LoAt : ℝ) / (S18N : ℝ)) ≤ (rowMax.p1LoAt : ℝ) / (S18N : ℝ) :=
        mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
      exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) hS.le)
    exact mulHiN_sound (le_max_left _ _) hΔ_nn hg_le hdlt_ge
  | false =>
    dsimp only [remErr]; simp only [Bool.false_eq_true, ↓reduceIte]
    set gMaxOf := fun (rw : RRow) => if 3 * rw.p2HiAt ≤ 2 * rw.p1LoAt then rw.p1LoAt - rw.p2HiAt else rw.p1LoAt
    set g1Max := gMaxOf rowMax
    set g0Max := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 (gMaxOf rowBlk1) else 0
    have hg_le : max 0 (g kmax) ≤ (mulHiN h4fHi (g1Max + g0Max) : ℝ) / (S18N : ℝ) := by
      refine max_le (by positivity) ?_
      dsimp [g]
      set t := Real.exp (-(bSubQR - 2 * rLo kmax))
      have ht0 : 0 ≤ t := (Real.exp_pos _).le; have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have ht2 : Real.exp (-(2 * (bSubQR - 2 * rLo kmax))) = t ^ 2 := by dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have ht3 : Real.exp (-(3 * (bSubQR - 2 * rLo kmax))) = t ^ 3 := by dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hq := quad_gMaxOf_bound rowMax.p1LoAt rowMax.p2HiAt ht0 ht1
      have hinner : Real.exp (-(2 * (bSubQR - 2 * rLo kmax))) * ((rowMax.p1LoAt : ℝ) / (S18N : ℝ)) -
          Real.exp (-(3 * (bSubQR - 2 * rLo kmax))) * ((rowMax.p2HiAt : ℝ) / (S18N : ℝ)) ≤
          ((g1Max + g0Max : ℕ) : ℝ) / (S18N : ℝ) := by
        rw [ht2, ht3]
        have hle1 : ((g1Max : ℕ) : ℝ) / (S18N : ℝ) ≤ ((g1Max + g0Max : ℕ) : ℝ) / (S18N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) hS.le
        linarith
      by_cases hpos : 0 ≤ Real.exp (-(2 * (bSubQR - 2 * rLo kmax))) * ((rowMax.p1LoAt : ℝ) / (S18N : ℝ)) -
          Real.exp (-(3 * (bSubQR - 2 * rLo kmax))) * ((rowMax.p2HiAt : ℝ) / (S18N : ℝ))
      · exact mulHiN_sound (hh4f_nn rfl) hpos (h4fHi_ge rfl) hinner
      · push Not at hpos; exact (mul_nonpos_of_nonneg_of_nonpos (hh4f_nn rfl) hpos.le).trans (by positivity)
    exact mulHiN_sound (le_max_left _ _) hΔ_nn hg_le hdlt_ge


set_option maxHeartbeats 2000000 in
/-- Complete off-diagonal `r`-sum soundness for a single `q`-bin `j` when `k0 ≤ kmax`. -/
theorem offS_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {isLin : Bool} {fsiQ fsiR kStart rScaleNat kLim zf yf yfR j k0 kmax kSp : ℕ}
    {invBHi invBLo ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 : ℕ}
    {xs0Lo xs0Hi stepXsLo stepXsHi : ℤ}
    {Ai : QuadCoeff4Nat} {cs : Poly7Iv} {revRows : List RRow}
    {aQ bQ zQ yQ : RatQ} {blkSt1 : RemBlkExp}
    (hPre : ProfPrecompValid isLin fsiQ fsiR kStart rScaleNat zf yfR aQ bQ zQ yQ
      invBHi invBLo Ai cs ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf
      xs0Lo xs0Hi stepXsLo stepXsHi)
    (hSteps : RTableRowSteps fsiR kStart (fsiR * rScaleNat) isLin kLim revRows)
    (hQuadEnv : isLin = false → RTableQuadEnvSteps fsiR kStart kLim revRows)
    (hfsiQ : 0 < fsiQ) (hfsiR : 0 < fsiR) (hr128 : fsiR ∣ 128)
    (hkStart8 : 8 * fsiR + 1 ≤ kStart)
    (haW : aQ.WF) (hbW : bQ.WF) (hyW : yQ.WF)
    (hb1 : 1 ≤ bQ.val) (hbH4 : isLin = false → harmonicSum 4 ≤ bQ.val) (hb10k : bQ.val ≤ 10001)
    (hy8 : 8 ≤ yQ.val)
    (hzf : (zf : ℝ) / (fsiQ : ℝ) = zQ.val) (hyfR : (yfR : ℝ) / (fsiR : ℝ) = yQ.val)
    (hj_ge : zf + 1 ≤ j) (hj2 : 2 ≤ j)
    (hk0_eq : k0 = if j ≤ yf then yfR + 1 else max (yfR + 1) ((j * fsiR) / fsiQ + 1))
    (hk0_start : kStart ≤ k0) (hk0_max : k0 ≤ kmax) (hkmax_lim : kmax ≤ kLim)
    (hbSub_pos : (0 : ℤ) < bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ))
    (hkmax_eq : kmax = ((bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ)).toNat * fsiR - 1) / (2 * (bQ.den * fsiQ)) + 1)
    (hkSp_lo : kStart - 1 ≤ kSp)
    (hkSp_hi :
      let aSubNum : ℤ := aQ.num * (fsiQ : ℤ) - (j * aQ.den : ℕ)
      let ksplit := match aSubNum with
        | .negSucc _ => k0
        | .ofNat aN => if aN == 0 then k0 else max k0 (min (kmax + 1) ((ceilDivN (aN * fsiR) (aQ.den * fsiQ) + 2) / 2))
      kSp ≤ ksplit - 1 ∧ (k0 < ksplit → kSp = ksplit - 1))
    (hexp1 : isLin = false →
      Real.exp (-((aQ.val - (j : ℝ) / (fsiQ : ℝ)) - (kStart : ℝ) / (fsiR : ℝ)) / 2) ≤ (exp1 : ℝ) / (S18N : ℝ))
    (hblkSt1 : RemBlkExpValid isLin ((kmax - 1) / (2 * fsiR))
      (((bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ) : ℤ) : ℝ) / ((bQ.den * fsiQ : ℕ) : ℝ)) blkSt1)
    {M : ℝ} (hM_pos : 0 < M) (haM : aQ.val ≤ Real.log M) (hMb : Real.log M ≤ bQ.val)
    {perQR : ℕ → ℕ → ℝ} (_hper_nn : ∀ q r, 0 ≤ perQR q r)
    (hper_le : ∀ q ∈ swBinPrimes fsiQ j, ∀ m ∈ Finset.Icc k0 kmax, ∀ r ∈ swBinPrimes fsiR m,
      (M < (q : ℝ) * (r : ℝ) * (r : ℝ) → perQR q r = 0) ∧
      ((q : ℝ) * (r : ℝ) * (r : ℝ) ≤ M →
        let t := Real.log (M / ((q : ℝ) * (r : ℝ)))
        let rLo : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
        perQR q r ≤ keptEnv isLin bQ.val t -
          if isLin then Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo
          else (1 - harmonicSum 4 / bQ.val) *
            (Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo -
             Real.exp (-(3 * (t - rLo))) * normPrimePowerReal 2 rLo))) :
    let blkSize := 2 * fsiR
    let aDenF := aQ.den * fsiQ
    let aSubNum : ℤ := aQ.num * (fsiQ : ℤ) - (j * aQ.den : ℕ)
    let ksplit := match aSubNum with
      | .negSucc _ => k0
      | .ofNat aN => if aN == 0 then k0 else max k0 (min (kmax + 1) ((ceilDivN (aN * fsiR) aDenF + 2) / 2))
    let row0 := rowAtRev kLim revRows (k0 - 1)
    let rowMax := rowAtRev kLim revRows kmax
    let rowSp := rowAtRev kLim revRows kSp
    let kept1 : ℕ :=
      if ksplit ≤ kmax then
        if isLin then rowMax.pk0 - rowSp.pk0
        else
          let d0 := rowMax.pk0 - rowSp.pk0
          let d1P := rowMax.pk1Pos - rowSp.pk1Pos
          let d1N := rowMax.pk1Neg - rowSp.pk1Neg
          if d1N ≤ d1P then d0 + mulHiN (d1P - d1N) invBHi
          else d0 - mulLoN (d1N - d1P) invBLo
      else 0
    let kept2 : ℕ :=
      if k0 < ksplit then
        let dj : ℤ := .ofNat (j - zf - 1)
        let xsIv : IntIv := ⟨xs0Lo - dj * stepXsHi, xs0Hi - dj * stepXsLo⟩
        let polySum := evalPoly7Diff cs xsIv rowSp.pmH row0.pmH rowSp.pmL row0.pmL
        let dPm0 := rowSp.pmH.p0 - row0.pmH.p0
        if isLin then (polySum + .ofNat (mulHiN expAtUmin18 dPm0)).toNat
        else
          let sE0 := rowSp.pe0 - row0.pe0
          let sE1 := rowSp.pe1 - row0.pe1
          let tE1Co := mulHiN ceUmin18 dPm0
          let tE1 := match aSubNum with
            | .negSucc _ => 0
            | .ofNat aN =>
              let aSubHi18 := ceilDivN (aN * S18N) aDenF
              let prod1 := mulHiN aSubHi18 sE0
              let tE1Ex := if sE1 < prod1 then mulHiN (mulHiN ce18 exp1) (prod1 - sE1) else 0
              min tE1Ex tE1Co
          let tE2 := mulHiN c2E2Umin18 dPm0
          (polySum + .ofNat (tE1 + tE2)).toNat
      else 0
    let bMax := (kmax - 1) / blkSize
    let blk1End := bMax * blkSize
    let rowBlk1 := rowAtRev kLim revRows blk1End
    let loB1 := max k0 (blk1End + 1)
    let rLoPrev1 := if k0 > blk1End + 1 then row0 else rowBlk1
    let rem1 := evalBlockRemFromExp isLin bMax blkSize kStart loB1 kmax rLoPrev1 rowMax blkSt1.e2Lo1 blkSt1.e3Hi1 h4fLo h4fHi
    let rem0 :=
      if bMax > 0 && k0 ≤ blk1End then
        let blk0Start := (bMax - 1) * blkSize
        let rowBlk0 := rowAtRev kLim revRows blk0Start
        let loB0 := max k0 (blk0Start + 1)
        let rLoPrev0 := if k0 > blk0Start + 1 then row0 else rowBlk0
        evalBlockRemFromExp isLin (bMax - 1) blkSize kStart loB0 blk1End rLoPrev0 rowBlk1 blkSt1.e2Lo0 blkSt1.e3Hi0 h4fLo h4fHi
      else 0
    let remTot := rem1 + rem0
    let kA0 := max k0 (19 * fsiR + 1)
    let abelErrR : ℕ :=
      if kA0 ≤ kmax then
        let rA1Lo18 := (kmax * S18N) / fsiR
        let dlt :=
          if j ≤ yf then abelDeltaFromPre18 t1_yf tail_yf rA1Lo18 rowMax.eHalfKLo
          else abelDeltaHi18 ⟨(kA0 - 1 : ℤ), fsiR⟩ ⟨(kmax : ℤ), fsiR⟩
        let aSubLo18 : ℕ := match aSubNum with | .ofNat aN => (aN * S18N) / aDenF | .negSucc _ => 0
        let (facTV, uPeakLo18) :=
          if ksplit ≤ kA0 then (1, ((kA0 - 1) * S18N) / fsiR)
          else if ksplit > kmax then (2, aSubLo18 - ceilDivN (kmax * S18N) fsiR)
          else
            let rSLo18 := ((ksplit - 1) * S18N) / fsiR
            let rSHi18 := ceilDivN ((ksplit - 1) * S18N) fsiR
            (2, min rSLo18 (aSubLo18 - rSHi18))
        let vPeak := keptBoundNat18 Ai isLin expAtUmin18 uPeakLo18
        let remErr :=
          if isLin then
            let f1 := rowMax.p1LoAt
            let f0 := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 rowBlk1.p1LoAt else 0
            mulHiN (f1 + f0) dlt
          else
            let gMaxOf (rw : RRow) : ℕ := if 3 * rw.p2HiAt ≤ 2 * rw.p1LoAt then rw.p1LoAt - rw.p2HiAt else rw.p1LoAt
            let g1Max := gMaxOf rowMax
            let g0Max := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 (gMaxOf rowBlk1) else 0
            mulHiN (mulHiN h4fHi (g1Max + g0Max)) dlt
        mulHiN (facTV * vPeak) dlt + remErr
      else 0
    let offS := ((kept1 + kept2) - remTot) + abelErrR
    ∑ q ∈ swBinPrimes fsiQ j, ∑ m ∈ Finset.Icc k0 kmax, ∑ r ∈ swBinPrimes fsiR m,
      (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r ≤
      binPrimeMass fsiQ j * ((offS : ℝ) / (S18N : ℝ)) := by
  intro blkSize aDenF aSubNum ksplit row0 rowMax rowSp kept1 kept2 bMax blk1End rowBlk1 loB1 rLoPrev1
    rem1 rem0 remTot kA0 abelErrR offS
  have hS := S18N_real_pos
  have hfsiQR : (0 : ℝ) < (fsiQ : ℝ) := Nat.cast_pos.mpr hfsiQ
  have hfsiRR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsiR
  have hb_pos : 0 < bQ.val := by linarith
  have hkStart_ge2 : 2 ≤ kStart := Nat.le_trans (by decide) (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hfsiR) 1) hkStart8)
  have hk0_yf : yfR + 1 ≤ k0 := by rw [hk0_eq]; split_ifs; exact le_rfl; exact le_max_left _ _
  have hksplit_lo : k0 ≤ ksplit := by
    dsimp [ksplit]; cases aSubNum with
    | negSucc _ => exact le_rfl
    | ofNat aN =>
      by_cases h0 : aN = 0
      · simp [h0]
      · simp [h0]
  have hksplit_hi : ksplit ≤ kmax + 1 := by
    dsimp [ksplit]; cases aSubNum with
    | negSucc _ => lia
    | ofNat aN =>
      by_cases h0 : aN = 0
      · simp [h0]; lia
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        exact max_le (Nat.le_succ_of_le hk0_max) (min_le_left _ _)
  set bSubQNum : ℤ := bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ)
  set bDenF : ℕ := bQ.den * fsiQ
  set bSubQR : ℝ := bQ.val - ((j - 1 : ℕ) : ℝ) / (fsiQ : ℝ)
  set aSubR : ℝ := aQ.val - (j : ℝ) / (fsiQ : ℝ)
  have hbSubR_eq : (bSubQNum : ℝ) / (bDenF : ℝ) = bSubQR := by
    dsimp [bSubQNum, bDenF, bSubQR]; unfold RatQ.val; push_cast
    field_simp [(Nat.cast_pos.mpr hbW).ne', hfsiQR.ne']
  have hbSub_toNat_eq : (bSubQNum.toNat : ℝ) / (bDenF : ℝ) = bSubQR := by
    rw [← hbSubR_eq]; congr 1; exact_mod_cast Int.toNat_of_nonneg hbSub_pos.le
  have h2kmax_lt : 2 * (((kmax - 1 : ℕ) : ℝ) / (fsiR : ℝ)) < bSubQR := by
    have hbN_pos : 0 < bSubQNum.toNat := by lia
    have h1 : (kmax - 1) * (2 * bDenF) < bSubQNum.toNat * fsiR := by
      have hdiv : kmax - 1 = (bSubQNum.toNat * fsiR - 1) / (2 * bDenF) := by rw [hkmax_eq]; lia
      rw [hdiv]
      have hle := Nat.div_mul_le_self (bSubQNum.toNat * fsiR - 1) (2 * bDenF)
      have hpos : 0 < bSubQNum.toNat * fsiR := Nat.mul_pos hbN_pos hfsiR
      lia
    rw [← hbSub_toNat_eq, mul_div_assoc', div_lt_div_iff₀ hfsiRR (Nat.cast_pos.mpr (Nat.mul_pos hbW hfsiQ))]
    have h1R : (((kmax - 1 : ℕ) : ℝ) * (2 * (bDenF : ℝ))) < (bSubQNum.toNat : ℝ) * (fsiR : ℝ) := by
      exact_mod_cast h1
    linarith
  have hksplit_bd : ∀ m, k0 ≤ m → m ≤ ksplit - 1 →
      ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ) + (m : ℝ) / (fsiR : ℝ) ≤ aSubR := by
    intro m hm1 hm2
    have hlt_ks : k0 < ksplit := by lia
    cases hEq : aSubNum with
    | negSucc _ => dsimp only [ksplit] at hlt_ks; rw [hEq] at hlt_ks; lia
    | ofNat aN =>
      dsimp only [ksplit] at hlt_ks hm2; rw [hEq] at hlt_ks hm2
      have haN_ne : aN ≠ 0 := by intro h0; simp [h0] at hlt_ks
      have hcond : (aN == 0) = false := by simp [haN_ne]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlt_ks hm2
      have h2m : 2 * m ≤ ceilDivN (aN * fsiR) aDenF := by lia
      have haDenF_pos : 0 < aDenF := Nat.mul_pos haW hfsiQ
      have hceil : ceilDivN (aN * fsiR) aDenF * aDenF ≤ aN * fsiR + aDenF - 1 := by
        unfold ceilDivN; have := Nat.div_mul_le_self (aN * fsiR + aDenF - 1) aDenF; lia
      have hmul : (2 * m - 1) * aDenF < aN * fsiR := by
        have h1 : 2 * m * aDenF ≤ aN * fsiR + aDenF - 1 := (Nat.mul_le_mul_right aDenF h2m).trans hceil
        have hm1' : 1 ≤ m := by lia
        have hsub : (2 * m - 1) * aDenF + aDenF = 2 * m * aDenF := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 2 hm1'))]
        lia
      have haSub_eq : (aN : ℝ) / (aDenF : ℝ) = aSubR := by
        have : (aSubNum : ℝ) / (aDenF : ℝ) = aSubR := by
          dsimp [aSubNum, aDenF, aSubR]; unfold RatQ.val; push_cast
          field_simp [(Nat.cast_pos.mpr haW).ne', hfsiQR.ne']
        rw [← this, hEq]; rfl
      rw [← haSub_eq, ← add_div, div_le_div_iff₀ hfsiRR (Nat.cast_pos.mpr haDenF_pos)]
      have hcast : ((m - 1 : ℕ) : ℝ) + (m : ℝ) = ((2 * m - 1 : ℕ) : ℝ) := by
        have hm1' : 1 ≤ m := by lia
        rw [Nat.cast_sub (by lia : 1 ≤ 2 * m), Nat.cast_sub hm1']; push_cast; ring
      rw [hcast]; exact_mod_cast hmul.le
  set h4fR : ℝ := 1 - harmonicSum 4 / bQ.val
  have hh4f_nn : isLin = false → 0 ≤ h4fR := fun hf => by
    dsimp [h4fR]; rw [sub_nonneg, div_le_one hb_pos]; exact hbH4 hf
  set rLo : ℕ → ℝ := fun m => ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
  set rHi : ℕ → ℝ := fun m => (m : ℝ) / (fsiR : ℝ)
  set uBin : ℕ → ℝ := fun m => if m < ksplit then aSubR - rHi m else rLo m
  set K : ℕ → ℝ := fun m => keptEnv isLin bQ.val (uBin m)
  set g : ℕ → ℝ := fun m =>
    let rw := rowAtRev kLim revRows m
    if isLin then
      Real.exp (-(2 * (bSubQR - 2 * rLo m))) * ((rw.p1LoAt : ℝ) / (S18N : ℝ))
    else
      h4fR * (Real.exp (-(2 * (bSubQR - 2 * rLo m))) * ((rw.p1LoAt : ℝ) / (S18N : ℝ)) -
              Real.exp (-(3 * (bSubQR - 2 * rLo m))) * ((rw.p2HiAt : ℝ) / (S18N : ℝ)))
  set hasBlk0 : Bool := decide (bMax > 0) && decide (k0 ≤ blk1End)
  set loAct : ℕ := if hasBlk0 then max k0 ((bMax - 1) * blkSize + 1) else max k0 (blk1End + 1)
  set Reff : ℕ → ℝ := fun m => if loAct ≤ m then max 0 (g m) else 0
  have huBin_ge8 : ∀ m ∈ Finset.Icc k0 kmax, 8 ≤ uBin m := by
    intro m hm; have hm' := Finset.mem_Icc.mp hm
    have hr8 : (8 : ℝ) ≤ rLo m := by
      dsimp [rLo]; rw [le_div_iff₀ hfsiRR]; exact_mod_cast (show 8 * fsiR ≤ m - 1 by lia)
    dsimp [uBin]; split_ifs with hlt
    · have hbd := hksplit_bd m hm'.1 (by lia); linarith
    · exact hr8
  have huBin_le_bSub : ∀ m ∈ Finset.Icc k0 kmax, uBin m ≤ bSubQR - rLo m := by
    intro m hm; have hm' := Finset.mem_Icc.mp hm
    have h2m_lt : 2 * rLo m < bSubQR := by
      have hle : rLo m ≤ rLo kmax := div_le_div_of_nonneg_right (by exact_mod_cast (show m - 1 ≤ kmax - 1 by lia)) hfsiRR.le
      linarith
    dsimp [uBin]; split_ifs with hlt
    · have hab_le : aSubR ≤ bSubQR := by
        dsimp [aSubR, bSubQR]
        have hj_le : ((j - 1 : ℕ) : ℝ) / (fsiQ : ℝ) ≤ (j : ℝ) / (fsiQ : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (show j - 1 ≤ j by lia)) hfsiQR.le
        linarith
      have hr_le : rLo m ≤ rHi m := div_le_div_of_nonneg_right (by exact_mod_cast (show m - 1 ≤ m by lia)) hfsiRR.le
      linarith
    · linarith
  have hg_le_actual : ∀ m ∈ Finset.Icc k0 kmax, ∀ t : ℝ, rLo m ≤ t → t ≤ bSubQR - rLo m →
      g m ≤ (if isLin then Real.exp (-(2 * (t - rLo m))) * normPrimePowerReal 1 (rLo m)
             else h4fR * (Real.exp (-(2 * (t - rLo m))) * normPrimePowerReal 1 (rLo m) -
                          Real.exp (-(3 * (t - rLo m))) * normPrimePowerReal 2 (rLo m))) := by
    intro m hm t ht_lo ht_hi
    have hm' := Finset.mem_Icc.mp hm
    have hp12 := hSteps.p12_bounds m (by lia) (hm'.2.trans hkmax_lim)
    cases isLin with
    | true =>
      dsimp only [g] at hp12 ⊢; simp only [↓reduceIte] at hp12 ⊢
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hp12 (by positivity) (Real.exp_pos _).le
    | false =>
      dsimp only [g] at hp12 ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hp12 ⊢
      set x := Real.exp (-(bSubQR - 2 * rLo m))
      set y := Real.exp (-(t - rLo m))
      have hx0 : 0 ≤ x := (Real.exp_pos _).le
      have hxy : x ≤ y := Real.exp_le_exp.mpr (by linarith)
      have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h12 := hp12 (x := x) (y := y) hx0 hxy hy1
      have hactual_nn : 0 ≤ normPrimePowerReal 1 (rLo m) * y ^ 2 - normPrimePowerReal 2 (rLo m) * y ^ 3 := by
        have hy0 : 0 ≤ y := (Real.exp_pos _).le
        have hy23 : y ^ 3 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
        have hnpp21 : normPrimePowerReal 2 (rLo m) ≤ normPrimePowerReal 1 (rLo m) := by
          unfold normPrimePowerReal
          have he3 : Real.exp (3 * rLo m) = Real.exp (2 * rLo m) * Real.exp (rLo m) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [show ((2 + 1 : ℕ) : ℝ) * rLo m = 3 * rLo m by norm_num,
              show ((1 + 1 : ℕ) : ℝ) * rLo m = 2 * rLo m by norm_num, he3, ← div_div, Finset.sum_div, Finset.sum_div, Finset.sum_div]
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          have hp_le : (p : ℝ) ≤ Real.exp (rLo m) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans (Nat.floor_le (Real.exp_pos _).le)
          rw [div_right_comm, div_le_div_iff_of_pos_right (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
          rw [show (p : ℝ) ^ 2 = (p : ℝ) ^ 1 * (p : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left hp_le (by positivity)
        have hnpp2_nn : 0 ≤ normPrimePowerReal 2 (rLo m) := by unfold normPrimePowerReal; positivity
        nlinarith [sq_nonneg y]
      rw [max_eq_right hactual_nn] at h12
      have hx2 : x ^ 2 = Real.exp (-(2 * (bSubQR - 2 * rLo m))) := by
        dsimp [x]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hx3 : x ^ 3 = Real.exp (-(3 * (bSubQR - 2 * rLo m))) := by
        dsimp [x]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hy2 : y ^ 2 = Real.exp (-(2 * (t - rLo m))) := by
        dsimp [y]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hy3 : y ^ 3 = Real.exp (-(3 * (t - rLo m))) := by
        dsimp [y]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hx2, hx3, hy2, hy3] at h12
      exact mul_le_mul_of_nonneg_left (by linarith) (hh4f_nn rfl)
  have hReff_le_K : ∀ m ∈ Finset.Icc k0 kmax, Reff m ≤ K m := by
    intro m hm; have hm' := Finset.mem_Icc.mp hm
    have hK_nn : 0 ≤ K m := keptEnv_nonneg hb1 hbH4 (huBin_ge8 m hm)
    dsimp [Reff]; split_ifs
    · refine max_le hK_nn ?_
      set t0 : ℝ := bSubQR - rLo m
      have ht0_ge : rLo m ≤ t0 := by
        have hle : rLo m ≤ rLo kmax := div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right hm'.2 1) hfsiRR.le
        dsimp [t0]; linarith
      have hr8 : (8 : ℝ) ≤ rLo m := by
        have hm8 : 8 * fsiR ≤ m - 1 := Nat.le_sub_of_add_le (Nat.le_trans hkStart8 (Nat.le_trans hk0_start hm'.1))
        dsimp [rLo]; rw [le_div_iff₀ hfsiRR]; exact_mod_cast hm8
      exact ((hg_le_actual m hm t0 ht0_ge le_rfl).trans (rem_le_keptEnv hGRH hb1 hbH4 hr8 ht0_ge)).trans
        (keptEnv_anti isLin hb1 (huBin_ge8 m hm) (huBin_le_bSub m hm))
    · exact hK_nn
  -- Step 1: Reduce double sum to `binPrimeMass fsiQ j * ∑ m ∈ Icc k0 kmax, binPrimeMass fsiR m * (K m - Reff m)`.
  have hstep_sum : ∑ q ∈ swBinPrimes fsiQ j, ∑ m ∈ Finset.Icc k0 kmax, ∑ r ∈ swBinPrimes fsiR m,
      (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r ≤
      binPrimeMass fsiQ j * ∑ m ∈ Finset.Icc k0 kmax, binPrimeMass fsiR m * (K m - Reff m) := by
    have hpt : ∀ q ∈ swBinPrimes fsiQ j, ∀ m ∈ Finset.Icc k0 kmax, ∀ r ∈ swBinPrimes fsiR m,
        perQR q r ≤ K m - Reff m := by
      intro q hq m hm r hr
      have hK_sub_nn : 0 ≤ K m - Reff m := sub_nonneg.mpr (hReff_le_K m hm)
      by_cases hgt : M < (q : ℝ) * (r : ℝ) * (r : ℝ)
      · rw [(hper_le q hq m hm r hr).1 hgt]; exact hK_sub_nn
      · push Not at hgt
        have hle := (hper_le q hq m hm r hr).2 hgt
        set t := Real.log (M / ((q : ℝ) * (r : ℝ)))
        have hq_mem : Real.exp (((j - 1 : ℕ) : ℝ) / (fsiQ : ℝ)) < (q : ℝ) ∧ (q : ℝ) ≤ Real.exp ((j : ℝ) / (fsiQ : ℝ)) := by
          unfold swBinPrimes at hq
          have hj_not : ¬ j ≤ 1 := by lia
          simp only [hj_not, ↓reduceIte, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hq
          exact ⟨hq.2.2.2, (Nat.cast_le.mpr hq.1).trans (Nat.floor_le (Real.exp_pos _).le)⟩
        have hr_mem : Real.exp (rLo m) < (r : ℝ) ∧ (r : ℝ) ≤ Real.exp (rHi m) := by
          unfold swBinPrimes at hr
          have hm' := Finset.mem_Icc.mp hm
          have hm_not : ¬ m ≤ 1 := Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) (Nat.le_trans hkStart_ge2 (Nat.le_trans hk0_start hm'.1)))
          simp only [hm_not, ↓reduceIte, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hr
          exact ⟨hr.2.2.2, (Nat.cast_le.mpr hr.1).trans (Nat.floor_le (Real.exp_pos _).le)⟩
        have hq_pos : (0 : ℝ) < (q : ℝ) := (Real.exp_pos _).trans hq_mem.1
        have hr_pos : (0 : ℝ) < (r : ℝ) := (Real.exp_pos _).trans hr_mem.1
        have ht_ge_rLo : rLo m ≤ t := by
          have hr_le : (r : ℝ) ≤ M / ((q : ℝ) * (r : ℝ)) := (le_div_iff₀ (mul_pos hq_pos hr_pos)).mpr (by nlinarith)
          have := Real.log_lt_log (Real.exp_pos _) (hr_mem.1.trans_le hr_le)
          rw [Real.log_exp] at this; exact this.le
        have ht_ge_uBin : uBin m ≤ t := by
          dsimp [uBin]; split_ifs
          · have hlog_qr : Real.log ((q : ℝ) * (r : ℝ)) ≤ (j : ℝ) / (fsiQ : ℝ) + rHi m := by
              rw [Real.log_mul hq_pos.ne' hr_pos.ne']
              have h1 := (Real.log_le_log hq_pos hq_mem.2).trans_eq (Real.log_exp _)
              have h2 := (Real.log_le_log hr_pos hr_mem.2).trans_eq (Real.log_exp _)
              linarith
            have ht_eq := Real.log_div hM_pos.ne' (mul_pos hq_pos hr_pos).ne'
            dsimp [aSubR]; linarith
          · exact ht_ge_rLo
        have ht_le_bSub : t ≤ bSubQR - rLo m := by
          have hlog_qr : ((j - 1 : ℕ) : ℝ) / (fsiQ : ℝ) + rLo m < Real.log ((q : ℝ) * (r : ℝ)) := by
            rw [Real.log_mul hq_pos.ne' hr_pos.ne']
            have h1 := (Real.log_exp _).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hq_mem.1)
            have h2 := (Real.log_exp _).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hr_mem.1)
            linarith
          have ht_eq := Real.log_div hM_pos.ne' (mul_pos hq_pos hr_pos).ne'
          dsimp [bSubQR]; linarith
        have hKt : keptEnv isLin bQ.val t ≤ K m := keptEnv_anti isLin hb1 (huBin_ge8 m hm) ht_ge_uBin
        have hact_nn : 0 ≤ (if isLin then Real.exp (-(2 * (t - rLo m))) * normPrimePowerReal 1 (rLo m)
            else h4fR * (Real.exp (-(2 * (t - rLo m))) * normPrimePowerReal 1 (rLo m) -
                         Real.exp (-(3 * (t - rLo m))) * normPrimePowerReal 2 (rLo m))) := by
          cases isLin with
          | true => simp only [↓reduceIte]; exact mul_nonneg (Real.exp_pos _).le (by unfold normPrimePowerReal; positivity)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; refine mul_nonneg (hh4f_nn rfl) ?_
            set y := Real.exp (-(t - rLo m))
            have hy0 : 0 ≤ y := (Real.exp_pos _).le; have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hy2 : Real.exp (-(2 * (t - rLo m))) = y ^ 2 := by dsimp [y]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            have hy3 : Real.exp (-(3 * (t - rLo m))) = y ^ 3 := by dsimp [y]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            rw [hy2, hy3]
            have hnpp21 : normPrimePowerReal 2 (rLo m) ≤ normPrimePowerReal 1 (rLo m) := by
              unfold normPrimePowerReal
              have he3 : Real.exp (3 * rLo m) = Real.exp (2 * rLo m) * Real.exp (rLo m) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [show ((2 + 1 : ℕ) : ℝ) * rLo m = 3 * rLo m by norm_num,
                  show ((1 + 1 : ℕ) : ℝ) * rLo m = 2 * rLo m by norm_num, he3, ← div_div, Finset.sum_div, Finset.sum_div, Finset.sum_div]
              refine Finset.sum_le_sum fun p hp => ?_
              have hp' := Finset.mem_filter.mp hp
              have hp_le : (p : ℝ) ≤ Real.exp (rLo m) :=
                (Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans (Nat.floor_le (Real.exp_pos _).le)
              rw [div_right_comm, div_le_div_iff_of_pos_right (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
              rw [show (p : ℝ) ^ 2 = (p : ℝ) ^ 1 * (p : ℝ) by ring]
              exact mul_le_mul_of_nonneg_left hp_le (by positivity)
            have hnpp2_nn : 0 ≤ normPrimePowerReal 2 (rLo m) := by unfold normPrimePowerReal; positivity
            apply sub_nonneg.mpr
            calc y ^ 3 * normPrimePowerReal 2 (rLo m)
                ≤ y ^ 2 * normPrimePowerReal 2 (rLo m) :=
                  mul_le_mul_of_nonneg_right (by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg y) hy1) hnpp2_nn
              _ ≤ _ := mul_le_mul_of_nonneg_left hnpp21 (sq_nonneg y)
        have hReff_le_act : Reff m ≤ (if isLin then Real.exp (-(2 * (t - rLo m))) * normPrimePowerReal 1 (rLo m)
            else h4fR * (Real.exp (-(2 * (t - rLo m))) * normPrimePowerReal 1 (rLo m) -
                         Real.exp (-(3 * (t - rLo m))) * normPrimePowerReal 2 (rLo m))) := by
          by_cases hmact : loAct ≤ m
          · rw [show Reff m = max 0 (g m) from ite_eq_left hmact]
            exact max_le hact_nn (hg_le_actual m hm t ht_ge_rLo ht_le_bSub)
          · rw [show Reff m = 0 from ite_eq_right hmact]
            exact hact_nn


        dsimp only [h4fR] at hReff_le_act; linarith
    have hq_step : ∀ q ∈ swBinPrimes fsiQ j,
        ∑ m ∈ Finset.Icc k0 kmax, ∑ r ∈ swBinPrimes fsiR m, (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r ≤
        (1 / (q : ℝ)) * ∑ m ∈ Finset.Icc k0 kmax, binPrimeMass fsiR m * (K m - Reff m) := by
      intro q hq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
      unfold binPrimeMass; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      rw [show (1 : ℝ) / ((q : ℝ) * (r : ℝ)) = (1 / (q : ℝ)) * (1 / (r : ℝ)) by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpt q hq m hm r hr) (by positivity)) (by positivity)
    calc ∑ q ∈ swBinPrimes fsiQ j, ∑ m ∈ Finset.Icc k0 kmax, ∑ r ∈ swBinPrimes fsiR m,
          (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r
        ≤ ∑ q ∈ swBinPrimes fsiQ j, (1 / (q : ℝ)) * ∑ m ∈ Finset.Icc k0 kmax, binPrimeMass fsiR m * (K m - Reff m) :=
          Finset.sum_le_sum hq_step
      _ = binPrimeMass fsiQ j * ∑ m ∈ Finset.Icc k0 kmax, binPrimeMass fsiR m * (K m - Reff m) := by
          unfold binPrimeMass; rw [← Finset.sum_mul]
  refine hstep_sum.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => by positivity))
  -- Step 2: `∑_{Icc k0 kmax} binSurrMass fsiR m * K m ≤ (kept1 + kept2) / S18N`.
  have hkept_surr : ∑ m ∈ Finset.Icc k0 kmax, binSurrMass fsiR m * K m ≤ ((kept1 + kept2 : ℕ) : ℝ) / (S18N : ℝ) := by
    have hsplit : Finset.Icc k0 kmax = Finset.Ioc (k0 - 1) (ksplit - 1) ∪ Finset.Ioc (ksplit - 1) kmax := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; lia
    have hdisj : Disjoint (Finset.Ioc (k0 - 1) (ksplit - 1)) (Finset.Ioc (ksplit - 1) kmax) :=
      Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_Ioc] at h1 h2; lia
    rw [hsplit, Finset.sum_union hdisj]
    have h2_le : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m * K m ≤ (kept2 : ℝ) / (S18N : ℝ) := by
      by_cases hlt : k0 < ksplit
      · have hcongr : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m * K m =
            ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
              binSurrMass fsiR m * keptEnv isLin bQ.val (aSubR - (m : ℝ) / (fsiR : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < ksplit := by have := (Finset.mem_Ioc.mp hm).2; lia
          dsimp [K, uBin]; simp only [hmlt, ↓reduceIte, rHi]
        rw [hcongr]
        have hkSp_eq : kSp = ksplit - 1 := hkSp_hi.2 hlt
        dsimp only [kept2]; simp only [hlt, ↓reduceIte]
        have h := kept2_sound hPre hSteps hfsiQ hfsiR haW hbW hyW hb1 hy8 hzf hyfR hj_ge hk0_yf
          hk0_start hlt (by lia) hkStart_ge2 hksplit_bd hexp1
        dsimp only at h
        rw [show rowSp = rowAtRev kLim revRows (ksplit - 1) by dsimp only [rowSp]; rw [hkSp_eq]]
        exact h
      · have hemp : Finset.Ioc (k0 - 1) (ksplit - 1) = ∅ := by
          ext m; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; lia
        rw [hemp, Finset.sum_empty]; positivity
    have h1_le : ∑ m ∈ Finset.Ioc (ksplit - 1) kmax, binSurrMass fsiR m * K m ≤ (kept1 : ℝ) / (S18N : ℝ) := by
      by_cases hle : ksplit ≤ kmax
      · have hcongr : ∑ m ∈ Finset.Ioc (ksplit - 1) kmax, binSurrMass fsiR m * K m =
            ∑ m ∈ Finset.Ioc (ksplit - 1) kmax,
              binSurrMass fsiR m * keptEnv isLin bQ.val (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmnlt : ¬ m < ksplit := by have := (Finset.mem_Ioc.mp hm).1; lia
          dsimp [K, uBin]; simp only [hmnlt, ↓reduceIte, rLo]
        rw [hcongr]
        dsimp only [kept1]; simp only [hle, ↓reduceIte]
        exact kept1_sound hSteps hQuadEnv hfsiR hkStart8 hb1 hbH4 hPre.invBHi_ge hPre.invBLo_le
          hkSp_lo hkSp_hi.1 hle hkmax_lim
      · have hemp : Finset.Ioc (ksplit - 1) kmax = ∅ := by
          ext m; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; lia
        rw [hemp, Finset.sum_empty]; positivity
    push_cast; rw [add_div]; linarith
  -- Step 3: `(remTot : ℝ) / S18N ≤ ∑_{Icc k0 kmax} binSurrMass fsiR m * Reff m`.
  have hrem_surr : (remTot : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Icc k0 kmax, binSurrMass fsiR m * Reff m := by
    have hblk_sound : ∀ (bIdx loB hiB e2Lo e3Hi : ℕ) (rLoPrev rHi : RRow),
        k0 ≤ loB → loB ≤ hiB → hiB ≤ kmax →
        bIdx * blkSize + 1 ≤ loB → hiB ≤ (bIdx + 1) * blkSize →
        rLoPrev = rowAtRev kLim revRows (loB - 1) → rHi = rowAtRev kLim revRows hiB →
        let d := bSubQR - 4 * (bIdx : ℝ)
        (e2Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * d)) →
        (e2Lo ≠ 0 → isLin = false → Real.exp (-(3 * d)) ≤ (e3Hi : ℝ) / (S18N : ℝ)) →
        (evalBlockRemFromExp isLin bIdx blkSize kStart loB hiB rLoPrev rHi e2Lo e3Hi h4fLo h4fHi : ℝ) / (S18N : ℝ) ≤
          ∑ m ∈ Finset.Icc loB hiB, binSurrMass fsiR m * max 0 (g m) := by
      intro bIdx loB hiB e2Lo e3Hi rLoPrev rHi hlo_k0 hlohi hhi_max hlo_b hhi_b hrLoP hrHi d he2 he3
      have hbr := hSteps.blk_range (bIdx := bIdx) (loK := loB) (hiK := hiB)
        (by lia) hlohi (hhi_max.trans hkmax_lim) hlo_b hhi_b
      set S1 : ℝ := ∑ m ∈ Finset.Icc loB hiB,
        binSurrMass fsiR m * Real.exp (4 * (rLo m - 2 * (bIdx : ℝ))) * (((rowAtRev kLim revRows m).p1LoAt : ℝ) / (S18N : ℝ))
      set S2 : ℝ := ∑ m ∈ Finset.Icc loB hiB,
        binSurrMass fsiR m * Real.exp (6 * (rLo m - 2 * (bIdx : ℝ))) * (((rowAtRev kLim revRows m).p2HiAt : ℝ) / (S18N : ℝ))
      have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun m hm =>
        mul_nonneg (mul_nonneg (binSurrMass_nonneg (by have := (Finset.mem_Icc.mp hm).1; lia)) (Real.exp_pos _).le) (by positivity)
      have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun m hm =>
        mul_nonneg (mul_nonneg (binSurrMass_nonneg (by have := (Finset.mem_Icc.mp hm).1; lia)) (Real.exp_pos _).le) (by positivity)
      rw [hrLoP, hrHi]
      cases isLin with
      | true =>
        refine (evalBlockRemFromExp_lin_sound (d := d) hS1_nn he2 (fun _ => hbr.1)).trans ?_
        dsimp only [S1]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
        have hbm : 0 ≤ binSurrMass fsiR m := binSurrMass_nonneg (by have := (Finset.mem_Icc.mp hm).1; lia)
        have hexp : Real.exp (-(2 * (bSubQR - 4 * (bIdx : ℝ)))) * Real.exp (4 * (rLo m - 2 * (bIdx : ℝ))) =
            Real.exp (-(2 * (bSubQR - 2 * rLo m))) := by rw [← Real.exp_add]; congr 1; ring
        have hrew : Real.exp (-(2 * d)) * (binSurrMass fsiR m * Real.exp (4 * (rLo m - 2 * (bIdx : ℝ))) *
            (((rowAtRev kLim revRows m).p1LoAt : ℝ) / (S18N : ℝ))) = binSurrMass fsiR m * g m := by
          dsimp [g, d]
          calc Real.exp (-(2 * (bSubQR - 4 * (bIdx : ℝ)))) *
                (binSurrMass fsiR m * Real.exp (4 * (rLo m - 2 * (bIdx : ℝ))) * (((rowAtRev kLim revRows m).p1LoAt : ℝ) / (S18N : ℝ)))
              = binSurrMass fsiR m * ((Real.exp (-(2 * (bSubQR - 4 * (bIdx : ℝ)))) * Real.exp (4 * (rLo m - 2 * (bIdx : ℝ)))) *
                (((rowAtRev kLim revRows m).p1LoAt : ℝ) / (S18N : ℝ))) := by ring
            _ = _ := by rw [hexp]
        rw [hrew]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hbm
      | false =>
        refine (evalBlockRemFromExp_quad_sound (d := d) (h4f := h4fR) (hh4f_nn rfl) hS1_nn hS2_nn
          (hPre.h4fLo_le rfl) (hPre.h4fHi_ge rfl) he2 (fun hne => he3 hne rfl) (fun _ => hbr.1) (fun _ => hbr.2 rfl)).trans ?_
        refine max_le (Finset.sum_nonneg fun m hm => mul_nonneg (binSurrMass_nonneg (by have := (Finset.mem_Icc.mp hm).1; lia)) (le_max_left _ _)) ?_
        have hrew : h4fR * (Real.exp (-(2 * d)) * S1 - Real.exp (-(3 * d)) * S2) =
            ∑ m ∈ Finset.Icc loB hiB, binSurrMass fsiR m * g m := by
          dsimp only [S1, S2]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [g, d]
          have hexp2 : Real.exp (-(2 * (bSubQR - 4 * (bIdx : ℝ)))) * Real.exp (4 * (rLo m - 2 * (bIdx : ℝ))) =
              Real.exp (-(2 * (bSubQR - 2 * rLo m))) := by rw [← Real.exp_add]; congr 1; ring
          have hexp3 : Real.exp (-(3 * (bSubQR - 4 * (bIdx : ℝ)))) * Real.exp (6 * (rLo m - 2 * (bIdx : ℝ))) =
              Real.exp (-(3 * (bSubQR - 2 * rLo m))) := by rw [← Real.exp_add]; congr 1; ring
          calc h4fR * (Real.exp (-(2 * (bSubQR - 4 * (bIdx : ℝ)))) *
                  (binSurrMass fsiR m * Real.exp (4 * (rLo m - 2 * (bIdx : ℝ))) * (((rowAtRev kLim revRows m).p1LoAt : ℝ) / (S18N : ℝ))) -
                Real.exp (-(3 * (bSubQR - 4 * (bIdx : ℝ)))) *
                  (binSurrMass fsiR m * Real.exp (6 * (rLo m - 2 * (bIdx : ℝ))) * (((rowAtRev kLim revRows m).p2HiAt : ℝ) / (S18N : ℝ))))
              = binSurrMass fsiR m * (h4fR *
                ((Real.exp (-(2 * (bSubQR - 4 * (bIdx : ℝ)))) * Real.exp (4 * (rLo m - 2 * (bIdx : ℝ)))) * (((rowAtRev kLim revRows m).p1LoAt : ℝ) / (S18N : ℝ)) -
                 (Real.exp (-(3 * (bSubQR - 4 * (bIdx : ℝ)))) * Real.exp (6 * (rLo m - 2 * (bIdx : ℝ)))) * (((rowAtRev kLim revRows m).p2HiAt : ℝ) / (S18N : ℝ)))) := by ring
            _ = _ := by rw [hexp2, hexp3]
        rw [hrew]
        exact Finset.sum_le_sum fun m hm =>
          mul_le_mul_of_nonneg_left (le_max_right _ _) (binSurrMass_nonneg (by have := (Finset.mem_Icc.mp hm).1; lia))
    have hd1_nn : 0 ≤ bSubQR - 4 * (bMax : ℝ) := by
      have hbM : bMax * blkSize ≤ kmax - 1 := Nat.div_mul_le_self (kmax - 1) blkSize
      have hbM_R : 2 * (bMax : ℝ) ≤ rLo kmax := by
        dsimp [rLo]; rw [le_div_iff₀ hfsiRR]
        have : 2 * bMax * fsiR ≤ kmax - 1 := by dsimp [blkSize] at hbM; lia
        exact_mod_cast this
      linarith
    have hblkSt1' : RemBlkExpValid isLin bMax bSubQR blkSt1 := by simpa only [hbSubR_eq] using hblkSt1
    have hst1 := hblkSt1'.2.1.1 hd1_nn
    have hrem1_le : (rem1 : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Icc loB1 kmax, binSurrMass fsiR m * max 0 (g m) := by
      have hlo1_hi : loB1 ≤ kmax := by dsimp [loB1, blk1End, bMax]; have := Nat.div_mul_le_self (kmax - 1) blkSize; lia
      have hkmax_hi : kmax ≤ (bMax + 1) * blkSize := by
        dsimp [bMax]; have hlt := Nat.lt_div_mul_add (a := kmax - 1) (show 0 < blkSize by dsimp [blkSize]; lia); lia
      have hrP1 : rLoPrev1 = rowAtRev kLim revRows (loB1 - 1) := by
        dsimp [rLoPrev1, loB1, row0, rowBlk1]; split_ifs <;> (congr 1; lia)
      exact hblk_sound bMax loB1 kmax blkSt1.e2Lo1 blkSt1.e3Hi1 rLoPrev1 rowMax
        (le_max_left _ _) hlo1_hi le_rfl (le_max_right _ _) hkmax_hi hrP1 rfl hst1.1 hst1.2.1
    by_cases h0act : hasBlk0 = true
    · have hbMax_pos : bMax > 0 := by dsimp [hasBlk0] at h0act; simp only [Bool.and_eq_true, decide_eq_true_eq] at h0act; exact h0act.1
      have hk0_le_b1 : k0 ≤ blk1End := by dsimp [hasBlk0] at h0act; simp only [Bool.and_eq_true, decide_eq_true_eq] at h0act; exact h0act.2
      have hd0_nn : 0 ≤ bSubQR - 4 * ((bMax - 1 : ℕ) : ℝ) := by
        have hle : ((bMax - 1 : ℕ) : ℝ) ≤ (bMax : ℝ) := by exact_mod_cast (show bMax - 1 ≤ bMax by lia)
        linarith
      have hst0_all := hblkSt1'.2.2; simp only [hbMax_pos, ↓reduceIte] at hst0_all
      have hst0 := hst0_all.1 hd0_nn
      set blk0Start := (bMax - 1) * blkSize
      set loB0 := max k0 (blk0Start + 1)
      have hlo0_hi : loB0 ≤ blk1End := by
        dsimp [loB0, blk0Start, blk1End]
        have h1 : (bMax - 1) * blkSize + blkSize = bMax * blkSize := by rw [← Nat.succ_mul, show (bMax - 1).succ = bMax by omega]
        have hblk_pos : 0 < blkSize := by dsimp [blkSize]; lia
        lia
      have hrem0_le : (rem0 : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Icc loB0 blk1End, binSurrMass fsiR m * max 0 (g m) := by
        dsimp only [rem0]; simp only [hbMax_pos, hk0_le_b1, decide_true, Bool.and_self, ↓reduceIte]
        have hrP0 : (if k0 > blk0Start + 1 then row0 else rowAtRev kLim revRows blk0Start) = rowAtRev kLim revRows (loB0 - 1) := by
          dsimp [loB0, row0]; split_ifs <;> (congr 1; lia)
        exact hblk_sound (bMax - 1) loB0 blk1End blkSt1.e2Lo0 blkSt1.e3Hi0
          (if k0 > blk0Start + 1 then row0 else rowAtRev kLim revRows blk0Start) rowBlk1
          (le_max_left _ _) hlo0_hi (by dsimp [blk1End, bMax]; have := Nat.div_mul_le_self (kmax - 1) blkSize; lia)
          (le_max_right _ _) (by dsimp [blk1End]; rw [Nat.sub_add_cancel hbMax_pos]) hrP0 rfl hst0.1 hst0.2
      have hlo1_eq : loB1 = blk1End + 1 := by dsimp [loB1]; lia
      have hloAct_eq : loAct = loB0 := by dsimp [loAct, loB0, blk0Start]; simp only [h0act, ↓reduceIte]
      have hunion : Finset.Icc loB0 kmax = Finset.Icc loB0 blk1End ∪ Finset.Icc loB1 kmax := by
        have he : blk1End ≤ kmax := (Nat.div_mul_le_self (kmax - 1) blkSize).trans (Nat.sub_le _ _)
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc loB0 blk1End) (Finset.Icc loB1 kmax) :=
        Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; lia
      have hsum_act : ∑ m ∈ Finset.Icc loB0 kmax, binSurrMass fsiR m * max 0 (g m) ≤
          ∑ m ∈ Finset.Icc k0 kmax, binSurrMass fsiR m * Reff m := by
        have hsub : Finset.Icc loB0 kmax ⊆ Finset.Icc k0 kmax := fun m hm => by
          simp only [Finset.mem_Icc] at hm ⊢; exact ⟨(le_max_left _ _).trans hm.1, hm.2⟩
        trans ∑ m ∈ Finset.Icc loB0 kmax, binSurrMass fsiR m * Reff m
        · exact le_of_eq (Finset.sum_congr rfl fun m hm => by
            rw [show Reff m = max 0 (g m) from ite_eq_left (hloAct_eq ▸ (Finset.mem_Icc.mp hm).1)])
        · apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro m hm _
          have hm2 : 2 ≤ m := hkStart_ge2.trans (hk0_start.trans (Finset.mem_Icc.mp hm).1)
          exact mul_nonneg (binSurrMass_nonneg hm2) (by dsimp only [Reff]; split <;> first | exact le_max_left _ _ | exact le_rfl)


      dsimp only [remTot]; push_cast; rw [add_div]
      calc (rem1 : ℝ) / (S18N : ℝ) + (rem0 : ℝ) / (S18N : ℝ)
          ≤ (∑ m ∈ Finset.Icc loB1 kmax, binSurrMass fsiR m * max 0 (g m)) +
            ∑ m ∈ Finset.Icc loB0 blk1End, binSurrMass fsiR m * max 0 (g m) := add_le_add hrem1_le hrem0_le
        _ = ∑ m ∈ Finset.Icc loB0 kmax, binSurrMass fsiR m * max 0 (g m) := by rw [hunion, Finset.sum_union hdisj, add_comm]
        _ ≤ ∑ m ∈ Finset.Icc k0 kmax, binSurrMass fsiR m * Reff m := hsum_act
    · have h0false : hasBlk0 = false := Bool.eq_false_iff.mpr h0act
      have hrem0_zero : rem0 = 0 := by dsimp only [rem0]; have : (decide (bMax > 0) && decide (k0 ≤ blk1End)) = false := h0false; simp [this]
      have hloAct_eq : loAct = loB1 := by dsimp [loAct, loB1]; simp only [h0false, Bool.false_eq_true, ↓reduceIte]
      have hsum_act : ∑ m ∈ Finset.Icc loB1 kmax, binSurrMass fsiR m * max 0 (g m) ≤
          ∑ m ∈ Finset.Icc k0 kmax, binSurrMass fsiR m * Reff m := by
        have hsub : Finset.Icc loB1 kmax ⊆ Finset.Icc k0 kmax := fun m hm => by
          simp only [Finset.mem_Icc] at hm ⊢; exact ⟨(le_max_left _ _).trans hm.1, hm.2⟩
        trans ∑ m ∈ Finset.Icc loB1 kmax, binSurrMass fsiR m * Reff m
        · exact le_of_eq (Finset.sum_congr rfl fun m hm => by
            rw [show Reff m = max 0 (g m) from ite_eq_left (hloAct_eq ▸ (Finset.mem_Icc.mp hm).1)])
        · apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro m hm _
          have hm2 : 2 ≤ m := hkStart_ge2.trans (hk0_start.trans (Finset.mem_Icc.mp hm).1)
          exact mul_nonneg (binSurrMass_nonneg hm2) (by dsimp only [Reff]; split <;> first | exact le_max_left _ _ | exact le_rfl)


      dsimp only [remTot]; rw [hrem0_zero, Nat.add_zero]; exact hrem1_le.trans hsum_act
  have hremTot_le_kept : remTot ≤ kept1 + kept2 := by
    have h1 : (remTot : ℝ) / (S18N : ℝ) ≤ ((kept1 + kept2 : ℕ) : ℝ) / (S18N : ℝ) :=
      hrem_surr.trans ((Finset.sum_le_sum fun m hm =>
        mul_le_mul_of_nonneg_left (hReff_le_K m hm) (binSurrMass_nonneg (by have := (Finset.mem_Icc.mp hm).1; lia))).trans hkept_surr)
    have h2 : (remTot : ℝ) ≤ ((kept1 + kept2 : ℕ) : ℝ) := by rwa [div_le_div_iff_of_pos_right hS] at h1
    exact_mod_cast h2
  -- Step 4: Split at `19 * fsiR`.
  have hsplit_19 : ∑ m ∈ Finset.Icc k0 kmax, binPrimeMass fsiR m * (K m - Reff m) ≤
      (∑ m ∈ Finset.Icc k0 kmax, binSurrMass fsiR m * (K m - Reff m)) +
      (if kA0 ≤ kmax then
        (∑ m ∈ Finset.Icc kA0 kmax, K m * (binVonMangoldtMass fsiR m - binLogMass m)) +
        (∑ m ∈ Finset.Icc kA0 kmax, Reff m * (binLogMass m - binVonMangoldtMass fsiR m))
       else 0) := by
    by_cases hA : kA0 ≤ kmax
    · simp only [hA, ↓reduceIte]
      have hpart : Finset.Icc k0 kmax = Finset.Ico k0 kA0 ∪ Finset.Icc kA0 kmax := by
        have hl : k0 ≤ kA0 := le_max_left _ _
        ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico k0 kA0) (Finset.Icc kA0 kmax) :=
        Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; lia
      rw [hpart, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have hlo_part : ∑ m ∈ Finset.Ico k0 kA0, binPrimeMass fsiR m * (K m - Reff m) ≤
          ∑ m ∈ Finset.Ico k0 kA0, binSurrMass fsiR m * (K m - Reff m) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' := Finset.mem_Ico.mp hm
        exact mul_le_mul_of_nonneg_right (binPrimeMass_le_binSurrMass_of_le hfsiR hr128 (by lia) (by dsimp [kA0] at hm'; lia))
          (sub_nonneg.mpr (hReff_le_K m (Finset.mem_Icc.mpr ⟨hm'.1, by lia⟩)))
      have hhi_part : ∑ m ∈ Finset.Icc kA0 kmax, binPrimeMass fsiR m * (K m - Reff m) ≤
          (∑ m ∈ Finset.Icc kA0 kmax, binSurrMass fsiR m * (K m - Reff m)) +
          (∑ m ∈ Finset.Icc kA0 kmax, K m * (binVonMangoldtMass fsiR m - binLogMass m)) +
          (∑ m ∈ Finset.Icc kA0 kmax, Reff m * (binLogMass m - binVonMangoldtMass fsiR m)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' := Finset.mem_Icc.mp hm
        have hm_gt19 : ¬ m ≤ 19 * fsiR := by dsimp [kA0] at hm'; lia
        have hsurr : binSurrMass fsiR m = binLogMass m := by unfold binSurrMass; simp [hm_gt19]
        have h1 := mul_le_mul_of_nonneg_right (binPrimeMass_le_binVonMangoldtMass (fsi := fsiR) (k := m) (by omega))
          (sub_nonneg.mpr (hReff_le_K m (Finset.mem_Icc.mpr ⟨(le_max_left _ _).trans hm'.1, hm'.2⟩)))
        rw [hsurr]; linarith
      linarith
    · simp only [hA, ↓reduceIte, add_zero]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := Finset.mem_Icc.mp hm
      exact mul_le_mul_of_nonneg_right (binPrimeMass_le_binSurrMass_of_le hfsiR hr128 (by lia) (by dsimp [kA0] at hA; lia))
        (sub_nonneg.mpr (hReff_le_K m hm))
  clear_value kept1 kept2 rem1 rem0 remTot
  -- Step 5: Abel error bound.
  have habel_le : (if kA0 ≤ kmax then
        (∑ m ∈ Finset.Icc kA0 kmax, K m * (binVonMangoldtMass fsiR m - binLogMass m)) +
        (∑ m ∈ Finset.Icc kA0 kmax, Reff m * (binLogMass m - binVonMangoldtMass fsiR m))
       else 0) ≤ (abelErrR : ℝ) / (S18N : ℝ) := by
    by_cases hA : kA0 ≤ kmax
    · simp only [hA, ↓reduceIte]
      dsimp only [abelErrR]; simp only [hA, ↓reduceIte]
      have hkA0_19 : 19 * fsiR < kA0 := by dsimp [kA0]; lia
      set rA1Lo18 := (kmax * S18N) / fsiR
      set dlt := if j ≤ yf then abelDeltaFromPre18 t1_yf tail_yf rA1Lo18 rowMax.eHalfKLo
                 else abelDeltaHi18 ⟨(kA0 - 1 : ℤ), fsiR⟩ ⟨(kmax : ℤ), fsiR⟩
      set Δ : ℝ := abelDeltaReal (rLo kA0) (rHi kmax)
      have hΔ_nn : 0 ≤ Δ := abelDeltaReal_nonneg
        (div_pos (by exact_mod_cast (show 0 < kA0 - 1 by lia)) hfsiRR)
        (div_le_div_of_nonneg_right (by exact_mod_cast (show kA0 - 1 ≤ kmax by lia)) hfsiRR.le)
      have hdlt_ge : Δ ≤ (dlt : ℝ) / (S18N : ℝ) := by
        dsimp only [dlt]
        by_cases hjy : j ≤ yf
        · simp only [hjy, ↓reduceIte]
          have hkA0_eq : kA0 = max (yfR + 1) (19 * fsiR + 1) := by dsimp [kA0]; rw [hk0_eq]; simp [hjy]
          have ht1 := hPre.t1_yf_ge; rw [← hkA0_eq] at ht1
          have htail := hPre.tail_yf_ge; rw [← hkA0_eq] at htail
          have hvLo : (rA1Lo18 : ℝ) / (S18N : ℝ) ≤ rHi kmax := by
            dsimp [rA1Lo18, rHi]
            have h1 := div_le_div_of_nonneg_right (floorDivN_le (kmax * S18N) hfsiR) hS.le
            refine h1.trans (le_of_eq ?_); push_cast; field_simp [hS.ne', hfsiRR.ne']
          have heV : (rowMax.eHalfKLo : ℝ) / (S18N : ℝ) ≤ Real.exp (-(rHi kmax / 2)) := by
            have h := hSteps.eHalfKLo_le kmax (by lia) hkmax_lim
            have harg : -((kmax : ℝ) / (fsiR : ℝ)) / 2 = -(rHi kmax / 2) := by dsimp [rHi]; ring
            rwa [harg] at h
          exact abelDeltaFromPre18_sound ht1 htail hvLo heV
        · simp only [hjy, ↓reduceIte]
          set uQ : RatQ := ⟨(kA0 - 1 : ℤ), fsiR⟩
          set vQ : RatQ := ⟨(kmax : ℤ), fsiR⟩
          have huPos : uQ.isPos = true := RatQ.isPos_iff.mpr ⟨by dsimp [uQ]; lia, hfsiR⟩
          have hvPos : vQ.isPos = true := RatQ.isPos_iff.mpr ⟨by dsimp [vQ]; lia, hfsiR⟩
          have hkmax_bd : kmax ≤ 5002 * fsiR := by
            have hbSub_le : bSubQR ≤ bQ.val := by dsimp [bSubQR]; linarith [show (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / (fsiQ : ℝ) by positivity]
            have hr_lt : ((kmax - 1 : ℕ) : ℝ) / (fsiR : ℝ) < 5001 := by linarith
            have hlt' : ((kmax - 1 : ℕ) : ℝ) < 5001 * (fsiR : ℝ) := (div_lt_iff₀ hfsiRR).mp hr_lt
            have hltN : kmax - 1 < 5001 * fsiR := by exact_mod_cast hlt'
            lia
          have hvSmall : 16 * vQ.num.toNat ≤ (2 * vQ.den) * 2 ^ 64 := by
            dsimp [vQ]
            have : 16 * kmax ≤ 16 * (5002 * fsiR) := Nat.mul_le_mul_left 16 hkmax_bd; lia
          have h := abelDeltaHi18_sound huPos hvPos hvSmall
          have huV : uQ.val = rLo kA0 := by
            dsimp [uQ, rLo]; unfold RatQ.val; dsimp only; rw [Nat.cast_sub (by lia)]; push_cast; rfl
          have hvV : vQ.val = rHi kmax := by dsimp [vQ, rHi]; unfold RatQ.val; rfl
          rwa [huV, hvV] at h
      set aSubLo18 : ℕ := match aSubNum with | .ofNat aN => (aN * S18N) / aDenF | .negSucc _ => 0
      set pair := if ksplit ≤ kA0 then (1, ((kA0 - 1) * S18N) / fsiR)
                  else if ksplit > kmax then (2, aSubLo18 - ceilDivN (kmax * S18N) fsiR)
                  else (2, min (((ksplit - 1) * S18N) / fsiR) (aSubLo18 - ceilDivN ((ksplit - 1) * S18N) fsiR))
      set facTV := pair.1
      set uPeakLo18 := pair.2
      set vPeak := keptBoundNat18 Ai isLin expAtUmin18 uPeakLo18
      have haSubLo_spec : kA0 < ksplit →
          (aSubLo18 : ℝ) / (S18N : ℝ) ≤ aSubR ∧ aSubR - 1 / (S18N : ℝ) < (aSubLo18 : ℝ) / (S18N : ℝ) := by
        intro hlt
        cases hEq : aSubNum with
        | negSucc _ => have hks_eq : ksplit = k0 := by dsimp [ksplit]; rw [hEq]
                       have : k0 ≤ kA0 := le_max_left _ _; lia
        | ofNat aN =>
          have haDenF_pos : 0 < aDenF := Nat.mul_pos haW hfsiQ
          have haSub_eq : (aN : ℝ) / (aDenF : ℝ) = aSubR := by
            have : (aSubNum : ℝ) / (aDenF : ℝ) = aSubR := by
              dsimp [aSubNum, aDenF, aSubR]; unfold RatQ.val; push_cast
              field_simp [(Nat.cast_pos.mpr haW).ne', hfsiQR.ne']
            rw [← this, hEq]; rfl
          dsimp only [aSubLo18]; rw [hEq, ← haSub_eq]
          constructor
          · have h1 := div_le_div_of_nonneg_right (floorDivN_le (aN * S18N) haDenF_pos) hS.le
            refine h1.trans (le_of_eq ?_); push_cast; field_simp [hS.ne', (Nat.cast_pos.mpr haDenF_pos).ne']
          · have h1 : aN * S18N < ((aN * S18N) / aDenF + 1) * aDenF := by
              exact (Nat.lt_mul_div_succ (aN * S18N) haDenF_pos).trans_eq (Nat.mul_comm _ _)
            have h1R : (aN : ℝ) * (S18N : ℝ) < (((aN * S18N) / aDenF : ℕ) : ℝ) * (aDenF : ℝ) + (aDenF : ℝ) := by
              have : ((aN * S18N : ℕ) : ℝ) < ((((aN * S18N) / aDenF + 1) * aDenF : ℕ) : ℝ) := by exact_mod_cast h1
              push_cast at this; linarith
            have haR : (0 : ℝ) < (aDenF : ℝ) := Nat.cast_pos.mpr haDenF_pos
            rw [sub_lt_iff_lt_add, ← add_div, div_lt_div_iff₀ haR hS]; linarith
      have hK_abel : ∑ m ∈ Finset.Icc kA0 kmax, K m * (binVonMangoldtMass fsiR m - binLogMass m) ≤
          (mulHiN (facTV * vPeak) dlt : ℝ) / (S18N : ℝ) := by
        have hK_nn : ∀ m ∈ Finset.Icc kA0 kmax, 0 ≤ K m := fun m hm =>
          keptEnv_nonneg hb1 hbH4 (huBin_ge8 m (Finset.mem_Icc.mpr ⟨(le_max_left _ _).trans (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩))
        exact offS_kept_abel hGRH hfsiR hkA0_19 hA (le_max_left k0 _) hk0_yf hyfR hb1
          hksplit_bd haSubLo_spec hPre.keptBound_le hdlt_ge hK_nn
      set remErr : ℕ :=
        if isLin then
          let f1 := rowMax.p1LoAt
          let f0 := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 rowBlk1.p1LoAt else 0
          mulHiN (f1 + f0) dlt
        else
          let gMaxOf (rw : RRow) : ℕ := if 3 * rw.p2HiAt ≤ 2 * rw.p1LoAt then rw.p1LoAt - rw.p2HiAt else rw.p1LoAt
          let g1Max := gMaxOf rowMax
          let g0Max := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 (gMaxOf rowBlk1) else 0
          mulHiN (mulHiN h4fHi (g1Max + g0Max)) dlt
      have hR_abel : ∑ m ∈ Finset.Icc kA0 kmax, Reff m * (binLogMass m - binVonMangoldtMass fsiR m) ≤
          (remErr : ℝ) / (S18N : ℝ) := by
        exact offS_rem_abel (k0 := k0) (loAct := loAct) (bMax := bMax) (blk1End := blk1End)
          (rowBlk1 := rowBlk1) (blkSt1 := blkSt1) hGRH hSteps hfsiR
          (hk0_start.trans (le_max_left _ _)) hkA0_19 hA hkmax_lim h2kmax_lt
          hh4f_nn hPre.h4fHi_ge hdlt_ge
      change _ ≤ ((mulHiN (facTV * vPeak) dlt + remErr : ℕ) : ℝ) / (S18N : ℝ)
      rw [Nat.cast_add, add_div]
      exact add_le_add hK_abel hR_abel
    · simp only [hA, ↓reduceIte]; positivity
  -- Step 6: Combine!
  have hsurr_sub : ∑ m ∈ Finset.Icc k0 kmax, binSurrMass fsiR m * (K m - Reff m) =
      (∑ m ∈ Finset.Icc k0 kmax, binSurrMass fsiR m * K m) -
      (∑ m ∈ Finset.Icc k0 kmax, binSurrMass fsiR m * Reff m) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
  dsimp only [offS]
  rw [Nat.cast_add, add_div, Nat.cast_sub hremTot_le_kept, sub_div]
  linarith

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
