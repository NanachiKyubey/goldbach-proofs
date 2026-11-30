import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSound18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem checkEnvFast22_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {i : ℕ} {w : EnvWin} {e : SciHi × SciHi × SciHi}
    (hbd : envWinBounded w = true)
    (heTwo_lt : bltInt (expNegHi22 (2 * (w.2.1.sub w.2.2.2.1).num.toNat) (w.2.1.sub w.2.2.2.1).den) SW22 = true)
    (hok : checkEnvFast22 i w e = true) :
    ∃ c s f_c : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ 0 ≤ f_c ∧
      SciHi.MemUpper c e.1 ∧ SciHi.MemUpper s e.2.1 ∧ SciHi.MemUpper f_c e.2.2 ∧
      0 < w.2.2.2.1.toReal ∧ 0 < w.2.2.2.2.toReal ∧
      8 ≤ w.2.1.toReal - w.2.2.2.1.toReal ∧ w.2.1.toReal ≤ w.2.2.1.toReal ∧
      ∀ {N : ℕ}, 0 < N → Real.log (N : ℝ) ≤ w.1.toReal →
        ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ t : ℝ,
            ‖trapezoidPrimeSum w.2.1.toReal w.2.2.1.toReal w.2.2.2.1.toReal w.2.2.2.2.toReal N ψ t‖ ≤
              c + s * Real.log (f : ℝ) + f_c * Real.log (4 + |t|) := by
  unfold envWinBounded at hbd
  simp only [Bool.and_eq_true] at hbd
  rcases hbd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbCell_p, ha_p⟩, hb_p⟩, hwLo_p⟩, hwHi_p⟩, hlo8_b⟩, hab_b⟩, hbCell_hi⟩, ha_hi⟩, hb_hi⟩, hwLo_hi⟩, hwHi_hi⟩
  set bCell := w.1; set a := w.2.1; set b := w.2.2.1; set wLo := w.2.2.2.1; set wHi := w.2.2.2.2
  set lo := a.sub wLo; set hi := b.add wHi
  have hbCell_wf := RatQ.wf_of_isPos hbCell_p; have ha_wf := RatQ.wf_of_isPos ha_p
  have hb_wf := RatQ.wf_of_isPos hb_p; have hwLo_wf := RatQ.wf_of_isPos hwLo_p; have hwHi_wf := RatQ.wf_of_isPos hwHi_p
  have hbCell_pos := RatQ.isPos_val hbCell_p; have ha_pos := RatQ.isPos_val ha_p
  have hb_pos := RatQ.isPos_val hb_p; have hwLo_pos := RatQ.isPos_val hwLo_p; have hwHi_pos := RatQ.isPos_val hwHi_p
  have hlo_wf : lo.WF := RatQ.sub_wf a wLo
  have hlo_val : lo.val = a.val - wLo.val := RatQ.sub_val ha_wf hwLo_wf
  have hhi_wf : hi.WF := RatQ.add_wf b wHi
  have hhi_val : hi.val = b.val + wHi.val := RatQ.add_val hb_wf hwHi_wf
  have hlo8 : (8 : ℝ) ≤ lo.val := by
    have h := (RatQ.le_iff (by unfold RatQ.WF; norm_num : (⟨8, 1⟩ : RatQ).WF) hlo_wf).mp hlo8_b
    unfold RatQ.val at h; norm_num at h; exact h
  have hlo8' : (8 : ℝ) ≤ a.val - wLo.val := by linarith only [hlo8, hlo_val]
  have hlo_pos : 0 < a.val - wLo.val := by linarith only [hlo8']
  have hab : a.val ≤ b.val := (RatQ.le_iff ha_wf hb_wf).mp hab_b
  have hwi_nn : 0 ≤ windowIntegral a.val b.val wLo.val wHi.val := windowIntegral_nonneg hwLo_pos hwHi_pos hlo_pos hab
  have hb_le10k : b.val ≤ 10000 := by
    have h := (RatQ.le_iff hb_wf (by unfold RatQ.WF; norm_num : (⟨10000, 1⟩ : RatQ).WF)).mp hb_hi
    unfold RatQ.val at h; norm_num at h; exact h
  have hwHi_le10k : wHi.val ≤ 10000 := by
    have h := (RatQ.le_iff hwHi_wf (by unfold RatQ.WF; norm_num : (⟨10000, 1⟩ : RatQ).WF)).mp hwHi_hi
    unfold RatQ.val at h; norm_num at h; exact h
  have hhi_lt200 : hi.val < lo.val * ((2 ^ 200 : ℕ) : ℝ) :=
    real_lt_mul_two_pow_200_of_le (by linarith) (by norm_num : 2500 < 2 ^ 200) (by push_cast; linarith)
  obtain ⟨hlo_p, hhi_p, h2a_eq, hsec_eq, hinvA_eq, hinvB_eq, hinvAB_eq, hv1_eq, hv2_eq, hv3_eq⟩ :=
    envWin_rat_identities ha_p hb_p hwLo_p hwHi_p hlo8
  have hwi := windowIntegralHi22_sound ha_p hb_p hwLo_p hwHi_p hlo_p hab hhi_lt200
  obtain ⟨hal_p, hrad_nn, hwid_p, hal_12, hal_52, hrad_val_nn, hrad_val_hi, hwid_pos, hwid_val_hi, hm_le2,
    hend_p, hmult_p, hhalfW_p, _, _, hendLo22_pos, hend2Lo22_pos, hch_eq, hch_wid, hch_mode, hgAlpha_bd,
    hhalfW_val, hmultQ_val, hs0m_bd, hE1, hE10k⟩ := swChoice_props i
  set p := swEnvParams i
  set al := p.1; set rad := p.2.1; set wid := p.2.2.1; set m := p.2.2.2
  have hwid_wf := RatQ.wf_of_isPos hwid_p
  have hend_wf := RatQ.wf_of_isPos hend_p
  have htc_eq : swChoiceTail i = mkChoiceTailCache (swEnvChoice i) := (swChoiceTail_eq i).symm
  unfold checkEnvFast22 at hok
  set ch := swEnvChoice i; set tc := swChoiceTail i
  have houter := bool_if_false_eq_true hok
  have hm0 : ch.zkMode ≠ 0 := by
    intro h0; have hg := houter.1; simp [h0] at hg
  have hok_body := houter.2
  clear hok houter
  have hsw22_eq : (SW22 : ℝ) = (SW18 : ℝ) * 10000 := by unfold SW22 SW18; norm_num
  have h18to22 : ∀ (x : ℝ) (v : ℤ), x ≤ (v : ℝ) / (SW18 : ℝ) → x ≤ ((v * 10000 : ℤ) : ℝ) / (SW22 : ℝ) := by
    intro x v hxv; refine hxv.trans_eq ?_; push_cast; rw [hsw22_eq]; field_simp [SW18_real_pos.ne']
  have hlo_num_nn : 0 ≤ lo.num := (RatQ.num_pos_of_isPos hlo_p).le
  have hlo_nn : lo.isNonneg = true := (RatQ.isNonneg_iff).mpr ⟨hlo_num_nn, hlo_wf⟩
  set eHalfLo22 := expNegHi22 lo.num.toNat (2 * lo.den)
  set eTwoLo22 := expNegHi22 (2 * lo.num.toNat) lo.den
  have heHalf22 : Real.exp (-lo.val / 2) ≤ (eHalfLo22 : ℝ) / (SW22 : ℝ) := by
    have h := expNegHi22_sound lo.num.toNat (Nat.mul_pos two_pos hlo_wf)
    have harg : -((lo.num.toNat : ℝ) / ((2 * lo.den : ℕ) : ℝ)) = -lo.val / 2 := by
      push_cast; rw [← RatQ.toNat_num_div_den hlo_num_nn]; ring
    rwa [harg] at h
  have heTwo22 : Real.exp (-2 * lo.val) ≤ (eTwoLo22 : ℝ) / (SW22 : ℝ) := by
    have h := expNegHi22_sound (2 * lo.num.toNat) hlo_wf
    have harg : -(((2 * lo.num.toNat : ℕ) : ℝ) / (lo.den : ℝ)) = -2 * lo.val := by
      push_cast; rw [← RatQ.toNat_num_div_den hlo_num_nn]; ring
    rwa [harg] at h
  have heTwo_lt' : eTwoLo22 < SW22 := of_decide_eq_true ((bltInt_eq _ _).symm.trans heTwo_lt)
  set zero22 := windowIntegralHi22 a b wLo wHi
  set first22 := to22Hi ((RatQ.ofNat 2).div a)
  set invLo := (RatQ.ofNat 1).div lo; set invA := (RatQ.ofNat 1).div a
  set invB := (RatQ.ofNat 1).div b; set invHi := (RatQ.ofNat 1).div hi
  set jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
  set var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
  set var2 := (invA.mul invA).sub (invB.mul invB)
  set var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
  set secondQ := jumps.add ((var1.add var2).add var3)
  set second22 := to22Hi secondQ
  set m1 := to22Hi invA; set m2 := to22Hi invB; set m3 := to22Hi (invA.sub invB)
  set v1 := to22Hi ((RatQ.ofNat 2).div (wLo.mul lo))
  set v2 := to22Hi ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b))))
  set v3 := to22Hi ((RatQ.ofNat 2).mul (invA.mul invA))
  set trivial22 := if bleInt SW22 eTwoLo22 then SW22 else mulHi22 zero22 (divHi22 eHalfLo22 (SW22 - eTwoLo22))
  set harmHalf22 := ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2 * 10000
  set hpp22 := higherPrimePowerFeeHi18 lo * 10000
  set omit22 := divHi22 eHalfLo22 (to22Lo lo)
  set bOmit22 := mulHi22 (to22Hi bCell) omit22
  -- Bounds for `trivial22`, `harmHalf22`, `hpp22`, `omit22`, `bOmit22`
  set trivialR := windowIntegral a.val b.val wLo.val wHi.val *
    (Real.exp (-lo.val / 2) / (1 - Real.exp (-2 * lo.val)))
  have htriv_nn : 0 ≤ trivialR := by
    have he1 : Real.exp (-2 * lo.val) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    exact mul_nonneg (hwi_nn)
      (div_nonneg (Real.exp_pos _).le (by linarith))
  have htriv_bd : trivialR ≤ (trivial22 : ℝ) / (SW22 : ℝ) := by
    have hnot : ¬ (SW22 ≤ eTwoLo22) := not_le.mpr heTwo_lt'
    dsimp [trivial22]
    simp only [bleInt_eq, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
    have hden_pos : 0 < SW22 - eTwoLo22 := sub_pos.mpr heTwo_lt'
    have hden_le : ((SW22 - eTwoLo22 : ℤ) : ℝ) / (SW22 : ℝ) ≤ 1 - Real.exp (-2 * lo.val) := by
      rw [Int.cast_sub, sub_div, div_self SW22_real_pos.ne']; linarith
    have hdiv := divHi22_sound (Real.exp_pos _).le hden_pos heHalf22 hden_le
    exact mulHi22_sound (hwi_nn)
      (div_nonneg (Real.exp_pos _).le (by
        have : Real.exp (-2 * lo.val) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
        linarith)) hwi.2 hdiv
  have hlo2_wf : (lo.div (RatQ.ofNat 2)).WF := RatQ.div_wf _ _
  have hhi2_wf : (hi.div (RatQ.ofNat 2)).WF := RatQ.div_wf _ _
  have hlo2_val : (lo.div (RatQ.ofNat 2)).val = lo.val / 2 := by
    simpa [RatQ.ofNat_val] using RatQ.div_val hlo_wf (RatQ.ofNat_wf 2) (by decide)
  have hhi2_val : (hi.div (RatQ.ofNat 2)).val = hi.val / 2 := by
    simpa [RatQ.ofNat_val] using RatQ.div_val hhi_wf (RatQ.ofNat_wf 2) (by decide)
  have hlo2_p : (lo.div (RatQ.ofNat 2)).isPos = true := (RatQ.isPos_iff).mpr ⟨by
    have hv : (0 : ℝ) < (lo.div (RatQ.ofNat 2)).val := by rw [hlo2_val]; linarith
    unfold RatQ.val at hv
    have hd : (0 : ℝ) < ((lo.div (RatQ.ofNat 2)).den : ℝ) := Nat.cast_pos.mpr hlo2_wf
    exact_mod_cast (show (0 : ℝ) < ((lo.div (RatQ.ofNat 2)).num : ℝ) by nlinarith only [hv, hd, div_mul_cancel₀ ((lo.div (RatQ.ofNat 2)).num : ℝ) hd.ne']), hlo2_wf⟩
  have hhi2_p : (hi.div (RatQ.ofNat 2)).isPos = true := (RatQ.isPos_iff).mpr ⟨by
    have hv : (0 : ℝ) < (hi.div (RatQ.ofNat 2)).val := by rw [hhi2_val]; linarith
    unfold RatQ.val at hv
    have hd : (0 : ℝ) < ((hi.div (RatQ.ofNat 2)).den : ℝ) := Nat.cast_pos.mpr hhi2_wf
    exact_mod_cast (show (0 : ℝ) < ((hi.div (RatQ.ofNat 2)).num : ℝ) by nlinarith only [hv, hd, div_mul_cancel₀ ((hi.div (RatQ.ofNat 2)).num : ℝ) hd.ne']), hhi2_wf⟩
  have hharm := sum_inv_primes_Icc_le_harmonicsHi18 hGRH hlo2_p hhi2_p (by rw [hlo2_val]; linarith)
    (by rw [hlo2_val, hhi2_val]; linarith) (by rw [hlo2_val, hhi2_val]; linarith)
  rw [hlo2_val, hhi2_val] at hharm
  have hharmHalf22 : (1 / 2 : ℝ) * sumInvPrimesIcc (lo.val / 2) (hi.val / 2) ≤ (harmHalf22 : ℝ) / (SW22 : ℝ) := by
    refine h18to22 _ _ ?_
    have hcd := le_ceilDiv_real (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) (by norm_num : (0 : ℤ) < 2)
    push_cast at hcd
    calc (1 / 2 : ℝ) * sumInvPrimesIcc (lo.val / 2) (hi.val / 2)
        ≤ (1 / 2 : ℝ) * ((harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2)) : ℝ) / (SW18 : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm (by norm_num)
      _ = ((harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2)) : ℝ) / 2) / (SW18 : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hcd SW18_real_pos.le
  have hhpp22_bd : higherPrimePowerFeeReal lo.val ≤ (hpp22 : ℝ) / (SW22 : ℝ) :=
    h18to22 _ _ (higherPrimePowerFeeHi18_sound hlo_nn)
  have hloLo22_pos : 0 < to22Lo lo := by
    unfold to22Lo
    simp only [beq_false_of_ne hlo_wf.ne', Bool.false_eq_true, ↓reduceIte]
    have hd_pos : (0 : ℤ) < (lo.den : ℤ) := Int.natCast_pos.mpr hlo_wf
    have hmul : SW22 * (lo.den : ℤ) ≤ lo.num * SW22 := by
      have hdR : (0 : ℝ) < (lo.den : ℝ) := Nat.cast_pos.mpr hlo_wf
      have h1 : (lo.den : ℝ) ≤ (lo.num : ℝ) := by
        unfold RatQ.val at hlo8; have := (le_div_iff₀ hdR).mp hlo8; linarith
      have hR : (SW22 : ℝ) * (lo.den : ℝ) ≤ (lo.num : ℝ) * (SW22 : ℝ) := by nlinarith only [h1, SW22_real_pos]
      exact_mod_cast hR
    exact lt_of_lt_of_le SW22_pos (Int.le_ediv_of_mul_le hd_pos hmul)
  set omitR := Real.exp (-lo.val / 2) / lo.val
  have homit_nn : 0 ≤ omitR := div_nonneg (Real.exp_pos _).le (by linarith)
  have homit22_bd : omitR ≤ (omit22 : ℝ) / (SW22 : ℝ) :=
    divHi22_sound (Real.exp_pos _).le hloLo22_pos heHalf22 (to22Lo_le hlo_wf)
  have hbOmit22_bd : bCell.val * omitR ≤ (bOmit22 : ℝ) / (SW22 : ℝ) :=
    mulHi22_sound hbCell_pos.le homit_nn (le_to22Hi hbCell_wf) homit22_bd
  -- Tail terms at `SW22`
  have hgAlpha22_bd : clampedGAlpha al.val ≤ ((ch.gAlpha18 * 10000 : ℤ) : ℝ) / (SW22 : ℝ) :=
    h18to22 _ _ hgAlpha_bd
  have hs0m22_bd : (al.val ^ 2 + rad.val ^ 2) / (2 * al.val) ≤ ((ch.short0Mul18 * 10000 : ℤ) : ℝ) / (SW22 : ℝ) :=
    h18to22 _ _ hs0m_bd
  set E := ch.endQ.val
  have hs0_fac_nn : 0 ≤ (al.val ^ 2 + rad.val ^ 2) / (2 * al.val) := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith only [hal_12])
  set secondR := secondQ.val
  have hsec_nn : 0 ≤ secondR := by rw [hsec_eq]; exact envWin_second_nonneg hwLo_pos hwHi_pos hlo_pos hab
  set factorR := (al.val ^ 2 + (wid.val / 2) ^ 2) / (2 * al.val)
  set tailScaleR := (2 * factorR / wid.val) * secondR
  have hts_nn : 0 ≤ tailScaleR := mul_nonneg (div_nonneg (by positivity) hwid_pos.le) hsec_nn
  set ts22 := to22Hi (tc.tsMulQ.mul secondQ)
  set endLo22 := to22Lo ch.endQ
  set end2Lo22 := mulLo22 endLo22 endLo22
  set logEnd22 := SwAuditChunks.logRatHi22 ch.endQ (RatQ.ofNat 1)
  set shT := divHi22 ts22 endLo22
  set lgT := mulHi22 ts22 (divHi22 (logEnd22 + SW22) endLo22 + divHi22 (to22Hi ((RatQ.ofNat 1).add ch.halfW)) (2 * end2Lo22))
  have hts22_bd : tailScaleR ≤ (ts22 : ℝ) / (SW22 : ℝ) := by
    have hts_eq : (tc.tsMulQ.mul secondQ).val = tailScaleR := by
      rw [htc_eq]; dsimp [mkChoiceTailCache]
      rw [RatQ.mul_val (RatQ.div_wf _ _) (RatQ.add_wf _ _),
          RatQ.div_val (RatQ.wf_of_isPos hmult_p) (by rw [hch_wid]; exact hwid_wf)
            (by rw [hch_wid]; exact (RatQ.num_pos_of_isPos hwid_p).ne'),
          hch_wid, hmultQ_val]
    rw [← hts_eq]; exact le_to22Hi (RatQ.mul_wf _ _)
  have hshT22_bd : tailScaleR / E ≤ (shT : ℝ) / (SW22 : ℝ) :=
    divHi22_sound hts_nn hendLo22_pos hts22_bd (to22Lo_le hend_wf)
  have hlgT22_bd : tailScaleR * ((Real.log E + 1) / E + (1 + wid.val / 2) / (2 * E ^ 2)) ≤ (lgT : ℝ) / (SW22 : ℝ) := by
    have hlogE : Real.log E ≤ (logEnd22 : ℝ) / (SW22 : ℝ) := by
      have hlt : E < (RatQ.ofNat 1).val * ((2 ^ 200 : ℕ) : ℝ) := by
        rw [RatQ.ofNat_val, Nat.cast_one, one_mul]
        have : (10000 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by norm_num
        linarith
      simpa [RatQ.ofNat_val] using logRatHi22_sound hend_p (by decide : (RatQ.ofNat 1).isPos = true)
        (by rw [RatQ.ofNat_val]; simpa using hE1) hlt
    have ht1 : (Real.log E + 1) / E ≤ (divHi22 (logEnd22 + SW22) endLo22 : ℝ) / (SW22 : ℝ) :=
      divHi22_sound (add_nonneg (Real.log_nonneg hE1) zero_le_one) hendLo22_pos
        (by rw [Int.cast_add, add_div, div_self SW22_real_pos.ne']; linarith) (to22Lo_le hend_wf)
    have h1hw : 1 + wid.val / 2 ≤ (to22Hi ((RatQ.ofNat 1).add ch.halfW) : ℝ) / (SW22 : ℝ) := by
      have hv : ((RatQ.ofNat 1).add ch.halfW).val = 1 + wid.val / 2 := by
        rw [RatQ.add_val (RatQ.ofNat_wf 1) (RatQ.wf_of_isPos hhalfW_p), RatQ.ofNat_val, hhalfW_val]; norm_num
      rw [← hv]; exact le_to22Hi (RatQ.add_wf _ _)
    have h2e2 : ((2 * end2Lo22 : ℤ) : ℝ) / (SW22 : ℝ) ≤ 2 * E ^ 2 := by
      have h1 : (end2Lo22 : ℝ) / (SW22 : ℝ) ≤ E ^ 2 := by
        rw [sq]; exact mulLo22_sound hendLo22_pos.le hendLo22_pos.le (to22Lo_le hend_wf) (to22Lo_le hend_wf)
      push_cast; rw [mul_div_assoc]; linarith
    have ht2 : (1 + wid.val / 2) / (2 * E ^ 2) ≤ (divHi22 (to22Hi ((RatQ.ofNat 1).add ch.halfW)) (2 * end2Lo22) : ℝ) / (SW22 : ℝ) :=
      divHi22_sound (by linarith only [hwid_pos]) (mul_pos two_pos hend2Lo22_pos) h1hw h2e2
    have hfac_nn : 0 ≤ (Real.log E + 1) / E + (1 + wid.val / 2) / (2 * E ^ 2) :=
      add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg hE1) zero_le_one) (by linarith)) (by positivity)
    exact mulHi22_sound hts_nn hfac_nn hts22_bd ((add_le_add ht1 ht2).trans_eq (by rw [← add_div, ← Int.cast_add]))
  set sumPair : ℤ × ℤ :=
    if ch.zkMode == 1 then
      let s0 := mulHi22 zero22 (ch.short0Mul18 * 10000)
      foldWideRowsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 ch.wideRows s0 0
    else
      let hs := mapHeightsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 ch.wideRows
      if !checkCumAbelOkFast ch.wideRows hs then (-1, -1)
      else foldCumAbelFast22 ch.wideRows hs 0 0
  set A22 := sumPair.1 + shT
  set B0_22 := sumPair.2 + lgT
  set c22 := mulHi22 (ch.gAlpha18 * 10000) A22 + B0_22 + trivial22 + harmHalf22 + hpp22 + bOmit22
  set s22 := A22 + omit22
  have hok' : (if bltInt sumPair.1 0 = true then false
      else (SwSci18.normPos c22 (-22)).leSciHi e.1 &&
           (SwSci18.normPos s22 (-22)).leSciHi e.2.1 &&
           (SwSci18.normPos A22 (-22)).leSciHi e.2.2) = true := hok_body
  clear hok_body
  have hsp_nn : ¬ (sumPair.1 < 0) := by
    intro hlt
    have hbt : bltInt sumPair.1 0 = true := by rw [bltInt_eq]; exact decide_eq_true hlt
    simp only [hbt, ↓reduceIte, Bool.false_eq_true] at hok'
  simp only [bltInt_eq, decide_eq_false hsp_nn, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok'
  obtain ⟨⟨hc_le, hs_le⟩, hA_le⟩ := hok' 
  have hnorm22 : ∀ (x : ℝ) (v : ℤ) (tgt : SciHi), 0 ≤ x → x ≤ (v : ℝ) / (SW22 : ℝ) →
      (SwSci18.normPos v (-22)).leSciHi tgt = true → SciHi.MemUpper x tgt := by
    intro x v tgt hx0 hxv hle
    have hpow : (v : ℝ) / (SW22 : ℝ) = (v : ℝ) * (10 : ℝ) ^ (-22 : ℤ) := by
      unfold SW22; norm_num; ring
    rw [hpow] at hxv
    exact SwSci18.memUpper_to_sciHi (SwSci18.normPos_mem v (-22) hxv) hle
  have hfinish : ∀ (A B₀ : ℝ), 0 ≤ A → 0 ≤ B₀ →
      A ≤ (A22 : ℝ) / (SW22 : ℝ) → B₀ ≤ (B0_22 : ℝ) / (SW22 : ℝ) →
      (∀ {N : ℕ}, 0 < N → Real.log (N : ℝ) ≤ bCell.val →
        ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ t : ℝ,
            ‖trapezoidPrimeSum a.val b.val wLo.val wHi.val N ψ t‖ ≤
              (clampedGAlpha al.val * A + B₀ +
                windowIntegral a.val b.val wLo.val wHi.val * (Real.exp (-(a.val - wLo.val) / 2) / (1 - Real.exp (-2 * (a.val - wLo.val)))) +
                ((1 / 2 : ℝ) * sumInvPrimesIcc ((a.val - wLo.val) / 2) ((b.val + wHi.val) / 2) + higherPrimePowerFeeReal (a.val - wLo.val)) +
                bCell.val * (Real.exp (-(a.val - wLo.val) / 2) / (a.val - wLo.val))) +
              (A + Real.exp (-(a.val - wLo.val) / 2) / (a.val - wLo.val)) * Real.log (f : ℝ) + A * Real.log (4 + |t|)) →
      ∃ c s f_c : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ 0 ≤ f_c ∧
        SciHi.MemUpper c e.1 ∧ SciHi.MemUpper s e.2.1 ∧ SciHi.MemUpper f_c e.2.2 ∧
        0 < wLo.val ∧ 0 < wHi.val ∧ 8 ≤ a.val - wLo.val ∧ a.val ≤ b.val ∧
        ∀ {N : ℕ}, 0 < N → Real.log (N : ℝ) ≤ bCell.val →
          ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
            ∀ t : ℝ,
              ‖trapezoidPrimeSum a.val b.val wLo.val wHi.val N ψ t‖ ≤
                c + s * Real.log (f : ℝ) + f_c * Real.log (4 + |t|) := by
    intro A B₀ hA0 hB0 hA_bd hB_bd hmain
    set powersR := (1 / 2 : ℝ) * sumInvPrimesIcc (lo.val / 2) (hi.val / 2) + higherPrimePowerFeeReal lo.val
    set cR := clampedGAlpha al.val * A + B₀ + trivialR + powersR + bCell.val * omitR
    set sR := A + omitR
    have hpow_nn : 0 ≤ powersR :=
      add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity))
        (higherPrimePowerFeeReal_nonneg lo.val)
    have hcR_nn : 0 ≤ cR :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (clampedGAlpha_nonneg al.val) hA0) hB0) htriv_nn) hpow_nn)
        (mul_nonneg hbCell_pos.le homit_nn)
    have hsR_nn : 0 ≤ sR := add_nonneg hA0 homit_nn
    have hgA_mul : clampedGAlpha al.val * A ≤ (mulHi22 (ch.gAlpha18 * 10000) A22 : ℝ) / (SW22 : ℝ) :=
      mulHi22_sound (clampedGAlpha_nonneg al.val) hA0 hgAlpha22_bd hA_bd
    have hcR_le : cR ≤ (c22 : ℝ) / (SW22 : ℝ) := by
      dsimp [cR, powersR, c22]; push_cast; simp only [add_div]; linarith
    have hsR_le : sR ≤ (s22 : ℝ) / (SW22 : ℝ) := by
      dsimp [sR, s22]; rw [Int.cast_add, add_div]; linarith
    exact ⟨cR, sR, A, hcR_nn, hsR_nn, hA0,
      hnorm22 cR c22 e.1 hcR_nn hcR_le hc_le,
      hnorm22 sR s22 e.2.1 hsR_nn hsR_le hs_le,
      hnorm22 A A22 e.2.2 hA0 hA_bd hA_le,
      hwLo_pos, hwHi_pos, hlo8', hab,
      fun {N} hN hNB {f} _ ψ hprim hψ t => by
        simpa only [cR, sR, powersR, trivialR, omitR, hlo_val, hhi_val] using hmain hN hNB ψ hprim hψ t⟩
  have h0_env := hwi.2
  have h1_env : 2 / a.val ≤ (first22 : ℝ) / (SW22 : ℝ) := by rw [← h2a_eq]; exact le_to22Hi (RatQ.div_wf _ _)
  have h2_env : ((1 / (a.val - wLo.val) + 1 / a.val) / wLo.val + (1 / b.val + 1 / (b.val + wHi.val)) / wHi.val) +
        ((a.val - wLo.val) * (1 / (a.val - wLo.val) ^ 2 - 1 / a.val ^ 2) / wLo.val + (1 / a.val ^ 2 - 1 / b.val ^ 2) +
          (b.val + wHi.val) * (1 / b.val ^ 2 - 1 / (b.val + wHi.val) ^ 2) / wHi.val) ≤ (second22 : ℝ) / (SW22 : ℝ) := by
    rw [← hsec_eq]; exact le_to22Hi (RatQ.add_wf _ _)
  have hm1_env : 1 / a.val ≤ (m1 : ℝ) / (SW22 : ℝ) := by rw [← hinvA_eq]; exact le_to22Hi (RatQ.div_wf _ _)
  have hm2_env : 1 / b.val ≤ (m2 : ℝ) / (SW22 : ℝ) := by rw [← hinvB_eq]; exact le_to22Hi (RatQ.div_wf _ _)
  have hm3_env : 1 / a.val - 1 / b.val ≤ (m3 : ℝ) / (SW22 : ℝ) := by rw [← hinvAB_eq]; exact le_to22Hi (RatQ.sub_wf _ _)
  have hv1_env : 2 / (wLo.val * (a.val - wLo.val)) ≤ (v1 : ℝ) / (SW22 : ℝ) := by rw [← hv1_eq]; exact le_to22Hi (RatQ.div_wf _ _)
  have hv2_env : 2 * (b.val + wHi.val) / (wHi.val * b.val ^ 2) ≤ (v2 : ℝ) / (SW22 : ℝ) := by rw [← hv2_eq]; exact le_to22Hi (RatQ.mul_wf _ _)
  have hv3_env : 2 / a.val ^ 2 ≤ (v3 : ℝ) / (SW22 : ℝ) := by rw [← hv3_eq]; exact le_to22Hi (RatQ.mul_wf _ _)
  by_cases hm1 : ch.zkMode = 1
  · have hsp_eq : sumPair = foldWideRowsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3
        ch.wideRows (mulHi22 zero22 (ch.short0Mul18 * 10000)) 0 := by
      dsimp [sumPair]; simp [hm1]
    have hwb := buildWideBins_wide_sound hrad_nn hrad_val_hi hwid_p hwid_val_hi hal_p hal_52
    have hm_ne0 : m ≠ 0 := by rw [← hch_mode, hm1]; decide
    have hm_ne2 : (m == 2) = false := beq_false_of_ne (by rw [← hch_mode, hm1]; decide)
    have hwr_eq : ch.wideRows = (buildWideBins rad wid al false).1 := by
      rw [hch_eq, buildOneEnvChoice_wideRows al rad wid hm_ne0, hm_ne2]
    have hendQ_eq : ch.endQ = (buildWideBins rad wid al false).2 := by
      rw [hch_eq, buildOneEnvChoice_endQ_wide al rad wid hm_ne0, hm_ne2]
    generalize buildWideBins rad wid al false = wb at hwb hwr_eq hendQ_eq
    obtain ⟨_, bins, hlen, hbins_valid, hbins_cover, hcor⟩ := hwb
    rw [← hwr_eq] at hlen hcor
    rw [← hendQ_eq] at hbins_cover
    have hfold := foldWideRowsFast22_sound hwLo_pos hwHi_pos hlo_pos hab
      h0_env h1_env h2_env hm1_env hm2_env hm3_env hv1_env hv2_env hv3_env
      ch.wideRows bins (mulHi22 zero22 (ch.short0Mul18 * 10000)) 0 hlen hcor
    rw [← hsp_eq] at hfold
    have hs0_bd : windowIntegral a.val b.val wLo.val wHi.val *
        ((al.val ^ 2 + rad.val ^ 2) / (2 * al.val)) ≤ (mulHi22 zero22 (ch.short0Mul18 * 10000) : ℝ) / (SW22 : ℝ) :=
      mulHi22_sound (hwi_nn)
        hs0_fac_nn hwi.2 hs0m22_bd
    have hb4_nn : ∀ b4 ∈ bins, 0 ≤ 2 * b4.2.2.1 ∧ 0 ≤ b4.2.2.2 := by
      intro b4 hb4
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb4
      obtain ⟨_, _, hc_pos, hc_eq, hsh_nn, hsh_eq⟩ := hcor j (hlen ▸ hj) hj
      exact ⟨by rw [← hc_eq]; exact (RatQ.isPos_val hc_pos).le,
             by rw [hsh_eq]; exact div_nonneg (by exact_mod_cast hsh_nn) SW18_real_pos.le⟩
    obtain ⟨A, B₀, hA_nn, hB0_nn, hA_bd, hB0_bd, hmain⟩ :=
      env_binPartition_AB hGRH hwLo_pos hwHi_pos hlo8' hab hal_12 hal_52 hrad_val_nn hE1 hwid_pos
        hsec_eq hsec_nn bins hbins_valid hbins_cover hb4_nn hs0_bd hfold hshT22_bd hlgT22_bd
    exact hfinish A B₀ hA_nn hB0_nn hA_bd hB0_bd hmain
  · -- `zkMode = 2` at `SW22`
    have hm2_eq : m = 2 := by
      have hm_le : m ≤ 2 := Nat.le_of_ble_eq_true hm_le2
      rw [hch_mode] at hm0 hm1; clear * - hm_le hm0 hm1; lia
    set hs := mapHeightsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 ch.wideRows
    have hcum_ok : checkCumAbelOkFast ch.wideRows hs = true := by
      by_contra hne
      have hfalse : checkCumAbelOkFast ch.wideRows hs = false := Bool.eq_false_iff.mpr hne
      have : sumPair.1 = -1 := by dsimp [sumPair]; simp [hm1, hs, hfalse]
      exact hsp_nn (by rw [this]; decide)
    have hsp_eq : sumPair = foldCumAbelFast22 ch.wideRows hs 0 0 := by
      dsimp [sumPair]; simp [hm1, hs, hcum_ok]
    have hwb := buildWideBins_cum_sound hrad_nn hrad_val_hi hwid_p hwid_val_hi hal_p hal_52
    have hm_ne0 : m ≠ 0 := by rw [hm2_eq]; decide
    have hwr_eq : ch.wideRows = (buildWideBins rad wid al true).1 := by
      rw [hch_eq, buildOneEnvChoice_wideRows al rad wid hm_ne0, hm2_eq]; rfl
    have hendQ_eq : ch.endQ = (buildWideBins rad wid al true).2 := by
      rw [hch_eq, buildOneEnvChoice_endQ_wide al rad wid hm_ne0, hm2_eq]; rfl
    generalize buildWideBins rad wid al true = wb at hwb hwr_eq hendQ_eq
    obtain ⟨_, hn1, edges, hed_len, hed0, hed_mono, hed_end, hed_cor⟩ := hwb
    rw [← hwr_eq] at hn1 hed_len hed_end hed_cor
    rw [← hendQ_eq] at hed_end
    have hcum := cum_abel_bins_sound hwLo_pos hwHi_pos hlo_pos hab
      SW22_pos (scaleSh := 10000) (by norm_num) (by rw [hsw22_eq]; norm_num) (Or.inr rfl)
      ch.wideRows hs edges hn1 hed_len hcum_ok (fun j hj hj' hje => by
        have hge := mapHeightsFast22_getElem zero22 first22 second22 m1 m2 m3 v1 v2 v3 ch.wideRows j hj
        obtain ⟨hq_pos, hxi_eq, _, _, _⟩ := hed_cor j hj hje (hed_len ▸ Nat.succ_lt_succ hj)
        have htr := trapEnvFast22_sound hwLo_pos hwHi_pos hlo_pos hab
          h0_env h1_env h2_env hm1_env hm2_env hm3_env hv1_env hv2_env hv3_env (p := (ch.wideRows[j]'hj).1) hq_pos
        rw [← hxi_eq]
        have hhs_eq : hs[j]'hj' = trapEnvFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3
            (ch.wideRows[j]'hj).1 (ch.wideRows[j]'hj).2.1 := hge
        rw [hhs_eq]; exact htr.2)
    simp only [show ((10000 : ℤ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hcum
    rw [← hsp_eq] at hcum
    set n := ch.wideRows.length
    set edgesF : Fin (n + 1) → ℝ := fun j => edges[j.val]'(lt_of_lt_of_eq j.isLt hed_len.symm)
    set coeffF : Fin n → ℝ := fun j => (ch.wideRows[j.val]'j.isLt).2.2.2.val
    set shiftF : Fin n → ℝ := fun j => ((ch.wideRows[j.val]'j.isLt).2.2.1 : ℝ) / (SW18 : ℝ)
    obtain ⟨A, B₀, hA_nn, hB0_nn, hA_bd, hB0_bd, hmain⟩ :=
      env_cumAbel_AB hGRH hwLo_pos hwHi_pos hlo8' hab hal_12 hal_52 hE1 hwid_pos
        hsec_eq hsec_nn n hn1 edgesF (hed0 (hed_len ▸ Nat.zero_lt_succ _))
        (fun j1 j2 hle => hed_mono j1.val j2.val (lt_of_lt_of_eq j1.isLt hed_len.symm) (lt_of_lt_of_eq j2.isLt hed_len.symm) (Fin.le_def.mp hle))
        (hed_end (hed_len ▸ Nat.lt_succ_self _)) coeffF shiftF
        (fun j => (hed_cor j.val j.isLt (hed_len ▸ Nat.lt_succ_of_lt j.isLt) (hed_len ▸ Nat.succ_lt_succ j.isLt)).2.2.2.2) hcum hshT22_bd hlgT22_bd
    exact hfinish A B₀ hA_nn hB0_nn hA_bd hB0_bd hmain

/-! ## Section 3: Master `envLookupAll_valid` Export -/

theorem envLookupAll_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {k idx : ℕ} {w : EnvWin} {ci mode : ℕ}
    (hk : 1 ≤ k ∧ k ≤ 18)
    (hget : envLookupAll k idx = some (w, ci, mode)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      ∃ c s f_c : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ 0 ≤ f_c ∧
        SciHi.MemUpper c e.1 ∧ SciHi.MemUpper s e.2.1 ∧ SciHi.MemUpper f_c e.2.2 ∧
        0 < w.2.2.2.1.toReal ∧ 0 < w.2.2.2.2.toReal ∧
        8 ≤ w.2.1.toReal - w.2.2.2.1.toReal ∧ w.2.1.toReal ≤ w.2.2.1.toReal ∧
        ∀ {N : ℕ}, 0 < N → Real.log (N : ℝ) ≤ w.1.toReal →
          ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
            ∀ t : ℝ,
              ‖trapezoidPrimeSum w.2.1.toReal w.2.2.1.toReal w.2.2.2.1.toReal w.2.2.2.2.toReal N ψ t‖ ≤
                c + s * Real.log (f : ℝ) + f_c * Real.log (4 + |t|) := by
  obtain ⟨e, he, hbd, hcases⟩ := envLookupAll_sound_bounded hk hget
  refine ⟨e, he, ?_⟩
  rcases hcases with h4 | ⟨h3 | h22, he18, he22⟩
  · exact checkEnvFast4_sound hGRH hbd h4
  · exact checkEnvFast3_sound hGRH hbd he18 h3
  · exact checkEnvFast22_sound hGRH hbd he22 h22

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
