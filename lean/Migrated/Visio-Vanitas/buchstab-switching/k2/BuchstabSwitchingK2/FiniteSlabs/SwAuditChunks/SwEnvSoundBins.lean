import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSoundBounds
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundArith
import BuchstabSwitchingK2.FiniteSlabs.ComplementaryWindows
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `windowIntegralFast18`, `windowIntegralHi22`, `trapEnvFast{18,22}`,
# `zeroIntervalCoeff18`, and `buildWideBins` (`SwEnvSoundBins.lean`)
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private lemma rat_ratio_nat_bounds {a b : RatQ} (ha : a.isPos = true) (hb : b.isPos = true)
    (hba : b.val ≤ a.val) (hlt : a.val < b.val * ((2 ^ 200 : ℕ) : ℝ)) :
    0 < a.den * b.num.toNat ∧
    a.den * b.num.toNat ≤ a.num.toNat * b.den ∧
    a.num.toNat * b.den < (a.den * b.num.toNat) * 2 ^ 200 ∧
    ((a.num.toNat * b.den : ℕ) : ℝ) / ((a.den * b.num.toNat : ℕ) : ℝ) = a.val / b.val := by
  have ha_wf := RatQ.wf_of_isPos ha
  have hb_wf := RatQ.wf_of_isPos hb
  have ha_num := RatQ.num_pos_of_isPos ha
  have hb_num := RatQ.num_pos_of_isPos hb
  have hbn_pos : 0 < b.num.toNat := by lia
  have hden_pos : 0 < a.den * b.num.toNat := Nat.mul_pos ha_wf hbn_pos
  have ha_eq := RatQ.toNat_num_div_den ha_num.le
  have hb_eq := RatQ.toNat_num_div_den hb_num.le
  have ha_denR : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr ha_wf
  have hb_denR : (0 : ℝ) < (b.den : ℝ) := Nat.cast_pos.mpr hb_wf
  have hb_numR : (0 : ℝ) < (b.num.toNat : ℝ) := Nat.cast_pos.mpr hbn_pos
  have hratio : ((a.num.toNat * b.den : ℕ) : ℝ) / ((a.den * b.num.toNat : ℕ) : ℝ) = a.val / b.val := by
    rw [← ha_eq, ← hb_eq]; push_cast; field_simp [ha_denR.ne', hb_denR.ne', hb_numR.ne']
  have hgeR : ((a.den * b.num.toNat : ℕ) : ℝ) ≤ ((a.num.toNat * b.den : ℕ) : ℝ) := by
    rw [← ha_eq, ← hb_eq] at hba
    have h1 := (div_le_div_iff₀ hb_denR ha_denR).mp hba
    push_cast; linarith
  have hltR : ((a.num.toNat * b.den : ℕ) : ℝ) < ((a.den * b.num.toNat * 2 ^ 200 : ℕ) : ℝ) := by
    rw [← ha_eq, ← hb_eq] at hlt
    have h1 : (a.num.toNat : ℝ) / (a.den : ℝ) < ((b.num.toNat : ℝ) * ((2 ^ 200 : ℕ) : ℝ)) / (b.den : ℝ) := by
      linarith [show (b.num.toNat : ℝ) / (b.den : ℝ) * ((2 ^ 200 : ℕ) : ℝ) =
        (b.num.toNat : ℝ) * ((2 ^ 200 : ℕ) : ℝ) / (b.den : ℝ) by ring]
    have h2 := (div_lt_div_iff₀ ha_denR hb_denR).mp h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    linarith [show (b.num.toNat : ℝ) * ((2 ^ 200 : ℕ) : ℝ) * (a.den : ℝ) =
      (a.den : ℝ) * (b.num.toNat : ℝ) * ((2 ^ 200 : ℕ) : ℝ) by ring]
  exact ⟨hden_pos, by exact_mod_cast hgeR, by exact_mod_cast hltR, hratio⟩

private lemma ratQ_isPos_of_wf_pos {q : RatQ} (hwf : q.WF) (hv : 0 < q.val) : q.isPos = true := by
  refine (RatQ.isPos_iff).mpr ⟨?_, hwf⟩
  unfold RatQ.val at hv
  have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hwf
  have h1 : (0 : ℝ) < (q.num : ℝ) := (div_pos_iff_of_pos_right hd).mp hv
  exact_mod_cast h1

private lemma ratQ_isNonneg_of_wf_nonneg {q : RatQ} (hwf : q.WF) (hv : 0 ≤ q.val) : q.isNonneg = true := by
  refine (RatQ.isNonneg_iff).mpr ⟨?_, hwf⟩
  unfold RatQ.val at hv
  have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hwf
  have h1 : (0 : ℝ) ≤ (q.num : ℝ) := (div_nonneg_iff.mp hv).resolve_right (fun hc => by linarith) |>.1
  exact_mod_cast h1

private lemma ratQ_num_ne_zero_of_pos {q : RatQ} (hv : 0 < q.val) : q.num ≠ 0 := by
  intro h0; unfold RatQ.val at hv; rw [h0] at hv; simp at hv

/-! ## Section 1: `windowIntegralFast18_sound` & `windowIntegralHi22_sound` -/

theorem windowIntegralFast18_sound {a b wLo wHi : RatQ}
    (ha : a.isPos = true) (hb : b.isPos = true) (hwLo : wLo.isPos = true) (hwHi : wHi.isPos = true)
    (hlo : (a.sub wLo).isPos = true) (hab : a.val ≤ b.val)
    (hhi_lt : (b.add wHi).val < (a.sub wLo).val * ((2 ^ 200 : ℕ) : ℝ)) :
    0 ≤ windowIntegralFast18 a b wLo wHi ∧
    windowIntegral a.val b.val wLo.val wHi.val ≤ (windowIntegralFast18 a b wLo wHi : ℝ) / (SW18 : ℝ) := by
  have ha_wf := RatQ.wf_of_isPos ha; have hb_wf := RatQ.wf_of_isPos hb
  have hwLo_wf := RatQ.wf_of_isPos hwLo; have hwHi_wf := RatQ.wf_of_isPos hwHi
  have hlo_wf := RatQ.wf_of_isPos hlo
  set lo := a.sub wLo; set hi := b.add wHi
  have hlo_val : lo.val = a.val - wLo.val := RatQ.sub_val ha_wf hwLo_wf
  have hhi_val : hi.val = b.val + wHi.val := RatQ.add_val hb_wf hwHi_wf
  have ha_pos := RatQ.isPos_val ha; have hb_pos := RatQ.isPos_val hb
  have hwLo_pos := RatQ.isPos_val hwLo; have hwHi_pos := RatQ.isPos_val hwHi
  have hlo_pos := RatQ.isPos_val hlo
  have hhi_wf : hi.WF := RatQ.add_wf b wHi
  have hhi_pos : hi.isPos = true := ratQ_isPos_of_wf_pos hhi_wf (by linarith)
  have hwi_nn : 0 ≤ windowIntegral a.val b.val wLo.val wHi.val :=
    windowIntegral_nonneg hwLo_pos hwHi_pos (by linarith) hab
  have hwi_fb : windowIntegral a.val b.val wLo.val wHi.val ≤ Real.log (hi.val / lo.val) := by
    rw [hhi_val, hlo_val]; exact windowIntegral_le_log_ratio hwLo_pos hwHi_pos (by linarith) hab
  unfold windowIntegralFast18
  simp only [show a.sub wLo = lo from rfl, show b.add wHi = hi from rfl,
    hlo, ha, hb, hwLo, hwHi, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have h200 : (0 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by positivity
  have hba_lt : b.val < a.val * ((2 ^ 200 : ℕ) : ℝ) := by nlinarith
  have hhib_lt : hi.val < b.val * ((2 ^ 200 : ℕ) : ℝ) := by nlinarith
  have halo_lt : a.val < lo.val * ((2 ^ 200 : ℕ) : ℝ) := by linarith
  have ht1 : Real.log (b.val / a.val) ≤
      (logPosHi22 (b.num.toNat * a.den) (b.den * a.num.toNat) : ℝ) / (SW22 : ℝ) := by
    have h := logRatHi22_sound hb ha hab hba_lt
    unfold SwAuditChunks.logRatHi22 at h; simpa [hb, ha] using h
  have ht2 : (hi.val / wHi.val) * Real.log (hi.val / b.val) ≤
      (ceilDiv ((hi.div wHi).num * logPosHi22 (hi.num.toNat * b.den) (hi.den * b.num.toNat))
        ((hi.div wHi).den : ℤ) : ℝ) / (SW22 : ℝ) := by
    have hlog : Real.log (hi.val / b.val) ≤
        (logPosHi22 (hi.num.toNat * b.den) (hi.den * b.num.toNat) : ℝ) / (SW22 : ℝ) := by
      have h := logRatHi22_sound hhi_pos hb (by linarith) hhib_lt
      unfold SwAuditChunks.logRatHi22 at h; simpa [hhi_pos, hb] using h
    have hrHi_wf : (hi.div wHi).WF := RatQ.div_wf hi wHi
    have hrHi_val : (hi.div wHi).val = hi.val / wHi.val :=
      RatQ.div_val hhi_wf hwHi_wf (RatQ.num_pos_of_isPos hwHi).ne'
    have hcd := le_ceilDiv_real ((hi.div wHi).num * logPosHi22 (hi.num.toNat * b.den) (hi.den * b.num.toNat))
      (Int.natCast_pos.mpr hrHi_wf)
    push_cast at hcd
    calc (hi.val / wHi.val) * Real.log (hi.val / b.val)
        ≤ (hi.val / wHi.val) * ((logPosHi22 (hi.num.toNat * b.den) (hi.den * b.num.toNat) : ℝ) / (SW22 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (div_nonneg (by linarith) hwHi_pos.le)
      _ = (((hi.div wHi).num : ℝ) * (logPosHi22 (hi.num.toNat * b.den) (hi.den * b.num.toNat) : ℝ) /
            ((hi.div wHi).den : ℝ)) / (SW22 : ℝ) := by rw [← hrHi_val]; unfold RatQ.val; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcd SW22_real_pos.le
  have ht3 : (((lo.div wLo).num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat) /
      ((lo.div wLo).den : ℤ) : ℤ) : ℝ) / (SW22 : ℝ) ≤ (lo.val / wLo.val) * Real.log (a.val / lo.val) := by
    obtain ⟨hden_pos, hge, hltN, hratio⟩ := rat_ratio_nat_bounds ha hlo (by linarith) halo_lt
    have hlog := logPosLo22_sound hden_pos hge hltN
    rw [hratio] at hlog
    have hrLo_wf : (lo.div wLo).WF := RatQ.div_wf lo wLo
    have hrLo_val : (lo.div wLo).val = lo.val / wLo.val :=
      RatQ.div_val hlo_wf hwLo_wf (RatQ.num_pos_of_isPos hwLo).ne'
    have hed := ediv_real_le ((lo.div wLo).num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat))
      (Int.natCast_pos.mpr hrLo_wf)
    push_cast at hed
    calc (((lo.div wLo).num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat) /
            ((lo.div wLo).den : ℤ) : ℤ) : ℝ) / (SW22 : ℝ)
        ≤ (((lo.div wLo).num : ℝ) * (logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat) : ℝ) /
            ((lo.div wLo).den : ℝ)) / (SW22 : ℝ) := div_le_div_of_nonneg_right hed SW22_real_pos.le
      _ = (lo.val / wLo.val) * ((logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat) : ℝ) / (SW22 : ℝ)) := by
          rw [← hrLo_val]; unfold RatQ.val; ring
      _ ≤ (lo.val / wLo.val) * Real.log (a.val / lo.val) :=
          mul_le_mul_of_nonneg_left hlog (div_nonneg hlo_pos.le hwLo_pos.le)
  set t1 := logPosHi22 (b.num.toNat * a.den) (b.den * a.num.toNat)
  set t2 := ceilDiv ((hi.div wHi).num * logPosHi22 (hi.num.toNat * b.den) (hi.den * b.num.toNat)) ((hi.div wHi).den : ℤ)
  set t3 := ((lo.div wLo).num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat)) / ((lo.div wLo).den : ℤ)
  have harea : windowIntegral a.val b.val wLo.val wHi.val ≤ (ceilDiv (t1 + t2 - t3) 10000 : ℝ) / (SW18 : ℝ) := by
    have hwi_le22 : windowIntegral a.val b.val wLo.val wHi.val ≤ ((t1 + t2 - t3 : ℤ) : ℝ) / (SW22 : ℝ) := by
      unfold windowIntegral; rw [← hhi_val, ← hlo_val, Int.cast_sub, Int.cast_add, sub_div, add_div]; linarith
    have hcd : ((t1 + t2 - t3 : ℤ) : ℝ) / (10000 : ℝ) ≤ (ceilDiv (t1 + t2 - t3) 10000 : ℝ) := by
      simpa using le_ceilDiv_real (t1 + t2 - t3) (by norm_num : (0 : ℤ) < 10000)
    have hsw : (SW22 : ℝ) = (SW18 : ℝ) * 10000 := by unfold SW22 SW18; norm_num
    refine hwi_le22.trans ?_
    rw [hsw, ← div_div, div_right_comm]
    exact div_le_div_of_nonneg_right hcd SW18_real_pos.le
  have hfb : windowIntegral a.val b.val wLo.val wHi.val ≤ (logRatHi18 hi lo : ℝ) / (SW18 : ℝ) :=
    hwi_fb.trans (logRatHi18_sound hhi_pos hlo (by linarith) hhi_lt)
  set res := if bleInt (ceilDiv (t1 + t2 - t3) 10000) (logRatHi18 hi lo) then ceilDiv (t1 + t2 - t3) 10000 else logRatHi18 hi lo
  have hres : windowIntegral a.val b.val wLo.val wHi.val ≤ (res : ℝ) / (SW18 : ℝ) := by
    dsimp [res]; split_ifs
    · exact harea
    · exact hfb
  have hres_nn : 0 ≤ res := by
    have h1 := hwi_nn.trans hres
    have h2 : (0 : ℝ) ≤ (res : ℝ) := (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith [SW18_real_pos]) |>.1
    exact_mod_cast h2
  simp only [bleInt_eq, decide_eq_true hres_nn, ↓reduceIte]
  exact ⟨hres_nn, hres⟩

theorem windowIntegralHi22_sound {a b wLo wHi : RatQ}
    (ha : a.isPos = true) (hb : b.isPos = true) (hwLo : wLo.isPos = true) (hwHi : wHi.isPos = true)
    (hlo : (a.sub wLo).isPos = true) (hab : a.val ≤ b.val)
    (hhi_lt : (b.add wHi).val < (a.sub wLo).val * ((2 ^ 200 : ℕ) : ℝ)) :
    0 ≤ windowIntegralHi22 a b wLo wHi ∧
    windowIntegral a.val b.val wLo.val wHi.val ≤ (windowIntegralHi22 a b wLo wHi : ℝ) / (SW22 : ℝ) := by
  have ha_wf := RatQ.wf_of_isPos ha; have hb_wf := RatQ.wf_of_isPos hb
  have hwLo_wf := RatQ.wf_of_isPos hwLo; have hwHi_wf := RatQ.wf_of_isPos hwHi
  have hlo_wf := RatQ.wf_of_isPos hlo
  set lo := a.sub wLo; set hi := b.add wHi
  have hlo_val : lo.val = a.val - wLo.val := RatQ.sub_val ha_wf hwLo_wf
  have hhi_val : hi.val = b.val + wHi.val := RatQ.add_val hb_wf hwHi_wf
  have ha_pos := RatQ.isPos_val ha; have hb_pos := RatQ.isPos_val hb
  have hwLo_pos := RatQ.isPos_val hwLo; have hwHi_pos := RatQ.isPos_val hwHi
  have hlo_pos := RatQ.isPos_val hlo
  have hhi_wf : hi.WF := RatQ.add_wf b wHi
  have hhi_pos : hi.isPos = true := ratQ_isPos_of_wf_pos hhi_wf (by linarith)
  have hwi_nn : 0 ≤ windowIntegral a.val b.val wLo.val wHi.val :=
    windowIntegral_nonneg hwLo_pos hwHi_pos (by linarith) hab
  have hwi_fb : windowIntegral a.val b.val wLo.val wHi.val ≤ Real.log (hi.val / lo.val) := by
    rw [hhi_val, hlo_val]; exact windowIntegral_le_log_ratio hwLo_pos hwHi_pos (by linarith) hab
  unfold windowIntegralHi22
  simp only [show a.sub wLo = lo from rfl, show b.add wHi = hi from rfl,
    hlo, ha, hb, hwLo, hwHi, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have h200 : (0 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by positivity
  have hba_lt : b.val < a.val * ((2 ^ 200 : ℕ) : ℝ) := by nlinarith
  have hhib_lt : hi.val < b.val * ((2 ^ 200 : ℕ) : ℝ) := by nlinarith
  have halo_lt : a.val < lo.val * ((2 ^ 200 : ℕ) : ℝ) := by linarith
  have ht1 := logRatHi22_sound hb ha hab hba_lt
  have ht2 : (hi.val / wHi.val) * Real.log (hi.val / b.val) ≤
      (ceilDiv ((hi.div wHi).num * SwAuditChunks.logRatHi22 hi b) ((hi.div wHi).den : ℤ) : ℝ) / (SW22 : ℝ) := by
    have hlog := logRatHi22_sound hhi_pos hb (by linarith) hhib_lt
    have hrHi_wf : (hi.div wHi).WF := RatQ.div_wf hi wHi
    have hrHi_val : (hi.div wHi).val = hi.val / wHi.val :=
      RatQ.div_val hhi_wf hwHi_wf (RatQ.num_pos_of_isPos hwHi).ne'
    have hcd := le_ceilDiv_real ((hi.div wHi).num * SwAuditChunks.logRatHi22 hi b) (Int.natCast_pos.mpr hrHi_wf)
    push_cast at hcd
    calc (hi.val / wHi.val) * Real.log (hi.val / b.val)
        ≤ (hi.val / wHi.val) * ((SwAuditChunks.logRatHi22 hi b : ℝ) / (SW22 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (div_nonneg (by linarith) hwHi_pos.le)
      _ = (((hi.div wHi).num : ℝ) * (SwAuditChunks.logRatHi22 hi b : ℝ) / ((hi.div wHi).den : ℝ)) / (SW22 : ℝ) := by
          rw [← hrHi_val]; unfold RatQ.val; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcd SW22_real_pos.le
  have ht3 : (((lo.div wLo).num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat) /
      ((lo.div wLo).den : ℤ) : ℤ) : ℝ) / (SW22 : ℝ) ≤ (lo.val / wLo.val) * Real.log (a.val / lo.val) := by
    obtain ⟨hden_pos, hge, hltN, hratio⟩ := rat_ratio_nat_bounds ha hlo (by linarith) halo_lt
    have hlog := logPosLo22_sound hden_pos hge hltN
    rw [hratio] at hlog
    have hrLo_wf : (lo.div wLo).WF := RatQ.div_wf lo wLo
    have hrLo_val : (lo.div wLo).val = lo.val / wLo.val :=
      RatQ.div_val hlo_wf hwLo_wf (RatQ.num_pos_of_isPos hwLo).ne'
    have hed := ediv_real_le ((lo.div wLo).num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat))
      (Int.natCast_pos.mpr hrLo_wf)
    push_cast at hed
    calc (((lo.div wLo).num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat) /
            ((lo.div wLo).den : ℤ) : ℤ) : ℝ) / (SW22 : ℝ)
        ≤ (((lo.div wLo).num : ℝ) * (logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat) : ℝ) /
            ((lo.div wLo).den : ℝ)) / (SW22 : ℝ) := div_le_div_of_nonneg_right hed SW22_real_pos.le
      _ = (lo.val / wLo.val) * ((logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat) : ℝ) / (SW22 : ℝ)) := by
          rw [← hrLo_val]; unfold RatQ.val; ring
      _ ≤ (lo.val / wLo.val) * Real.log (a.val / lo.val) :=
          mul_le_mul_of_nonneg_left hlog (div_nonneg hlo_pos.le hwLo_pos.le)
  set area := SwAuditChunks.logRatHi22 b a +
    ceilDiv ((hi.div wHi).num * SwAuditChunks.logRatHi22 hi b) ((hi.div wHi).den : ℤ) -
    ((lo.div wLo).num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat)) / ((lo.div wLo).den : ℤ)
  set fallback := SwAuditChunks.logRatHi22 hi lo
  have harea : windowIntegral a.val b.val wLo.val wHi.val ≤ (area : ℝ) / (SW22 : ℝ) := by
    unfold windowIntegral; rw [← hhi_val, ← hlo_val]
    dsimp [area]; rw [Int.cast_sub, Int.cast_add, sub_div, add_div]; linarith
  have hfb : windowIntegral a.val b.val wLo.val wHi.val ≤ (fallback : ℝ) / (SW22 : ℝ) :=
    hwi_fb.trans (logRatHi22_sound hhi_pos hlo (by linarith) hhi_lt)
  set res := if bleInt area fallback then area else fallback
  have hres : windowIntegral a.val b.val wLo.val wHi.val ≤ (res : ℝ) / (SW22 : ℝ) := by
    dsimp [res]; split_ifs
    · exact harea
    · exact hfb
  have hres_nn : 0 ≤ res := by
    have h1 := hwi_nn.trans hres
    have h2 : (0 : ℝ) ≤ (res : ℝ) := (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith [SW22_real_pos]) |>.1
    exact_mod_cast h2
  simp only [bleInt_eq, decide_eq_true hres_nn, ↓reduceIte]
  exact ⟨hres_nn, hres⟩

/-! ## Section 2: `trapEnvFast18_sound` & `trapEnvFast22_sound` -/

theorem trapezoidFourierEnvelope_nonneg {a b wLo wHi ξ : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) :
    0 ≤ trapezoidFourierEnvelope a b wLo wHi ξ := by
  unfold trapezoidFourierEnvelope
  have hwi := windowIntegral_nonneg hwLo hwHi hlo hab
  split_ifs with hξ
  · exact hwi
  · push Not at hξ
    have ha : 0 < a := by linarith
    have hb : 0 < b := by linarith
    have hhi : 0 < b + wHi := by linarith
    have h1 : 0 ≤ (2 / a) / ξ := by positivity
    have hvar1 : 0 ≤ (a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo := by
      refine div_nonneg (mul_nonneg hlo.le ?_) hwLo.le
      have := one_div_le_one_div_of_le (sq_pos_of_pos hlo) (by nlinarith : (a - wLo) ^ 2 ≤ a ^ 2); linarith
    have hvar2 : 0 ≤ 1 / a ^ 2 - 1 / b ^ 2 := by
      have := one_div_le_one_div_of_le (sq_pos_of_pos ha) (by nlinarith : a ^ 2 ≤ b ^ 2); linarith
    have hvar3 : 0 ≤ (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi := by
      refine div_nonneg (mul_nonneg hhi.le ?_) hwHi.le
      have := one_div_le_one_div_of_le (sq_pos_of_pos hb) (by nlinarith : b ^ 2 ≤ (b + wHi) ^ 2); linarith
    have hjumps : 0 ≤ (1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi := by positivity
    have h2 : 0 ≤ (((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
        ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
          (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi)) / ξ ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg ξ)
    have h3 : 0 ≤ 1 / a - 1 / b := by have := one_div_le_one_div_of_le ha hab; linarith
    have hp : 0 ≤ (min (1 / a) ((2 / (wLo * (a - wLo))) / ξ) +
        min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / ξ) +
        min (1 / a - 1 / b) ((2 / a ^ 2) / ξ)) / ξ :=
      div_nonneg (add_nonneg (add_nonneg (le_min (by positivity) (by positivity))
        (le_min (by positivity) (by positivity))) (le_min h3 (by positivity))) hξ.le
    exact le_min (le_min hwi (le_min h1 h2)) hp

private lemma trapEnvFast_scale_sound {S : ℤ} (hS : 0 < S)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {zeroS firstS secondS m1 m2 m3 v1 v2 v3 : ℤ}
    (h0 : windowIntegral a b wLo wHi ≤ (zeroS : ℝ) / (S : ℝ))
    (h1 : 2 / a ≤ (firstS : ℝ) / (S : ℝ))
    (h2 : ((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
          ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
            (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi) ≤ (secondS : ℝ) / (S : ℝ))
    (hm1 : 1 / a ≤ (m1 : ℝ) / (S : ℝ)) (hm2 : 1 / b ≤ (m2 : ℝ) / (S : ℝ))
    (hm3 : 1 / a - 1 / b ≤ (m3 : ℝ) / (S : ℝ))
    (hv1 : 2 / (wLo * (a - wLo)) ≤ (v1 : ℝ) / (S : ℝ))
    (hv2 : 2 * (b + wHi) / (wHi * b ^ 2) ≤ (v2 : ℝ) / (S : ℝ))
    (hv3 : 2 / a ^ 2 ≤ (v3 : ℝ) / (S : ℝ))
    {p q : ℕ} (hq : 0 < q) :
    let out :=
      if p == 0 then zeroS
      else
        let pI : ℤ := (p : ℤ); let qI : ℤ := (q : ℤ)
        let e1 := ceilDiv (firstS * qI) pI
        let e2 := ceilDiv (secondS * qI * qI) (pI * pI)
        let env0 := if bleInt e1 e2 then e1 else e2
        let env1 := if bleInt zeroS env0 then zeroS else env0
        let w1 := ceilDiv (v1 * qI) pI; let p1 := if bleInt m1 w1 then m1 else w1
        let w2 := ceilDiv (v2 * qI) pI; let p2 := if bleInt m2 w2 then m2 else w2
        let w3 := ceilDiv (v3 * qI) pI; let p3 := if bleInt m3 w3 then m3 else w3
        let pe := ceilDiv ((p1 + p2 + p3) * qI) pI
        if bleInt env1 pe then env1 else pe
    0 ≤ out ∧ trapezoidFourierEnvelope a b wLo wHi ((p : ℝ) / (q : ℝ)) ≤ (out : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hnn := trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab (ξ := (p : ℝ) / (q : ℝ))
  have hbound :
      trapezoidFourierEnvelope a b wLo wHi ((p : ℝ) / (q : ℝ)) ≤
        ((if p == 0 then zeroS
          else
            let pI : ℤ := (p : ℤ); let qI : ℤ := (q : ℤ)
            let e1 := ceilDiv (firstS * qI) pI
            let e2 := ceilDiv (secondS * qI * qI) (pI * pI)
            let env0 := if bleInt e1 e2 then e1 else e2
            let env1 := if bleInt zeroS env0 then zeroS else env0
            let w1 := ceilDiv (v1 * qI) pI; let p1 := if bleInt m1 w1 then m1 else w1
            let w2 := ceilDiv (v2 * qI) pI; let p2 := if bleInt m2 w2 then m2 else w2
            let w3 := ceilDiv (v3 * qI) pI; let p3 := if bleInt m3 w3 then m3 else w3
            let pe := ceilDiv ((p1 + p2 + p3) * qI) pI
            if bleInt env1 pe then env1 else pe : ℤ) : ℝ) / (S : ℝ) := by
    by_cases hp : p = 0
    · subst hp
      simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
      unfold trapezoidFourierEnvelope; simp only [le_refl, ↓reduceIte]; exact h0
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
      have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_pos
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hξ : 0 < (p : ℝ) / (q : ℝ) := div_pos hpR hqR
      have hne0 : (p == 0) = false := beq_false_of_ne hp
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      unfold trapezoidFourierEnvelope; simp only [not_le.mpr hξ, ↓reduceIte]
      have hdiv_step : ∀ (x : ℝ) (v : ℤ), x ≤ (v : ℝ) / (S : ℝ) →
          x / ((p : ℝ) / (q : ℝ)) ≤ (ceilDiv (v * (q : ℤ)) (p : ℤ) : ℝ) / (S : ℝ) := fun x v hxv => by
        have hcd := le_ceilDiv_real (v * (q : ℤ)) hpZ
        push_cast at hcd
        calc x / ((p : ℝ) / (q : ℝ))
            ≤ ((v : ℝ) / (S : ℝ)) / ((p : ℝ) / (q : ℝ)) := div_le_div_of_nonneg_right hxv hξ.le
          _ = ((v : ℝ) * (q : ℝ) / (p : ℝ)) / (S : ℝ) := by field_simp [hSR.ne', hpR.ne', hqR.ne']
          _ ≤ (ceilDiv (v * (q : ℤ)) (p : ℤ) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcd hSR.le
      have he1 := hdiv_step _ _ h1
      have he2 : (((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
            ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
              (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi)) / ((p : ℝ) / (q : ℝ)) ^ 2 ≤
          (ceilDiv (secondS * (q : ℤ) * (q : ℤ)) ((p : ℤ) * (p : ℤ)) : ℝ) / (S : ℝ) := by
        have hcd := le_ceilDiv_real (secondS * (q : ℤ) * (q : ℤ)) (mul_pos hpZ hpZ)
        push_cast at hcd
        calc _ ≤ ((secondS : ℝ) / (S : ℝ)) / ((p : ℝ) / (q : ℝ)) ^ 2 := div_le_div_of_nonneg_right h2 (sq_nonneg _)
          _ = ((secondS : ℝ) * (q : ℝ) * (q : ℝ) / ((p : ℝ) * (p : ℝ))) / (S : ℝ) := by field_simp [hSR.ne', hpR.ne', hqR.ne']
          _ ≤ _ := div_le_div_of_nonneg_right hcd hSR.le
      have hp1 : min (1 / a) ((2 / (wLo * (a - wLo))) / ((p : ℝ) / (q : ℝ))) ≤
          ((if bleInt m1 (ceilDiv (v1 * (q : ℤ)) (p : ℤ)) then m1 else ceilDiv (v1 * (q : ℤ)) (p : ℤ) : ℤ) : ℝ) / (S : ℝ) := by
        split_ifs
        · exact (min_le_left _ _).trans hm1
        · exact (min_le_right _ _).trans (hdiv_step _ _ hv1)
      have hp2 : min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / ((p : ℝ) / (q : ℝ))) ≤
          ((if bleInt m2 (ceilDiv (v2 * (q : ℤ)) (p : ℤ)) then m2 else ceilDiv (v2 * (q : ℤ)) (p : ℤ) : ℤ) : ℝ) / (S : ℝ) := by
        split_ifs
        · exact (min_le_left _ _).trans hm2
        · exact (min_le_right _ _).trans (hdiv_step _ _ hv2)
      have hp3 : min (1 / a - 1 / b) ((2 / a ^ 2) / ((p : ℝ) / (q : ℝ))) ≤
          ((if bleInt m3 (ceilDiv (v3 * (q : ℤ)) (p : ℤ)) then m3 else ceilDiv (v3 * (q : ℤ)) (p : ℤ) : ℤ) : ℝ) / (S : ℝ) := by
        split_ifs
        · exact (min_le_left _ _).trans hm3
        · exact (min_le_right _ _).trans (hdiv_step _ _ hv3)
      set p1 := if bleInt m1 (ceilDiv (v1 * (q : ℤ)) (p : ℤ)) then m1 else ceilDiv (v1 * (q : ℤ)) (p : ℤ)
      set p2 := if bleInt m2 (ceilDiv (v2 * (q : ℤ)) (p : ℤ)) then m2 else ceilDiv (v2 * (q : ℤ)) (p : ℤ)
      set p3 := if bleInt m3 (ceilDiv (v3 * (q : ℤ)) (p : ℤ)) then m3 else ceilDiv (v3 * (q : ℤ)) (p : ℤ)
      have hpe := hdiv_step ((p1 : ℝ) / (S : ℝ) + (p2 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) (p1 + p2 + p3) (by push_cast; rw [add_div, add_div])
      set e1 := ceilDiv (firstS * (q : ℤ)) (p : ℤ)
      set e2 := ceilDiv (secondS * (q : ℤ) * (q : ℤ)) ((p : ℤ) * (p : ℤ))
      set env0 := if bleInt e1 e2 then e1 else e2
      set env1 := if bleInt zeroS env0 then zeroS else env0
      have henv0 : min ((2 / a) / ((p : ℝ) / (q : ℝ)))
          ((((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
            ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
              (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi)) / ((p : ℝ) / (q : ℝ)) ^ 2) ≤
          (env0 : ℝ) / (S : ℝ) := by
        dsimp [env0]; split_ifs
        · exact (min_le_left _ _).trans he1
        · exact (min_le_right _ _).trans he2
      have henv1 : min (windowIntegral a b wLo wHi)
          (min ((2 / a) / ((p : ℝ) / (q : ℝ)))
            ((((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
              ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
                (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi)) / ((p : ℝ) / (q : ℝ)) ^ 2)) ≤
          (env1 : ℝ) / (S : ℝ) := by
        dsimp [env1]; split_ifs
        · exact (min_le_left _ _).trans h0
        · exact (min_le_right _ _).trans henv0
      split_ifs
      · exact (min_le_left _ _).trans henv1
      · exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right (add_le_add (add_le_add hp1 hp2) hp3) hξ.le).trans hpe)
  refine ⟨?_, hbound⟩
  have h1 := hnn.trans hbound
  have h2 : (0 : ℝ) ≤ _ := (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith) |>.1
  exact_mod_cast h2

theorem trapEnvFast18_sound
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {zero18 first18 second18 m1 m2 m3 v1 v2 v3 : ℤ}
    (h0 : windowIntegral a b wLo wHi ≤ (zero18 : ℝ) / (SW18 : ℝ))
    (h1 : 2 / a ≤ (first18 : ℝ) / (SW18 : ℝ))
    (h2 : ((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
          ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
            (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi) ≤ (second18 : ℝ) / (SW18 : ℝ))
    (hm1 : 1 / a ≤ (m1 : ℝ) / (SW18 : ℝ)) (hm2 : 1 / b ≤ (m2 : ℝ) / (SW18 : ℝ))
    (hm3 : 1 / a - 1 / b ≤ (m3 : ℝ) / (SW18 : ℝ))
    (hv1 : 2 / (wLo * (a - wLo)) ≤ (v1 : ℝ) / (SW18 : ℝ))
    (hv2 : 2 * (b + wHi) / (wHi * b ^ 2) ≤ (v2 : ℝ) / (SW18 : ℝ))
    (hv3 : 2 / a ^ 2 ≤ (v3 : ℝ) / (SW18 : ℝ))
    {p q : ℕ} (hq : 0 < q) :
    0 ≤ trapEnvFast18 zero18 first18 second18 m1 m2 m3 v1 v2 v3 p q ∧
    trapezoidFourierEnvelope a b wLo wHi ((p : ℝ) / (q : ℝ)) ≤
      (trapEnvFast18 zero18 first18 second18 m1 m2 m3 v1 v2 v3 p q : ℝ) / (SW18 : ℝ) :=
  trapEnvFast_scale_sound SW18_pos hwLo hwHi hlo hab h0 h1 h2 hm1 hm2 hm3 hv1 hv2 hv3 hq

theorem trapEnvFast22_sound
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {zero22 first22 second22 m1 m2 m3 v1 v2 v3 : ℤ}
    (h0 : windowIntegral a b wLo wHi ≤ (zero22 : ℝ) / (SW22 : ℝ))
    (h1 : 2 / a ≤ (first22 : ℝ) / (SW22 : ℝ))
    (h2 : ((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
          ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
            (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi) ≤ (second22 : ℝ) / (SW22 : ℝ))
    (hm1 : 1 / a ≤ (m1 : ℝ) / (SW22 : ℝ)) (hm2 : 1 / b ≤ (m2 : ℝ) / (SW22 : ℝ))
    (hm3 : 1 / a - 1 / b ≤ (m3 : ℝ) / (SW22 : ℝ))
    (hv1 : 2 / (wLo * (a - wLo)) ≤ (v1 : ℝ) / (SW22 : ℝ))
    (hv2 : 2 * (b + wHi) / (wHi * b ^ 2) ≤ (v2 : ℝ) / (SW22 : ℝ))
    (hv3 : 2 / a ^ 2 ≤ (v3 : ℝ) / (SW22 : ℝ))
    {p q : ℕ} (hq : 0 < q) :
    0 ≤ trapEnvFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 p q ∧
    trapezoidFourierEnvelope a b wLo wHi ((p : ℝ) / (q : ℝ)) ≤
      (trapEnvFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 p q : ℝ) / (SW22 : ℝ) :=
  trapEnvFast_scale_sound SW22_pos hwLo hwHi hlo hab h0 h1 h2 hm1 hm2 hm3 hv1 hv2 hv3 hq

/-! ## Section 3: `zeroIntervalCoeff18_sound` & `buildWideBins_{wide,cum}_sound` -/

private lemma validZeroIntervalCoeff_mono_shift {α span centre coeff s1 s2 : ℝ}
    (h : ValidZeroIntervalCoeff α span centre coeff s1) (hle : s1 ≤ s2) :
    ValidZeroIntervalCoeff α span centre coeff s2 := by
  rcases h with ⟨h1, h2⟩ | ⟨E, hE, hker, hc, hs⟩
  · exact Or.inl ⟨h1, h2.trans hle⟩
  · exact Or.inr ⟨E, hE, hker, hc, hs.trans hle⟩

private lemma foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (Q : β → Prop)
    (hstep : ∀ a b, P a → Q b → P (f a b)) :
    ∀ (l : List β) (init : α), (∀ b ∈ l, Q b) → P init → P (l.foldl f init)
  | [], _, _, hp => hp
  | b :: bs, init, hq, hp =>
    foldl_inv P f Q hstep bs (f init b) (fun x hx => hq x (List.mem_cons_of_mem _ hx))
      (hstep init b hp (hq b List.mem_cons_self))

theorem zeroIntervalCoeff18_sound {span centre α : RatQ}
    (hspan : span.isNonneg = true) (hcentre : centre.isNonneg = true) (hα : α.isPos = true)
    (hbd : centre.val + span.val / 2 + 5 * α.val ≤ 20000) :
    let r := zeroIntervalCoeff18 span centre α
    r.1.isPos = true ∧ 0 ≤ r.2 ∧
    ValidZeroIntervalCoeff α.val span.val centre.val r.1.val ((r.2 : ℝ) / (SW18 : ℝ)) := by
  have hs_wf := RatQ.wf_of_isNonneg hspan
  have hc_wf := RatQ.wf_of_isNonneg hcentre
  have hα_wf := RatQ.wf_of_isPos hα
  have hs_nn := RatQ.isNonneg_val hspan
  have hc_nn := RatQ.isNonneg_val hcentre
  have hα_pos := RatQ.isPos_val hα
  unfold zeroIntervalCoeff18; dsimp only
  set halfSpan := span.div (RatQ.ofNat 2)
  have hhs_wf : halfSpan.WF := RatQ.div_wf span (RatQ.ofNat 2)
  have hhs_val : halfSpan.val = span.val / 2 := by
    simpa [halfSpan, RatQ.ofNat_val] using RatQ.div_val hs_wf (RatQ.ofNat_wf 2) (by decide)
  set f0 := ((α.mul α).add (halfSpan.mul halfSpan)).div (α.mul (RatQ.ofNat 2))
  have hf0_wf : f0.WF := RatQ.div_wf _ _
  have hf0_val : f0.val = (α.val ^ 2 + (span.val / 2) ^ 2) / (2 * α.val) := by
    have h2α_wf : (α.mul (RatQ.ofNat 2)).WF := RatQ.mul_wf _ _
    have h2α_val : (α.mul (RatQ.ofNat 2)).val = α.val * 2 := by
      simpa [RatQ.ofNat_val] using RatQ.mul_val hα_wf (RatQ.ofNat_wf 2)
    have hnum_val : ((α.mul α).add (halfSpan.mul halfSpan)).val = α.val ^ 2 + (span.val / 2) ^ 2 := by
      rw [RatQ.add_val (RatQ.mul_wf _ _) (RatQ.mul_wf _ _),
          RatQ.mul_val hα_wf hα_wf, RatQ.mul_val hhs_wf hhs_wf, hhs_val]; ring
    rw [show f0.val = ((α.mul α).add (halfSpan.mul halfSpan)).val / (α.mul (RatQ.ofNat 2)).val from
      RatQ.div_val (RatQ.add_wf _ _) h2α_wf (ratQ_num_ne_zero_of_pos (by linarith)), hnum_val, h2α_val]; ring
  have hf0_pos : f0.isPos = true := ratQ_isPos_of_wf_pos hf0_wf (by rw [hf0_val]; positivity)
  set P : RatQ × RatQ → Prop := fun acc =>
    acc.1.isPos = true ∧ acc.2.isNonneg = true ∧
    acc.2.val ≤ centre.val + span.val / 2 + 5 * α.val ∧
    ValidZeroIntervalCoeff α.val span.val centre.val acc.1.val (Real.log (1 + acc.2.val / 4))
  set step : RatQ × RatQ → ℕ → RatQ × RatQ := fun x mult =>
    match x with
    | (bf, bo) =>
      have ext := α.mul (RatQ.ofNat mult)
      have ker := ({ num := 314, den := 100 } : RatQ).sub ((α.div ext).add (α.div (span.add ext)))
      if ker.isPos = true then
        have integ := (span.add (ext.mul (RatQ.ofNat 2))).div (ker.mul (RatQ.ofNat 2))
        if integ.lt bf = true then (integ, (centre.add halfSpan).add ext) else (bf, bo)
      else (bf, bo)
  have hfold : P (([2, 3, 4, 5] : List ℕ).foldl step (f0, centre)) := by
    refine foldl_inv P step (fun m => 1 ≤ m ∧ m ≤ 5) (fun acc mult hacc hm => ?_)
      [2, 3, 4, 5] (f0, centre) (by simp) ⟨hf0_pos, hcentre, by linarith, Or.inl ⟨by rw [hf0_val], le_rfl⟩⟩
    rcases acc with ⟨bf, bo⟩
    dsimp only [step]
    set ext := α.mul (RatQ.ofNat mult)
    set ker := (⟨314, 100⟩ : RatQ).sub ((α.div ext).add (α.div (span.add ext)))
    by_cases hker : ker.isPos = true
    · simp only [hker, ↓reduceIte]
      have hext_wf : ext.WF := RatQ.mul_wf _ _
      have hext_val : ext.val = α.val * (mult : ℝ) := by
        simpa [ext, RatQ.ofNat_val] using RatQ.mul_val hα_wf (RatQ.ofNat_wf mult)
      have hext_pos : 0 < ext.val := by
        rw [hext_val]
        have hm1 : (1 : ℝ) ≤ (mult : ℝ) := by exact_mod_cast hm.1
        positivity
      have hse_wf : (span.add ext).WF := RatQ.add_wf _ _
      have hse_val : (span.add ext).val = span.val + ext.val := RatQ.add_val hs_wf hext_wf
      have hker_wf := RatQ.wf_of_isPos hker
      have hker_pos := RatQ.isPos_val hker
      have h314_wf : (⟨314, 100⟩ : RatQ).WF := by unfold RatQ.WF; norm_num
      have hker_val : ker.val = (314 / 100 : ℝ) - α.val / ext.val - α.val / (span.val + ext.val) := by
        dsimp [ker]
        rw [RatQ.sub_val h314_wf (RatQ.add_wf _ _),
            RatQ.add_val (RatQ.div_wf _ _) (RatQ.div_wf _ _),
            RatQ.div_val hα_wf hext_wf (ratQ_num_ne_zero_of_pos hext_pos),
            RatQ.div_val hα_wf hse_wf (ratQ_num_ne_zero_of_pos (by linarith)), hse_val]
        unfold RatQ.val; norm_num; ring
      set integ := (span.add (ext.mul (RatQ.ofNat 2))).div (ker.mul (RatQ.ofNat 2))
      by_cases hlt : RatQ.lt integ bf = true
      · simp only [hlt, ↓reduceIte]
        have hint_wf : integ.WF := RatQ.div_wf _ _
        have h2k_wf : (ker.mul (RatQ.ofNat 2)).WF := RatQ.mul_wf _ _
        have h2k_val : (ker.mul (RatQ.ofNat 2)).val = ker.val * 2 := by
          simpa [RatQ.ofNat_val] using RatQ.mul_val hker_wf (RatQ.ofNat_wf 2)
        have hint_val : integ.val = (span.val + 2 * ext.val) / (2 * ker.val) := by
          dsimp [integ]
          rw [RatQ.div_val (RatQ.add_wf _ _) h2k_wf (ratQ_num_ne_zero_of_pos (by linarith)),
              RatQ.add_val hs_wf (RatQ.mul_wf _ _),
              RatQ.mul_val hext_wf (RatQ.ofNat_wf 2), RatQ.ofNat_val, h2k_val]; ring
        have hint_pos : integ.isPos = true := ratQ_isPos_of_wf_pos hint_wf (by rw [hint_val]; positivity)
        set off := (centre.add halfSpan).add ext
        have hoff_wf : off.WF := RatQ.add_wf _ _
        have hoff_val : off.val = centre.val + span.val / 2 + ext.val := by
          dsimp [off]; rw [RatQ.add_val (RatQ.add_wf _ _) hext_wf, RatQ.add_val hc_wf hhs_wf, hhs_val]
        have hoff_nn : off.isNonneg = true := ratQ_isNonneg_of_wf_nonneg hoff_wf (by linarith)
        have hoff_le : off.val ≤ centre.val + span.val / 2 + 5 * α.val := by
          have hmR : (mult : ℝ) ≤ 5 := by exact_mod_cast hm.2
          rw [hoff_val, hext_val]; nlinarith
        exact ⟨hint_pos, hoff_nn, hoff_le, Or.inr ⟨ext.val, hext_pos, by linarith, by rw [hint_val, hker_val], by rw [hoff_val]⟩⟩
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact hacc
    · simp only [hker, Bool.false_eq_true, ↓reduceIte]; exact hacc
  generalize hfp : List.foldl step (f0, centre) [2, 3, 4, 5] = pr at hfold ⊢
  rcases pr with ⟨bestF, bestOff⟩
  dsimp only [P] at hfold
  obtain ⟨hbf_pos, hbo_nn, hbo_le, hval⟩ := hfold
  set shiftNum := (RatQ.ofNat 1).add (bestOff.div (RatQ.ofNat 4))
  have hsn_wf : shiftNum.WF := RatQ.add_wf _ _
  have hsn_val : shiftNum.val = 1 + bestOff.val / 4 := by
    dsimp [shiftNum]
    rw [RatQ.add_val (RatQ.ofNat_wf 1) (RatQ.div_wf _ _), RatQ.ofNat_val,
        RatQ.div_val (RatQ.wf_of_isNonneg hbo_nn) (RatQ.ofNat_wf 4) (by decide), RatQ.ofNat_val]; norm_num
  have hbo_val_nn := RatQ.isNonneg_val hbo_nn
  have hsn_pos : shiftNum.isPos = true := ratQ_isPos_of_wf_pos hsn_wf (by linarith)
  have hsn_lt : shiftNum.val < (RatQ.ofNat 1).val * ((2 ^ 200 : ℕ) : ℝ) := by
    rw [RatQ.ofNat_val, Nat.cast_one, one_mul]
    have h200 : (5002 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by norm_num
    linarith
  have hlog := logRatHi18_sound hsn_pos (by decide : (RatQ.ofNat 1).isPos = true)
    (by rw [RatQ.ofNat_val]; simpa using (by linarith : (1 : ℝ) ≤ shiftNum.val)) hsn_lt
  rw [RatQ.ofNat_val, Nat.cast_one, div_one, hsn_val] at hlog
  have hsh_nn : 0 ≤ logRatHi18 shiftNum (RatQ.ofNat 1) := by
    have h1 := (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + bestOff.val / 4)).trans hlog
    have h2 : (0 : ℝ) ≤ (logRatHi18 shiftNum (RatQ.ofNat 1) : ℝ) :=
      (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith [SW18_real_pos]) |>.1
    exact_mod_cast h2
  exact ⟨hbf_pos, hsh_nn, validZeroIntervalCoeff_mono_shift hval hlog⟩

private lemma goWide_sound {rad wid α : RatQ}
    (hwid : wid.isPos = true) (hwid_hi : wid.val ≤ 100)
    (hα : α.isPos = true) (hα_hi : α.val ≤ 5 / 2) :
    ∀ (fuel : ℕ) (x : RatQ) (acc : List (ℕ × ℕ × ℤ × RatQ)) (binsAcc : List (ℝ × ℝ × ℝ × ℝ)),
      x.isNonneg = true → rad.val ≤ x.val →
      binsAcc.length = acc.length →
      (∀ b4 ∈ binsAcc, 0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
        ValidZeroIntervalCoeff α.val (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2) →
      (∀ ξ : ℝ, rad.val < ξ → ξ < x.val → ∃ b4 ∈ binsAcc, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1) →
      (∀ (j : ℕ) (hj1 : j < acc.length) (hj2 : j < binsAcc.length),
        let row := acc[j]'hj1; let b4 := binsAcc[j]'hj2
        0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = b4.1 ∧
        row.2.2.2.isPos = true ∧ row.2.2.2.val = 2 * b4.2.2.1 ∧
        0 ≤ row.2.2.1 ∧ b4.2.2.2 = (row.2.2.1 : ℝ) / (SW18 : ℝ)) →
      let res := buildWideBins.goWide wid α fuel x acc
      res.2.WF ∧
      ∃ bins : List (ℝ × ℝ × ℝ × ℝ),
        bins.length = res.1.length ∧
        (∀ b4 ∈ bins, 0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
          ValidZeroIntervalCoeff α.val (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2) ∧
        (∀ ξ : ℝ, rad.val < ξ → ξ < res.2.val + wid.val → ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1) ∧
        (∀ (j : ℕ) (hj1 : j < res.1.length) (hj2 : j < bins.length),
          let row := res.1[j]'hj1; let b4 := bins[j]'hj2
          0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = b4.1 ∧
          row.2.2.2.isPos = true ∧ row.2.2.2.val = 2 * b4.2.2.1 ∧
          0 ≤ row.2.2.1 ∧ b4.2.2.2 = (row.2.2.1 : ℝ) / (SW18 : ℝ)) := by
  have hwid_wf := RatQ.wf_of_isPos hwid
  have hwid_pos := RatQ.isPos_val hwid
  intro fuel
  induction fuel with
  | zero =>
    intro x acc binsAcc hx _ hlen hval hcov hcor
    rw [buildWideBins.goWide.eq_1]
    have hx_wf := RatQ.wf_of_isNonneg hx
    refine ⟨RatQ.sub_wf x wid, binsAcc.reverse, by simp [hlen],
      fun b4 hb => hval b4 (List.mem_reverse.mp hb), ?_, ?_⟩
    · intro ξ h1 h2
      rw [RatQ.sub_val hx_wf hwid_wf, sub_add_cancel] at h2
      obtain ⟨b4, hb, hle1, hle2⟩ := hcov ξ h1 h2
      exact ⟨b4, List.mem_reverse.mpr hb, hle1, hle2⟩
    · intro j hj1 hj2
      simp only [List.getElem_reverse]
      have h1 : acc.length - 1 - j < acc.length := by simp at hj1; lia
      have h2 : binsAcc.length - 1 - j < binsAcc.length := by simp at hj2; lia
      have hrow : acc.reverse[j]'hj1 = acc[acc.length - 1 - j]'h1 := List.getElem_reverse ..
      have hbin : binsAcc.reverse[j]'hj2 = binsAcc[acc.length - 1 - j]'(by lia) := by
        rw [List.getElem_reverse]; congr 1; lia
      simpa [hlen] using hcor (acc.length - 1 - j) h1 (by lia)
  | succ f ih =>
    intro x acc binsAcc hx hrx hlen hval hcov hcor
    rw [buildWideBins.goWide.eq_2]; dsimp only
    have hx_wf := RatQ.wf_of_isNonneg hx
    have hx_nn := RatQ.isNonneg_val hx
    by_cases hlt : RatQ.lt x (RatQ.ofNat 4096) = true
    · simp only [hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hx4096 : x.val < 4096 := by
        simpa [RatQ.ofNat_val] using (RatQ.lt_iff hx_wf (RatQ.ofNat_wf 4096)).mp hlt
      set span := RatQ.max wid (x.div (RatQ.ofNat 5))
      set centre := x.add (span.div (RatQ.ofNat 2))
      have hx5_wf : (x.div (RatQ.ofNat 5)).WF := RatQ.div_wf _ _
      have hx5_val : (x.div (RatQ.ofNat 5)).val = x.val / 5 := by
        simpa [RatQ.ofNat_val] using RatQ.div_val hx_wf (RatQ.ofNat_wf 5) (by decide)
      have hsp_wf : span.WF := RatQ.max_wf wid _ hwid_wf hx5_wf
      have hsp_val : span.val = max wid.val (x.val / 5) := by rw [RatQ.max_val hwid_wf hx5_wf, hx5_val]
      have hsp_pos : 0 < span.val := by rw [hsp_val]; exact lt_of_lt_of_le hwid_pos (le_max_left _ _)
      have hsp_le : span.val ≤ 820 := by rw [hsp_val]; exact max_le (by linarith) (by linarith)
      have hsp_nn : span.isNonneg = true := ratQ_isNonneg_of_wf_nonneg hsp_wf hsp_pos.le
      have hce_wf : centre.WF := RatQ.add_wf _ _
      have hce_val : centre.val = x.val + span.val / 2 := by
        dsimp [centre]
        rw [RatQ.add_val hx_wf (RatQ.div_wf _ _), RatQ.div_val hsp_wf (RatQ.ofNat_wf 2) (by decide), RatQ.ofNat_val]; norm_num
      have hce_nn : centre.isNonneg = true := ratQ_isNonneg_of_wf_nonneg hce_wf (by linarith)
      have hzc := zeroIntervalCoeff18_sound hsp_nn hce_nn hα (by linarith)
      generalize hzpair : zeroIntervalCoeff18 span centre α = zp at hzc ⊢
      rcases zp with ⟨fac, sh⟩
      dsimp only at hzc ⊢
      obtain ⟨hfac_pos, hsh_nn, hvalid⟩ := hzc
      set x' := x.add span
      have hx'_wf : x'.WF := RatQ.add_wf _ _
      have hx'_val : x'.val = x.val + span.val := RatQ.add_val hx_wf hsp_wf
      have hx'_nn : x'.isNonneg = true := ratQ_isNonneg_of_wf_nonneg hx'_wf (by linarith)
      set bNew : ℝ × ℝ × ℝ × ℝ := (x.val, x'.val, fac.val, (sh : ℝ) / (SW18 : ℝ))
      have hbNew_val : 0 ≤ bNew.1 ∧ bNew.1 ≤ bNew.2.1 ∧
          ValidZeroIntervalCoeff α.val (bNew.2.1 - bNew.1) ((bNew.1 + bNew.2.1) / 2) bNew.2.2.1 bNew.2.2.2 := by
        refine ⟨hx_nn, by dsimp [bNew]; linarith, ?_⟩
        rw [show bNew.2.1 - bNew.1 = span.val by dsimp [bNew]; linarith,
            show (bNew.1 + bNew.2.1) / 2 = centre.val by dsimp [bNew]; linarith]
        exact hvalid
      have h2fac_pos : (fac.mul (RatQ.ofNat 2)).isPos = true :=
        ratQ_isPos_of_wf_pos (RatQ.mul_wf _ _) (by
          rw [RatQ.mul_val (RatQ.wf_of_isPos hfac_pos) (RatQ.ofNat_wf 2), RatQ.ofNat_val]
          have := RatQ.isPos_val hfac_pos; positivity)
      refine ih x' ((x.num.toNat, x.den, sh, fac.mul (RatQ.ofNat 2)) :: acc) (bNew :: binsAcc)
        hx'_nn (by linarith) (by simp [hlen]) ?_ ?_ ?_
      · intro b4 hb; rcases List.mem_cons.mp hb with rfl | hb'
        · exact hbNew_val
        · exact hval b4 hb'
      · intro ξ h1 h2
        by_cases hξx : ξ < x.val
        · obtain ⟨b4, hb, hle1, hle2⟩ := hcov ξ h1 hξx
          exact ⟨b4, List.mem_cons_of_mem _ hb, hle1, hle2⟩
        · push Not at hξx; exact ⟨bNew, List.mem_cons_self, hξx, h2.le⟩
      · intro j hj1 hj2
        cases j with
        | zero =>
          dsimp [bNew]
          refine ⟨hx_wf, RatQ.toNat_num_div_den (RatQ.num_nonneg_of_isNonneg hx), h2fac_pos, ?_, hsh_nn, rfl⟩
          rw [RatQ.mul_val (RatQ.wf_of_isPos hfac_pos) (RatQ.ofNat_wf 2), RatQ.ofNat_val]; ring
        | succ j' => exact hcor j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
    · simp only [hlt, Bool.not_false, ↓reduceIte]
      refine ⟨RatQ.sub_wf x wid, binsAcc.reverse, by simp [hlen],
        fun b4 hb => hval b4 (List.mem_reverse.mp hb), ?_, ?_⟩
      · intro ξ h1 h2
        rw [RatQ.sub_val hx_wf hwid_wf, sub_add_cancel] at h2
        obtain ⟨b4, hb, hle1, hle2⟩ := hcov ξ h1 h2
        exact ⟨b4, List.mem_reverse.mpr hb, hle1, hle2⟩
      · intro j hj1 hj2
        simp only [List.getElem_reverse]
        have h1 : acc.length - 1 - j < acc.length := by simp at hj1; lia
        simpa [hlen] using hcor (acc.length - 1 - j) h1 (by lia)

theorem buildWideBins_wide_sound {rad wid α : RatQ}
    (hrad : rad.isNonneg = true) (_hrad_hi : rad.val ≤ 100)
    (hwid : wid.isPos = true) (hwid_hi : wid.val ≤ 100)
    (hα : α.isPos = true) (hα_hi : α.val ≤ 5 / 2) :
    let res := buildWideBins rad wid α false
    res.2.WF ∧
    ∃ bins : List (ℝ × ℝ × ℝ × ℝ),
      bins.length = res.1.length ∧
      (∀ b4 ∈ bins, 0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
        ValidZeroIntervalCoeff α.val (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2) ∧
      (∀ ξ : ℝ, rad.val < ξ → ξ < res.2.val + wid.val → ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1) ∧
      (∀ (j : ℕ) (hj1 : j < res.1.length) (hj2 : j < bins.length),
        let row := res.1[j]'hj1; let b4 := bins[j]'hj2
        0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = b4.1 ∧
        row.2.2.2.isPos = true ∧ row.2.2.2.val = 2 * b4.2.2.1 ∧
        0 ≤ row.2.2.1 ∧ b4.2.2.2 = (row.2.2.1 : ℝ) / (SW18 : ℝ)) := by
  unfold buildWideBins
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact goWide_sound hwid hwid_hi hα hα_hi 256 rad [] [] hrad le_rfl rfl
    (by simp) (fun _ h1 h2 => by linarith) (fun _ hj1 _ => by simp at hj1)

private lemma goCum_sound {rad wid α : RatQ}
    (hrad_hi : rad.val ≤ 100)
    (hwid : wid.isPos = true) (hwid_hi : wid.val ≤ 100)
    (hα : α.isPos = true) (hα_hi : α.val ≤ 5 / 2) :
    ∀ (fuel : ℕ) (start stop : RatQ) (acc : List (ℕ × ℕ × ℤ × RatQ)) (eList : List ℝ),
      start.isNonneg = true → stop.isNonneg = true → start.val ≤ stop.val →
      stop.val ≤ max rad.val (start.val + max (wid.val / 8) (start.val / 10)) →
      eList.length = acc.length + 1 →
      (∀ h0 : 0 < eList.length, eList[0]'h0 = 0) →
      (∀ hl : acc.length < eList.length, eList[acc.length]'hl = start.val) →
      (∀ (i j : ℕ) (hi : i < eList.length) (hj : j < eList.length), i ≤ j → eList[i]'hi ≤ eList[j]'hj) →
      (∀ (i : ℕ) (hi : i < acc.length) (hi0 : i < eList.length) (hi1 : i + 1 < eList.length),
        let row := acc.reverse[i]'(by simp [hi])
        0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = eList[i]'hi0 ∧
        row.2.2.2.isPos = true ∧ 0 ≤ row.2.2.1 ∧
        ValidZeroIntervalCoeff α.val (2 * eList[i + 1]'hi1) 0 row.2.2.2.val ((row.2.2.1 : ℝ) / (SW18 : ℝ))) →
      let res := buildWideBins.goCum wid α fuel start stop acc
      res.2.WF ∧ acc.length ≤ res.1.length ∧
      (0 < fuel → start.val < 4096 → 1 ≤ res.1.length) ∧
      ∃ edges : List ℝ,
        edges.length = res.1.length + 1 ∧
        (∀ h0 : 0 < edges.length, edges[0]'h0 = 0) ∧
        (∀ (i j : ℕ) (hi : i < edges.length) (hj : j < edges.length), i ≤ j → edges[i]'hi ≤ edges[j]'hj) ∧
        (∀ hl : res.1.length < edges.length, res.2.val + wid.val ≤ edges[res.1.length]'hl) ∧
        (∀ (i : ℕ) (hi : i < res.1.length) (hi0 : i < edges.length) (hi1 : i + 1 < edges.length),
          let row := res.1[i]'hi
          0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = edges[i]'hi0 ∧
          row.2.2.2.isPos = true ∧ 0 ≤ row.2.2.1 ∧
          ValidZeroIntervalCoeff α.val (2 * edges[i + 1]'hi1) 0 row.2.2.2.val ((row.2.2.1 : ℝ) / (SW18 : ℝ))) := by
  have hwid_wf := RatQ.wf_of_isPos hwid
  have hwid_pos := RatQ.isPos_val hwid
  intro fuel
  induction fuel with
  | zero =>
    intro start stop acc eList hst _ _ _ helen he0 helast hmono hcor
    rw [buildWideBins.goCum.eq_1]
    have hst_wf := RatQ.wf_of_isNonneg hst
    refine ⟨RatQ.sub_wf start wid, by simp, fun hf _ => by lia, eList, by simp [helen], he0, hmono, ?_, ?_⟩
    · intro hl
      rw [RatQ.sub_val hst_wf hwid_wf, sub_add_cancel]
      have hl' : acc.length < eList.length := helen ▸ Nat.lt_succ_self acc.length
      have heq : eList[acc.reverse.length]'hl = eList[acc.length]'hl' := by congr 1; exact List.length_reverse
      rw [heq, helast hl']
    · intro i hi hi0 hi1
      exact hcor i (by simpa using hi) hi0 hi1
  | succ f ih =>
    intro start stop acc eList hst hsp hst_le hsp_bd helen he0 helast hmono hcor
    rw [buildWideBins.goCum.eq_2]; dsimp only
    have hst_wf := RatQ.wf_of_isNonneg hst
    have hsp_wf := RatQ.wf_of_isNonneg hsp
    have hsp_nn := RatQ.isNonneg_val hsp
    by_cases hlt : RatQ.lt start (RatQ.ofNat 4096) = true
    · simp only [hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hst4096 : start.val < 4096 := by
        simpa [RatQ.ofNat_val] using (RatQ.lt_iff hst_wf (RatQ.ofNat_wf 4096)).mp hlt
      set span := stop.mul (RatQ.ofNat 2)
      have hspan_wf : span.WF := RatQ.mul_wf _ _
      have hspan_val : span.val = stop.val * 2 := by
        simpa [span, RatQ.ofNat_val] using RatQ.mul_val hsp_wf (RatQ.ofNat_wf 2)
      have hspan_nn : span.isNonneg = true := ratQ_isNonneg_of_wf_nonneg hspan_wf (by linarith)
      have hsp_lt5000 : stop.val ≤ 4600 := by
        have hm1 : max (wid.val / 8) (start.val / 10) ≤ 410 := max_le (by linarith) (by linarith)
        have hm2 : max rad.val (start.val + max (wid.val / 8) (start.val / 10)) ≤ 4600 :=
          max_le (by linarith) (by linarith)
        linarith
      have hbd20 : (RatQ.ofNat 0).val + span.val / 2 + 5 * α.val ≤ 20000 := by
        rw [RatQ.ofNat_val]; norm_num; linarith
      have hzc := zeroIntervalCoeff18_sound hspan_nn (by decide : (RatQ.ofNat 0).isNonneg = true) hα hbd20
      generalize hzpair : zeroIntervalCoeff18 span (RatQ.ofNat 0) α = zp at hzc ⊢
      rcases zp with ⟨fac, sh⟩
      dsimp only at hzc ⊢
      obtain ⟨hfac_pos, hsh_nn, hvalid⟩ := hzc
      set step := RatQ.max (wid.div (RatQ.ofNat 8)) (stop.div (RatQ.ofNat 10))
      have hw8_wf : (wid.div (RatQ.ofNat 8)).WF := RatQ.div_wf _ _
      have hs10_wf : (stop.div (RatQ.ofNat 10)).WF := RatQ.div_wf _ _
      have hstep_wf : step.WF := RatQ.max_wf _ _ hw8_wf hs10_wf
      have hstep_val : step.val = max (wid.val / 8) (stop.val / 10) := by
        dsimp [step]
        rw [RatQ.max_val hw8_wf hs10_wf,
            RatQ.div_val hwid_wf (RatQ.ofNat_wf 8) (by decide),
            RatQ.div_val hsp_wf (RatQ.ofNat_wf 10) (by decide),
            RatQ.ofNat_val, RatQ.ofNat_val]; norm_num
      have hstep_pos : 0 < step.val := by rw [hstep_val]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      set stop' := stop.add step
      have hsp'_wf : stop'.WF := RatQ.add_wf _ _
      have hsp'_val : stop'.val = stop.val + step.val := RatQ.add_val hsp_wf hstep_wf
      have hsp'_nn : stop'.isNonneg = true := ratQ_isNonneg_of_wf_nonneg hsp'_wf (by linarith)
      have hsp'_bd : stop'.val ≤ max rad.val (stop.val + max (wid.val / 8) (stop.val / 10)) := by
        rw [hsp'_val, hstep_val]; exact le_max_right _ _
      set eList' := eList ++ [stop.val]
      have helen' : eList'.length = ((start.num.toNat, start.den, sh, fac) :: acc).length + 1 := by
        simp [eList', helen]
      have he0' : ∀ h0 : 0 < eList'.length, eList'[0]'h0 = 0 := fun _ => by
        have h00 : 0 < eList.length := by lia
        simpa [eList', List.getElem_append_left h00] using he0 h00
      have hacc_lt : acc.length < eList.length := helen ▸ Nat.lt_succ_self acc.length
      have helast' : ∀ hl : ((start.num.toNat, start.den, sh, fac) :: acc).length < eList'.length,
          eList'[((start.num.toNat, start.den, sh, fac) :: acc).length]'hl = stop.val := fun _ => by
        simp [eList', List.getElem_append_right (le_of_eq helen), helen]
      have hmono' : ∀ (i j : ℕ) (hi : i < eList'.length) (hj : j < eList'.length), i ≤ j →
          eList'[i]'hi ≤ eList'[j]'hj := by
        intro i j hi hj hij
        by_cases hj_old : j < eList.length
        · have hi_old : i < eList.length := Nat.lt_of_le_of_lt hij hj_old
          simp only [eList', List.getElem_append_left hi_old, List.getElem_append_left hj_old]
          exact hmono i j hi_old hj_old hij
        · have hj_eq : j = eList.length := by
            have hj1 : j < eList.length + 1 := by simpa [eList'] using hj
            exact Nat.le_antisymm (Nat.le_of_lt_succ hj1) (Nat.le_of_not_lt hj_old)
          have hr : eList'[j]'hj = stop.val := by simp [eList', hj_eq]
          rw [hr]
          by_cases hi_old : i < eList.length
          · simp only [eList', List.getElem_append_left hi_old]
            have hi_le : i ≤ acc.length := by rw [helen] at hi_old; exact Nat.le_of_lt_succ hi_old
            have h1 := hmono i acc.length hi_old hacc_lt hi_le
            linarith [helast hacc_lt]
          · have hi_eq : i = eList.length := by
              have hi1 : i < eList.length + 1 := by simpa [eList'] using hi
              exact Nat.le_antisymm (Nat.le_of_lt_succ hi1) (Nat.le_of_not_lt hi_old)
            simp [eList', hi_eq]
      have hcor' : ∀ (i : ℕ) (hi : i < ((start.num.toNat, start.den, sh, fac) :: acc).length)
          (hi0 : i < eList'.length) (hi1 : i + 1 < eList'.length),
          let row := ((start.num.toNat, start.den, sh, fac) :: acc).reverse[i]'(by simpa using hi)
          0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = eList'[i]'hi0 ∧
          row.2.2.2.isPos = true ∧ 0 ≤ row.2.2.1 ∧
          ValidZeroIntervalCoeff α.val (2 * eList'[i + 1]'hi1) 0 row.2.2.2.val ((row.2.2.1 : ℝ) / (SW18 : ℝ)) := by
        intro i hi hi0 hi1
        simp only [List.length_cons] at hi
        by_cases hi_old : i < acc.length
        · have hi0_old : i < eList.length := Nat.lt_trans hi_old hacc_lt
          have hi1_old : i + 1 < eList.length := helen ▸ Nat.succ_lt_succ hi_old
          have hrev : ((start.num.toNat, start.den, sh, fac) :: acc).reverse[i]'(by simpa using hi) =
              acc.reverse[i]'(by simp [hi_old]) := by
            simp only [List.reverse_cons]; exact List.getElem_append_left (by simpa using hi_old)
          dsimp only; rw [hrev]
          simp only [eList', List.getElem_append_left hi0_old, List.getElem_append_left hi1_old]
          exact hcor i hi_old hi0_old hi1_old
        · have hi_eq : i = acc.length := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hi_old)
          have hrev : ((start.num.toNat, start.den, sh, fac) :: acc).reverse[i]'(by simpa using hi) =
              (start.num.toNat, start.den, sh, fac) := by
            simp [List.reverse_cons, hi_eq]
          dsimp only; rw [hrev]
          have he_i : eList'[i]'hi0 = start.val := by
            have hlt_e : i < eList.length := hi_eq ▸ hacc_lt
            rw [show eList'[i]'hi0 = eList[i]'hlt_e from List.getElem_append_left hlt_e]
            have heq_idx : eList[i]'hlt_e = eList[acc.length]'hacc_lt := by congr 1
            rw [heq_idx]; exact helast hacc_lt
          have he_i1 : eList'[i + 1]'hi1 = stop.val := by
            simp [eList', hi_eq, helen]
          rw [he_i, he_i1]
          refine ⟨hst_wf, RatQ.toNat_num_div_den (RatQ.num_nonneg_of_isNonneg hst), hfac_pos, hsh_nn, ?_⟩
          rw [show 2 * stop.val = span.val by linarith]
          simpa [RatQ.ofNat_val] using hvalid
      obtain ⟨hwf_r, hlen_r, _, edges, hed_len, hed0, hed_mono, hed_end, hed_cor⟩ :=
        ih stop stop' ((start.num.toNat, start.den, sh, fac) :: acc) eList'
          hsp hsp'_nn (by linarith) hsp'_bd helen' he0' helast' hmono' hcor'
      simp only [List.length_cons] at hlen_r
      exact ⟨hwf_r, Nat.le_of_succ_le hlen_r,
        fun _ _ => Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hlen_r,
        edges, hed_len, hed0, hed_mono, hed_end, hed_cor⟩
    · have hlt_f : RatQ.lt start (RatQ.ofNat 4096) = false := Bool.eq_false_iff.mpr hlt
      simp only [hlt_f, Bool.not_false, ↓reduceIte]
      have hge4096 : (4096 : ℝ) ≤ start.val := by
        have h := (RatQ.lt_iff hst_wf (RatQ.ofNat_wf 4096)).not.mp hlt
        rw [RatQ.ofNat_val] at h; push Not at h; exact_mod_cast h
      refine ⟨RatQ.sub_wf start wid, by simp, fun _ hlt' => by linarith, eList, by simp [helen], he0, hmono, ?_, ?_⟩
      · intro hl
        rw [RatQ.sub_val hst_wf hwid_wf, sub_add_cancel]
        have hl' : acc.length < eList.length := helen ▸ Nat.lt_succ_self acc.length
        have heq : eList[acc.reverse.length]'hl = eList[acc.length]'hl' := by congr 1; exact List.length_reverse
        rw [heq, helast hl']
      · intro i hi hi0 hi1
        exact hcor i (by simpa using hi) hi0 hi1

theorem buildWideBins_cum_sound {rad wid α : RatQ}
    (hrad : rad.isNonneg = true) (hrad_hi : rad.val ≤ 100)
    (hwid : wid.isPos = true) (hwid_hi : wid.val ≤ 100)
    (hα : α.isPos = true) (hα_hi : α.val ≤ 5 / 2) :
    let res := buildWideBins rad wid α true
    res.2.WF ∧ 1 ≤ res.1.length ∧
    ∃ edges : List ℝ,
      edges.length = res.1.length + 1 ∧
      (∀ h0 : 0 < edges.length, edges[0]'h0 = 0) ∧
      (∀ (i j : ℕ) (hi : i < edges.length) (hj : j < edges.length), i ≤ j → edges[i]'hi ≤ edges[j]'hj) ∧
      (∀ hl : res.1.length < edges.length, res.2.val + wid.val ≤ edges[res.1.length]'hl) ∧
      (∀ (i : ℕ) (hi : i < res.1.length) (hi0 : i < edges.length) (hi1 : i + 1 < edges.length),
        let row := res.1[i]'hi
        0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = edges[i]'hi0 ∧
        row.2.2.2.isPos = true ∧ 0 ≤ row.2.2.1 ∧
        ValidZeroIntervalCoeff α.val (2 * edges[i + 1]'hi1) 0 row.2.2.2.val ((row.2.2.1 : ℝ) / (SW18 : ℝ))) := by
  have h0_nn : (RatQ.ofNat 0).isNonneg = true := by decide
  have h0_val : (RatQ.ofNat 0).val = 0 := by rw [RatQ.ofNat_val]; norm_num
  have h0_le : (RatQ.ofNat 0).val ≤ rad.val := h0_val ▸ RatQ.isNonneg_val hrad
  have h0_lt : (RatQ.ofNat 0).val < 4096 := by rw [h0_val]; norm_num
  unfold buildWideBins; simp only [↓reduceIte]
  have hgc := goCum_sound hrad_hi hwid hwid_hi hα hα_hi 256 (RatQ.ofNat 0) rad [] [0]
    h0_nn hrad h0_le (le_max_left _ _) rfl (fun _ => rfl) (fun _ => h0_val.symm)
    (fun i j hi hj _ => by simp at hi hj; subst hi; subst hj; exact le_rfl)
    (fun _ hi _ _ => by simp at hi)
  generalize buildWideBins.goCum wid α 256 (RatQ.ofNat 0) rad [] = res at hgc ⊢
  obtain ⟨hwf, _, hlen1, edges, hed_len, hed0, hed_mono, hed_end, hed_cor⟩ := hgc
  exact ⟨hwf, hlen1 (by decide) h0_lt,
    edges, hed_len, hed0, hed_mono, hed_end, hed_cor⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
