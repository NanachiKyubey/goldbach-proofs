import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSoundBounds
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundArith
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `higherPrimePowerFeeHi18` & `evalHppPoly` (`SwEnvSoundHpp.lean`)

Proves monotonicity & nonnegativity of `higherPrimePowerFeeReal`, outward soundness of
`higherPrimePowerFeeHi18`, and degree-6 Taylor polynomial soundness `evalHppPoly_sound`
across all 206 `hppPolyTab` grid points, plus index bounds `hppGridIdx_lt_206` and
`feeIdxOfFixed_lt_69`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private lemma toNat_real_eq {z : ℤ} (hz : 0 ≤ z) : (z.toNat : ℝ) = (z : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hz

private lemma log2Rat18_le_log2 :
    let log2Lo : ℤ := ((LOG2_LO22 / 10000 : ℕ) : ℤ)
    (log2Lo : ℝ) / (SW18 : ℝ) ≤ Real.log 2 := by
  dsimp only
  have h1 := LOG2_LO22_sound
  have hdiv : ((LOG2_LO22 / 10000 : ℕ) : ℝ) ≤ (LOG2_LO22 : ℝ) / 10000 := by
    have hR : ((LOG2_LO22 / 10000 : ℕ) : ℝ) * 10000 ≤ (LOG2_LO22 : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self LOG2_LO22 10000
    linarith
  have hsw : (SW_PREC : ℝ) = (SW18 : ℝ) * 10000 := by unfold SW_PREC SW18; norm_num
  calc ((LOG2_LO22 / 10000 : ℕ) : ℝ) / (SW18 : ℝ)
      ≤ ((LOG2_LO22 : ℝ) / 10000) / (SW18 : ℝ) := div_le_div_of_nonneg_right hdiv SW18_real_pos.le
    _ = (LOG2_LO22 : ℝ) / (SW_PREC : ℝ) := by rw [hsw]; ring
    _ ≤ Real.log 2 := h1

theorem higherPrimePowerFeeReal_nonneg (lo : ℝ) : 0 ≤ higherPrimePowerFeeReal lo := by
  unfold higherPrimePowerFeeReal
  refine add_nonneg (Finset.sum_nonneg fun k hk => ?_) ?_
  · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hhalf : 0 < (k : ℝ) / 2 - 1 := by linarith
    exact div_nonneg (add_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hhalf.le)) (by linarith)
  · have hr : Real.exp (-Real.log 2 / 2) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith [Real.log_pos one_lt_two])
    have hden : 0 < (25 : ℝ) * (1 - Real.exp (-Real.log 2 / 2)) := by linarith
    exact div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hden.le

theorem higherPrimePowerFeeReal_antitone {lo1 lo2 : ℝ} (h : lo1 ≤ lo2) :
    higherPrimePowerFeeReal lo2 ≤ higherPrimePowerFeeReal lo1 := by
  unfold higherPrimePowerFeeReal
  refine add_le_add (Finset.sum_le_sum fun k hk => ?_) le_rfl
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hst : max (lo1 / (k : ℝ)) (Real.log 2) ≤ max (lo2 / (k : ℝ)) (Real.log 2) :=
    max_le_max_right _ (div_le_div_of_nonneg_right h hk_pos.le)
  refine div_le_div_of_nonneg_right (add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by linarith))) hk_pos.le
  · exact Real.exp_le_exp.mpr (by nlinarith)
  · exact Real.exp_le_exp.mpr (by nlinarith)

private lemma hpp_tail_bound :
    let log2Lo : ℤ := ((LOG2_LO22 / 10000 : ℕ) : ℤ)
    let e25 := expNegHi18 (25 * log2Lo.toNat) (2 * SW18_NAT)
    let ratioHi := expNegHi18 log2Lo.toNat (2 * SW18_NAT)
    let oneMinusRatioLo := SW18 - ratioHi
    let tail := if bleInt oneMinusRatioLo 0 then SW18
                else ceilDiv (27 * e25 * SW18) (23 * 25 * oneMinusRatioLo)
    0 ≤ tail ∧
    (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) /
      (25 * (1 - Real.exp (-Real.log 2 / 2))) ≤ (tail : ℝ) / (SW18 : ℝ) := by
  dsimp only
  set log2Lo : ℤ := ((LOG2_LO22 / 10000 : ℕ) : ℤ)
  set e25 := expNegHi18 (25 * log2Lo.toNat) (2 * SW18_NAT)
  set ratioHi := expNegHi18 log2Lo.toNat (2 * SW18_NAT)
  set oneMinusRatioLo := SW18 - ratioHi
  have hpos_omr : 0 < oneMinusRatioLo :=
    of_decide_eq_true ((bltInt_eq _ _).symm.trans hpp_oneMinusRatioLo_pos)
  have hnot : ¬ (oneMinusRatioLo ≤ 0) := by lia
  simp only [bleInt_eq, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
  have hlog2 : (log2Lo : ℝ) / (SW18 : ℝ) ≤ Real.log 2 := log2Rat18_le_log2
  have hsw_pos : 0 < 2 * SW18_NAT := by unfold SW18_NAT; norm_num
  have hlog2_nn : 0 ≤ log2Lo := Int.natCast_nonneg _
  have he25 : Real.exp (-((25 : ℝ) / 2) * Real.log 2) ≤ (e25 : ℝ) / (SW18 : ℝ) := by
    have h1 := expNegHi18_sound (25 * log2Lo.toNat) (den := 2 * SW18_NAT) hsw_pos
    refine le_trans ?_ h1
    apply Real.exp_le_exp.mpr
    have harg : -(((25 * log2Lo.toNat : ℕ) : ℝ) / ((2 * SW18_NAT : ℕ) : ℝ)) =
        -((25 : ℝ) / 2) * ((log2Lo : ℝ) / (SW18 : ℝ)) := by
      push_cast; rw [toNat_real_eq hlog2_nn, show (SW18_NAT : ℝ) = (SW18 : ℝ) by rfl]; ring
    rw [harg]; nlinarith
  have hratio : Real.exp (-Real.log 2 / 2) ≤ (ratioHi : ℝ) / (SW18 : ℝ) := by
    have h1 := expNegHi18_sound log2Lo.toNat (den := 2 * SW18_NAT) hsw_pos
    refine le_trans ?_ h1
    apply Real.exp_le_exp.mpr
    have harg : -((log2Lo.toNat : ℝ) / ((2 * SW18_NAT : ℕ) : ℝ)) =
        -((log2Lo : ℝ) / (SW18 : ℝ)) / 2 := by
      push_cast; rw [toNat_real_eq hlog2_nn, show (SW18_NAT : ℝ) = (SW18 : ℝ) by rfl]; ring
    rw [harg]; linarith
  have homr_le : (oneMinusRatioLo : ℝ) / (SW18 : ℝ) ≤ 1 - Real.exp (-Real.log 2 / 2) := by
    dsimp [oneMinusRatioLo]; rw [Int.cast_sub, sub_div, div_self SW18_real_pos.ne']; linarith
  have homrR : (0 : ℝ) < (oneMinusRatioLo : ℝ) := by exact_mod_cast hpos_omr
  have he25_nn : 0 ≤ e25 := by
    have h1 := (Real.exp_pos _).le.trans he25
    have h2 : (0 : ℝ) ≤ (e25 : ℝ) := (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith [SW18_real_pos]) |>.1
    exact_mod_cast h2
  have hdenZ : (0 : ℤ) < 23 * 25 * oneMinusRatioLo := by nlinarith
  have hcd := le_ceilDiv_real (27 * e25 * SW18) hdenZ
  push_cast at hcd
  refine ⟨ceilDiv_nonneg_int (mul_nonneg (mul_nonneg (by norm_num) he25_nn) SW18_pos.le) hdenZ, ?_⟩
  have h1_eq : (1 + 2 / ((25 : ℝ) / 2 - 1)) = 27 / 23 := by norm_num
  rw [h1_eq]
  calc (27 / 23 : ℝ) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / (25 * (1 - Real.exp (-Real.log 2 / 2)))
      ≤ (27 / 23 : ℝ) * ((e25 : ℝ) / (SW18 : ℝ)) / (25 * ((oneMinusRatioLo : ℝ) / (SW18 : ℝ))) := by
        refine div_le_div₀
          (mul_nonneg (by norm_num) (div_nonneg (by exact_mod_cast he25_nn) SW18_real_pos.le))
          (mul_le_mul_of_nonneg_left he25 (by norm_num))
          (mul_pos (by norm_num) (div_pos homrR SW18_real_pos))
          (mul_le_mul_of_nonneg_left homr_le (by norm_num))
    _ = ((27 * (e25 : ℝ) * (SW18 : ℝ)) / (575 * (oneMinusRatioLo : ℝ))) / (SW18 : ℝ) := by
        field_simp [SW18_real_pos.ne', homrR.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_right hcd SW18_real_pos.le

theorem higherPrimePowerFeeHi18_sound {lo : RatQ} (hlo_nn : lo.isNonneg = true) :
    higherPrimePowerFeeReal lo.val ≤ (higherPrimePowerFeeHi18 lo : ℝ) / (SW18 : ℝ) := by
  have hlo_wf := RatQ.wf_of_isNonneg hlo_nn
  unfold higherPrimePowerFeeHi18 higherPrimePowerFeeReal
  set log2Lo : ℤ := ((LOG2_LO22 / 10000 : ℕ) : ℤ)
  set log2Rat : RatQ := ⟨log2Lo, SW18_NAT⟩
  have hlog2_wf : log2Rat.WF := by unfold log2Rat RatQ.WF SW18_NAT; norm_num
  have hlog2_val : log2Rat.val ≤ Real.log 2 := by
    unfold RatQ.val; dsimp only [log2Rat]
    rw [show (SW18_NAT : ℝ) = (SW18 : ℝ) by rfl]
    exact log2Rat18_le_log2
  have hloop : ∀ (f k : ℕ) (acc : ℤ), 3 ≤ k →
      (∑ j ∈ Finset.Icc k (k + f - 1),
        let half : ℝ := (j : ℝ) / 2
        let start : ℝ := max (lo.val / (j : ℝ)) (Real.log 2)
        (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (j : ℝ)) +
        (acc : ℝ) / (SW18 : ℝ) ≤
      (higherPrimePowerFeeHi18.loop lo log2Rat f k acc : ℝ) / (SW18 : ℝ) := by
    intro f
    induction f with
    | zero =>
      intro k acc hk
      have hemp : Finset.Icc k (k - 1) = ∅ := by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; lia
      simp [higherPrimePowerFeeHi18.loop, hemp]
    | succ f ih =>
      intro k acc hk
      simp only [higherPrimePowerFeeHi18.loop]
      set startQ := RatQ.max (lo.div (RatQ.ofNat k)) log2Rat
      have hdiv_wf : (lo.div (RatQ.ofNat k)).WF := RatQ.div_wf _ _
      have hk_num_ne : (RatQ.ofNat k).num ≠ 0 := by unfold RatQ.ofNat; dsimp; lia
      have hdiv_val : (lo.div (RatQ.ofNat k)).val = lo.val / (k : ℝ) := by
        simpa [RatQ.ofNat_val] using RatQ.div_val hlo_wf (RatQ.ofNat_wf k) hk_num_ne
      have hst_wf : startQ.WF := RatQ.max_wf _ _ hdiv_wf hlog2_wf
      have hst_val : startQ.val = max (lo.val / (k : ℝ)) log2Rat.val := by
        rw [RatQ.max_val hdiv_wf hlog2_wf, hdiv_val]
      have hst_le : startQ.val ≤ max (lo.val / (k : ℝ)) (Real.log 2) := by
        rw [hst_val]; exact max_le_max_left _ hlog2_val
      have hst_num_nn : 0 ≤ startQ.num := by
        have hv : 0 ≤ startQ.val := by
          rw [hst_val]; exact le_trans (by unfold log2Rat RatQ.val; positivity) (le_max_right _ _)
        unfold RatQ.val at hv
        have hd : (0 : ℝ) < (startQ.den : ℝ) := Nat.cast_pos.mpr hst_wf
        have h1 : (0 : ℝ) ≤ (startQ.num : ℝ) := (div_nonneg_iff.mp hv).resolve_right (fun h => by linarith) |>.1
        exact_mod_cast h1
      have he1 : Real.exp (-((k : ℝ) / 2) * max (lo.val / (k : ℝ)) (Real.log 2)) ≤
          (expNegHi18 (k * startQ.num.toNat) (2 * startQ.den) : ℝ) / (SW18 : ℝ) := by
        have h1 := expNegHi18_sound (k * startQ.num.toNat) (Nat.mul_pos two_pos hst_wf)
        refine le_trans ?_ h1
        apply Real.exp_le_exp.mpr
        have harg : -(((k * startQ.num.toNat : ℕ) : ℝ) / ((2 * startQ.den : ℕ) : ℝ)) =
            -((k : ℝ) / 2) * startQ.val := by
          push_cast; rw [← RatQ.toNat_num_div_den hst_num_nn]; ring
        rw [harg]; nlinarith [hst_le, (show (0 : ℝ) < (k : ℝ) by exact_mod_cast (show 0 < k by lia))]
      have he2 : Real.exp ((1 - (k : ℝ) / 2) * max (lo.val / (k : ℝ)) (Real.log 2)) ≤
          (expNegHi18 ((k - 2) * startQ.num.toNat) (2 * startQ.den) : ℝ) / (SW18 : ℝ) := by
        have h1 := expNegHi18_sound ((k - 2) * startQ.num.toNat) (Nat.mul_pos two_pos hst_wf)
        refine le_trans ?_ h1
        apply Real.exp_le_exp.mpr
        have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) (show 2 ≤ k by lia)
        have harg : -((((k - 2) * startQ.num.toNat : ℕ) : ℝ) / ((2 * startQ.den : ℕ) : ℝ)) =
            (1 - (k : ℝ) / 2) * startQ.val := by
          push_cast; rw [hk2, ← RatQ.toNat_num_div_den hst_num_nn]; ring
        rw [harg]
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [hst_le]
      set e1 := expNegHi18 (k * startQ.num.toNat) (2 * startQ.den)
      set e2 := expNegHi18 ((k - 2) * startQ.num.toNat) (2 * startQ.den)
      set term := ceilDiv (e1 + ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ)) (k : ℤ)
      have hterm :
          (Real.exp (-((k : ℝ) / 2) * max (lo.val / (k : ℝ)) (Real.log 2)) +
            Real.exp ((1 - (k : ℝ) / 2) * max (lo.val / (k : ℝ)) (Real.log 2)) / ((k : ℝ) / 2 - 1)) / (k : ℝ) ≤
          (term : ℝ) / (SW18 : ℝ) := by
        have hkm2Z : (0 : ℤ) < ((k - 2 : ℕ) : ℤ) := by lia
        have hkZ : (0 : ℤ) < (k : ℤ) := by lia
        have hcd1 := le_ceilDiv_real (2 * e2) hkm2Z
        have hcd2 := le_ceilDiv_real (e1 + ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ)) hkZ
        push_cast at hcd1 hcd2
        have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) (show 2 ≤ k by lia)
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hpart2 : Real.exp ((1 - (k : ℝ) / 2) * max (lo.val / (k : ℝ)) (Real.log 2)) / ((k : ℝ) / 2 - 1) ≤
            (ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ) : ℝ) / (SW18 : ℝ) := by
          calc _ ≤ ((e2 : ℝ) / (SW18 : ℝ)) / ((k : ℝ) / 2 - 1) :=
                div_le_div_of_nonneg_right he2 (by linarith)
            _ = (2 * (e2 : ℝ) / ((k - 2 : ℕ) : ℝ)) / (SW18 : ℝ) := by
                rw [hk2]; field_simp [(show (k : ℝ) - 2 ≠ 0 by linarith), SW18_real_pos.ne']
            _ ≤ _ := div_le_div_of_nonneg_right hcd1 SW18_real_pos.le
        calc _ ≤ (((e1 : ℝ) + (ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ) : ℝ)) / (k : ℝ)) / (SW18 : ℝ) := by
              rw [div_right_comm]
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              rw [add_div]; linarith
          _ ≤ (term : ℝ) / (SW18 : ℝ) := div_le_div_of_nonneg_right hcd2 SW18_real_pos.le
      have hsplit : Finset.Icc k (k + (f + 1) - 1) = insert k (Finset.Icc (k + 1) ((k + 1) + f - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hnotmem : k ∉ Finset.Icc (k + 1) ((k + 1) + f - 1) := by simp only [Finset.mem_Icc]; lia
      rw [hsplit, Finset.sum_insert hnotmem]
      have hrec := ih (k + 1) (acc + term) (by lia)
      rw [Int.cast_add, add_div] at hrec
      linarith
  have hbody := hloop 22 3 0 (by lia)
  have htail := hpp_tail_bound.2
  simp only [Int.cast_zero, zero_div, add_zero] at hbody
  rw [Int.cast_add, add_div]
  linarith

theorem hppGridIdx_lt_206 (lo : RatQ) : hppGridIdx lo < 206 := by
  unfold hppGridIdx; dsimp only; split_ifs <;> lia

theorem feeIdxOfFixed_lt_69 (lo : RatQ) : feeIdxOfFixed lo < 69 := by
  unfold feeIdxOfFixed; dsimp only; split_ifs <;> lia

private lemma hppGridRat_bounds {i : ℕ} (_hi : i < 206) :
    (hppGridRat i).WF ∧ (15 : ℝ) ≤ (hppGridRat i).val ∧ (hppGridRat i).val ≤ 160 := by
  unfold hppGridRat RatQ.WF RatQ.val
  split_ifs with h1 h2 h3 h4
  · refine ⟨by norm_num, ?_, ?_⟩
    · have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; push_cast; linarith
    · have : (i : ℝ) < 60 := by exact_mod_cast h1
      push_cast; linarith
  · refine ⟨by norm_num, ?_, ?_⟩
    · have hsub : ((i - 60 : ℕ) : ℝ) = (i : ℝ) - 60 := by exact_mod_cast Nat.cast_sub (R := ℝ) (by lia)
      have : (60 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by lia : 60 ≤ i)
      push_cast; rw [hsub]; linarith
    · have hsub : ((i - 60 : ℕ) : ℝ) = (i : ℝ) - 60 := by exact_mod_cast Nat.cast_sub (R := ℝ) (by lia)
      have : (i : ℝ) < 130 := by exact_mod_cast h2
      push_cast; rw [hsub]; linarith
  · refine ⟨by norm_num, ?_, ?_⟩
    · have hsub : ((i - 130 : ℕ) : ℝ) = (i : ℝ) - 130 := by exact_mod_cast Nat.cast_sub (R := ℝ) (by lia)
      have : (130 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by lia : 130 ≤ i)
      push_cast; rw [hsub]; linarith
    · have hsub : ((i - 130 : ℕ) : ℝ) = (i : ℝ) - 130 := by exact_mod_cast Nat.cast_sub (R := ℝ) (by lia)
      have : (i : ℝ) < 185 := by exact_mod_cast h3
      push_cast; rw [hsub]; linarith
  · refine ⟨by norm_num, ?_, ?_⟩
    · have hsub : ((i - 185 : ℕ) : ℝ) = (i : ℝ) - 185 := by exact_mod_cast Nat.cast_sub (R := ℝ) (by lia)
      have : (185 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by lia : 185 ≤ i)
      push_cast; rw [hsub]; linarith
    · have hsub : ((i - 185 : ℕ) : ℝ) = (i : ℝ) - 185 := by exact_mod_cast Nat.cast_sub (R := ℝ) (by lia)
      have : (i : ℝ) < 205 := by exact_mod_cast h4
      push_cast; rw [hsub]; linarith
  · exact ⟨by norm_num, by norm_num, by norm_num⟩

private lemma computeHppPoly_step_active {u0 : RatQ}
    (hu0_wf : u0.WF) (hu0_num : 0 < u0.num) (hu0_nat_le : u0.num.toNat ≤ 160 * u0.den)
    {eHalfHi eHalfLo : ℤ}
    (heHalfHi_nn : 0 ≤ eHalfHi) (heHalfHi : Real.exp (-u0.val / 2) ≤ (eHalfHi : ℝ) / (SW18 : ℝ))
    (heHalfLo_nn : 0 ≤ eHalfLo) (heHalfLo_le : (eHalfLo : ℝ) / (SW18 : ℝ) ≤ Real.exp (-u0.val / 2))
    {k : ℕ} (hk : 3 ≤ k) :
    let e2Hi := expNegHi18 ((k - 2) * u0.num.toNat) (2 * k * u0.den)
    let e2Lo := expNegLo18 ((k - 2) * u0.num.toNat) (2 * k * u0.den)
    let km2 : ℤ := ((k - 2 : ℕ) : ℤ)
    let kI : ℤ := (k : ℤ)
    let a0 := ceilDiv eHalfHi kI + ceilDiv (2 * e2Hi) (kI * km2)
    let a1 := eHalfLo / (2 * kI) + e2Lo / (kI * kI)
    let a2 := ceilDiv eHalfHi (8 * kI) + ceilDiv (km2 * e2Hi) (4 * kI * kI * kI)
    let a3 := eHalfLo / (48 * kI) + (km2 * km2 * e2Lo) / (24 * kI * kI * kI * kI)
    let a4 := ceilDiv eHalfHi (384 * kI) + ceilDiv (km2 * km2 * km2 * e2Hi) (192 * kI * kI * kI * kI * kI)
    let a5 := eHalfLo / (3840 * kI) + (km2 * km2 * km2 * km2 * e2Lo) / (1920 * kI * kI * kI * kI * kI * kI)
    let a6 := ceilDiv eHalfHi (46080 * kI) + ceilDiv (km2 * km2 * km2 * km2 * km2 * e2Hi) (23040 * kI * kI * kI * kI * kI * kI * kI)
    0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4 ∧ 0 ≤ a5 ∧ 0 ≤ a6 ∧
    ∀ d : ℝ, 0 ≤ d →
      (Real.exp (-((k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) +
        Real.exp ((1 - (k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) / ((k : ℝ) / 2 - 1)) / (k : ℝ) ≤
      (a0 : ℝ) / (SW18 : ℝ) - ((a1 : ℝ) / (SW18 : ℝ)) * d +
      ((a2 : ℝ) / (SW18 : ℝ)) * d ^ 2 - ((a3 : ℝ) / (SW18 : ℝ)) * d ^ 3 +
      ((a4 : ℝ) / (SW18 : ℝ)) * d ^ 4 - ((a5 : ℝ) / (SW18 : ℝ)) * d ^ 5 +
      ((a6 : ℝ) / (SW18 : ℝ)) * d ^ 6 := by
  dsimp only
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_nat_pos : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk_nat_pos
  have hkm2Z : (0 : ℤ) < ((k - 2 : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hk))
  have hk2R : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    simpa using Nat.cast_sub (R := ℝ) (Nat.le_trans (by decide : 2 ≤ 3) hk)
  have hden2k : 0 < 2 * k * u0.den := Nat.mul_pos (Nat.mul_pos two_pos hk_nat_pos) hu0_wf
  have hsmall2 : 16 * ((k - 2) * u0.num.toNat) ≤ (2 * k * u0.den) * 2 ^ 64 := by
    have h1 : (k - 2) * u0.num.toNat ≤ k * (160 * u0.den) := Nat.mul_le_mul (Nat.sub_le k 2) hu0_nat_le
    have h2 : 16 * 160 ≤ 2 * 2 ^ 64 := by norm_num
    calc 16 * ((k - 2) * u0.num.toNat)
        ≤ 16 * (k * (160 * u0.den)) := Nat.mul_le_mul_left 16 h1
      _ = (16 * 160) * (k * u0.den) := by ring
      _ ≤ (2 * 2 ^ 64) * (k * u0.den) := Nat.mul_le_mul_right _ h2
      _ = (2 * k * u0.den) * 2 ^ 64 := by ring
  have he2Hi_raw := expNegHi18_sound ((k - 2) * u0.num.toNat) hden2k
  have he2Lo_raw := expNegLo18_sound (num := (k - 2) * u0.num.toNat) (den := 2 * k * u0.den) hden2k hsmall2
  have harg2 : -((((k - 2) * u0.num.toNat : ℕ) : ℝ) / ((2 * k * u0.den : ℕ) : ℝ)) =
      -((k : ℝ) - 2) / (2 * (k : ℝ)) * u0.val := by
    push_cast; rw [hk2R, ← RatQ.toNat_num_div_den hu0_num.le]; ring
  rw [harg2] at he2Hi_raw he2Lo_raw
  set e2Hi := expNegHi18 ((k - 2) * u0.num.toNat) (2 * k * u0.den)
  set e2Lo := expNegLo18 ((k - 2) * u0.num.toNat) (2 * k * u0.den)
  have he2Hi_nn : 0 ≤ e2Hi := by
    have h1 := (Real.exp_pos _).le.trans he2Hi_raw
    have h2 : (0 : ℝ) ≤ (e2Hi : ℝ) := (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith [SW18_real_pos]) |>.1
    exact_mod_cast h2
  set km2 : ℤ := ((k - 2 : ℕ) : ℤ)
  set kI : ℤ := (k : ℤ)
  set a0 := ceilDiv eHalfHi kI + ceilDiv (2 * e2Hi) (kI * km2)
  set a1 := eHalfLo / (2 * kI) + e2Lo / (kI * kI)
  set a2 := ceilDiv eHalfHi (8 * kI) + ceilDiv (km2 * e2Hi) (4 * kI * kI * kI)
  set a3 := eHalfLo / (48 * kI) + (km2 * km2 * e2Lo) / (24 * kI * kI * kI * kI)
  set a4 := ceilDiv eHalfHi (384 * kI) + ceilDiv (km2 * km2 * km2 * e2Hi) (192 * kI * kI * kI * kI * kI)
  set a5 := eHalfLo / (3840 * kI) + (km2 * km2 * km2 * km2 * e2Lo) / (1920 * kI * kI * kI * kI * kI * kI)
  set a6 := ceilDiv eHalfHi (46080 * kI) + ceilDiv (km2 * km2 * km2 * km2 * km2 * e2Hi) (23040 * kI * kI * kI * kI * kI * kI * kI)
  have ha0_nn : 0 ≤ a0 := add_nonneg (ceilDiv_nonneg_int heHalfHi_nn hkZ)
    (ceilDiv_nonneg_int (mul_nonneg zero_le_two he2Hi_nn) (mul_pos hkZ hkm2Z))
  have ha1_nn : 0 ≤ a1 := add_nonneg (Int.ediv_nonneg heHalfLo_nn (by positivity))
    (Int.ediv_nonneg he2Lo_raw.1 (by positivity))
  have ha2_nn : 0 ≤ a2 := add_nonneg (ceilDiv_nonneg_int heHalfHi_nn (by positivity))
    (ceilDiv_nonneg_int (mul_nonneg hkm2Z.le he2Hi_nn) (by positivity))
  have ha3_nn : 0 ≤ a3 := add_nonneg (Int.ediv_nonneg heHalfLo_nn (by positivity))
    (Int.ediv_nonneg (mul_nonneg (mul_nonneg hkm2Z.le hkm2Z.le) he2Lo_raw.1) (by positivity))
  have ha4_nn : 0 ≤ a4 := add_nonneg (ceilDiv_nonneg_int heHalfHi_nn (by positivity))
    (ceilDiv_nonneg_int (mul_nonneg (mul_nonneg (mul_nonneg hkm2Z.le hkm2Z.le) hkm2Z.le) he2Hi_nn) (by positivity))
  have ha5_nn : 0 ≤ a5 := add_nonneg (Int.ediv_nonneg heHalfLo_nn (by positivity))
    (Int.ediv_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hkm2Z.le hkm2Z.le) hkm2Z.le) hkm2Z.le) he2Lo_raw.1) (by positivity))
  have ha6_nn : 0 ≤ a6 := add_nonneg (ceilDiv_nonneg_int heHalfHi_nn (by positivity))
    (ceilDiv_nonneg_int (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hkm2Z.le hkm2Z.le) hkm2Z.le) hkm2Z.le) hkm2Z.le) he2Hi_nn) (by positivity))
  set E1 := Real.exp (-u0.val / 2)
  set E2 := Real.exp (-((k : ℝ) - 2) / (2 * (k : ℝ)) * u0.val)
  have hkm2R : (km2 : ℝ) = (k : ℝ) - 2 := by dsimp [km2]; exact_mod_cast hk2R
  have hkIR : (kI : ℝ) = (k : ℝ) := by dsimp [kI]; norm_cast
  have hcd_le : ∀ (v m : ℤ), 0 < m → ((v : ℝ) / (SW18 : ℝ)) / (m : ℝ) ≤ (ceilDiv v m : ℝ) / (SW18 : ℝ) := by
    intro v m hm; rw [div_right_comm]; exact div_le_div_of_nonneg_right (le_ceilDiv_real v hm) SW18_real_pos.le
  have hed_ge : ∀ (v m : ℤ), 0 < m → ((v / m : ℤ) : ℝ) / (SW18 : ℝ) ≤ ((v : ℝ) / (SW18 : ℝ)) / (m : ℝ) := by
    intro v m hm; rw [div_right_comm]; exact div_le_div_of_nonneg_right (ediv_real_le v hm) SW18_real_pos.le
  have hc0 : E1 / (k : ℝ) + 2 * E2 / ((k : ℝ) * ((k : ℝ) - 2)) ≤ (a0 : ℝ) / (SW18 : ℝ) := by
    have h1 : E1 / (k : ℝ) ≤ (ceilDiv eHalfHi kI : ℝ) / (SW18 : ℝ) := by
      have h := hcd_le eHalfHi kI hkZ; rw [hkIR] at h
      exact (div_le_div_of_nonneg_right heHalfHi hk_pos.le).trans h
    have h2 : 2 * E2 / ((k : ℝ) * ((k : ℝ) - 2)) ≤ (ceilDiv (2 * e2Hi) (kI * km2) : ℝ) / (SW18 : ℝ) := by
      have h := hcd_le (2 * e2Hi) (kI * km2) (mul_pos hkZ hkm2Z); push_cast [hkm2R, hkIR] at h
      refine le_trans ?_ h
      have hle : 2 * E2 / ((k : ℝ) * ((k : ℝ) - 2)) ≤ (2 * ((e2Hi : ℝ) / (SW18 : ℝ))) / ((k : ℝ) * ((k : ℝ) - 2)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2Hi_raw zero_le_two) (by nlinarith)
      exact hle.trans_eq (by ring)
    dsimp [a0]; rw [Int.cast_add, add_div]; linarith
  have hc1 : (a1 : ℝ) / (SW18 : ℝ) ≤ E1 / (2 * (k : ℝ)) + E2 / (k : ℝ) ^ 2 := by
    have h1 : ((eHalfLo / (2 * kI) : ℤ) : ℝ) / (SW18 : ℝ) ≤ E1 / (2 * (k : ℝ)) := by
      have h := hed_ge eHalfLo (2 * kI) (by positivity); push_cast [hkIR] at h
      exact h.trans (div_le_div_of_nonneg_right heHalfLo_le (by linarith))
    have h2 : ((e2Lo / (kI * kI) : ℤ) : ℝ) / (SW18 : ℝ) ≤ E2 / (k : ℝ) ^ 2 := by
      have h := hed_ge e2Lo (kI * kI) (by positivity); push_cast [hkIR] at h
      rw [sq]; exact h.trans (div_le_div_of_nonneg_right he2Lo_raw.2 (by positivity))
    dsimp [a1]; rw [Int.cast_add, add_div]; linarith
  have hc2 : E1 / (8 * (k : ℝ)) + ((k : ℝ) - 2) * E2 / (4 * (k : ℝ) ^ 3) ≤ (a2 : ℝ) / (SW18 : ℝ) := by
    have h1 : E1 / (8 * (k : ℝ)) ≤ (ceilDiv eHalfHi (8 * kI) : ℝ) / (SW18 : ℝ) := by
      have h := hcd_le eHalfHi (8 * kI) (by positivity); push_cast [hkIR] at h
      exact (div_le_div_of_nonneg_right heHalfHi (by linarith : (0 : ℝ) ≤ 8 * (k : ℝ))).trans h
    have h2 : ((k : ℝ) - 2) * E2 / (4 * (k : ℝ) ^ 3) ≤ (ceilDiv (km2 * e2Hi) (4 * kI * kI * kI) : ℝ) / (SW18 : ℝ) := by
      have h := hcd_le (km2 * e2Hi) (4 * kI * kI * kI) (by positivity); push_cast [hkm2R, hkIR] at h
      refine le_trans ?_ h
      have hle : ((k : ℝ) - 2) * E2 / (4 * (k : ℝ) ^ 3) ≤ ((k : ℝ) - 2) * ((e2Hi : ℝ) / (SW18 : ℝ)) / (4 * (k : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2Hi_raw (by linarith)) (by positivity)
      exact hle.trans_eq (by ring)
    dsimp [a2]; rw [Int.cast_add, add_div]; linarith
  have hc3 : (a3 : ℝ) / (SW18 : ℝ) ≤ E1 / (48 * (k : ℝ)) + ((k : ℝ) - 2) ^ 2 * E2 / (24 * (k : ℝ) ^ 4) := by
    have h1 : ((eHalfLo / (48 * kI) : ℤ) : ℝ) / (SW18 : ℝ) ≤ E1 / (48 * (k : ℝ)) := by
      have h := hed_ge eHalfLo (48 * kI) (by positivity); push_cast [hkIR] at h
      exact h.trans (div_le_div_of_nonneg_right heHalfLo_le (by linarith))
    have h2 : ((km2 * km2 * e2Lo / (24 * kI * kI * kI * kI) : ℤ) : ℝ) / (SW18 : ℝ) ≤
        ((k : ℝ) - 2) ^ 2 * E2 / (24 * (k : ℝ) ^ 4) := by
      have h := hed_ge (km2 * km2 * e2Lo) (24 * kI * kI * kI * kI) (by positivity); push_cast [hkm2R, hkIR] at h
      refine h.trans ?_
      have heq : ((k : ℝ) - 2) * ((k : ℝ) - 2) * (e2Lo : ℝ) / (SW18 : ℝ) / (24 * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ)) =
          ((k : ℝ) - 2) ^ 2 * ((e2Lo : ℝ) / (SW18 : ℝ)) / (24 * (k : ℝ) ^ 4) := by ring
      rw [heq]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2Lo_raw.2 (sq_nonneg _)) (by positivity)
    dsimp [a3]; rw [Int.cast_add, add_div]; linarith
  have hc4 : E1 / (384 * (k : ℝ)) + ((k : ℝ) - 2) ^ 3 * E2 / (192 * (k : ℝ) ^ 5) ≤ (a4 : ℝ) / (SW18 : ℝ) := by
    have h1 : E1 / (384 * (k : ℝ)) ≤ (ceilDiv eHalfHi (384 * kI) : ℝ) / (SW18 : ℝ) := by
      have h := hcd_le eHalfHi (384 * kI) (by positivity); push_cast [hkIR] at h
      exact (div_le_div_of_nonneg_right heHalfHi (by linarith : (0 : ℝ) ≤ 384 * (k : ℝ))).trans h
    have h2 : ((k : ℝ) - 2) ^ 3 * E2 / (192 * (k : ℝ) ^ 5) ≤
        (ceilDiv (km2 * km2 * km2 * e2Hi) (192 * kI * kI * kI * kI * kI) : ℝ) / (SW18 : ℝ) := by
      have h := hcd_le (km2 * km2 * km2 * e2Hi) (192 * kI * kI * kI * kI * kI) (by positivity); push_cast [hkm2R, hkIR] at h
      refine le_trans ?_ h
      have heq : ((k : ℝ) - 2) * ((k : ℝ) - 2) * ((k : ℝ) - 2) * (e2Hi : ℝ) / (SW18 : ℝ) /
          (192 * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ)) =
          ((k : ℝ) - 2) ^ 3 * ((e2Hi : ℝ) / (SW18 : ℝ)) / (192 * (k : ℝ) ^ 5) := by ring
      rw [heq]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2Hi_raw (pow_nonneg (by linarith) _)) (by positivity)
    dsimp [a4]; rw [Int.cast_add, add_div]; linarith
  have hc5 : (a5 : ℝ) / (SW18 : ℝ) ≤ E1 / (3840 * (k : ℝ)) + ((k : ℝ) - 2) ^ 4 * E2 / (1920 * (k : ℝ) ^ 6) := by
    have h1 : ((eHalfLo / (3840 * kI) : ℤ) : ℝ) / (SW18 : ℝ) ≤ E1 / (3840 * (k : ℝ)) := by
      have h := hed_ge eHalfLo (3840 * kI) (by positivity); push_cast [hkIR] at h
      exact h.trans (div_le_div_of_nonneg_right heHalfLo_le (by linarith))
    have h2 : ((km2 * km2 * km2 * km2 * e2Lo / (1920 * kI * kI * kI * kI * kI * kI) : ℤ) : ℝ) / (SW18 : ℝ) ≤
        ((k : ℝ) - 2) ^ 4 * E2 / (1920 * (k : ℝ) ^ 6) := by
      have h := hed_ge (km2 * km2 * km2 * km2 * e2Lo) (1920 * kI * kI * kI * kI * kI * kI) (by positivity); push_cast [hkm2R, hkIR] at h
      refine h.trans ?_
      have heq : ((k : ℝ) - 2) * ((k : ℝ) - 2) * ((k : ℝ) - 2) * ((k : ℝ) - 2) * (e2Lo : ℝ) / (SW18 : ℝ) /
          (1920 * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ)) =
          ((k : ℝ) - 2) ^ 4 * ((e2Lo : ℝ) / (SW18 : ℝ)) / (1920 * (k : ℝ) ^ 6) := by ring
      rw [heq]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2Lo_raw.2 (pow_nonneg (by linarith) _)) (by positivity)
    dsimp [a5]; rw [Int.cast_add, add_div]; linarith
  have hc6 : E1 / (46080 * (k : ℝ)) + ((k : ℝ) - 2) ^ 5 * E2 / (23040 * (k : ℝ) ^ 7) ≤ (a6 : ℝ) / (SW18 : ℝ) := by
    have h1 : E1 / (46080 * (k : ℝ)) ≤ (ceilDiv eHalfHi (46080 * kI) : ℝ) / (SW18 : ℝ) := by
      have h := hcd_le eHalfHi (46080 * kI) (by positivity); push_cast [hkIR] at h
      exact (div_le_div_of_nonneg_right heHalfHi (by linarith : (0 : ℝ) ≤ 46080 * (k : ℝ))).trans h
    have h2 : ((k : ℝ) - 2) ^ 5 * E2 / (23040 * (k : ℝ) ^ 7) ≤
        (ceilDiv (km2 * km2 * km2 * km2 * km2 * e2Hi) (23040 * kI * kI * kI * kI * kI * kI * kI) : ℝ) / (SW18 : ℝ) := by
      have h := hcd_le (km2 * km2 * km2 * km2 * km2 * e2Hi) (23040 * kI * kI * kI * kI * kI * kI * kI) (by positivity); push_cast [hkm2R, hkIR] at h
      refine le_trans ?_ h
      have heq : ((k : ℝ) - 2) * ((k : ℝ) - 2) * ((k : ℝ) - 2) * ((k : ℝ) - 2) * ((k : ℝ) - 2) * (e2Hi : ℝ) / (SW18 : ℝ) /
          (23040 * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ)) =
          ((k : ℝ) - 2) ^ 5 * ((e2Hi : ℝ) / (SW18 : ℝ)) / (23040 * (k : ℝ) ^ 7) := by ring
      rw [heq]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2Hi_raw (pow_nonneg (by linarith) _)) (by positivity)
    dsimp [a6]; rw [Int.cast_add, add_div]; linarith
  have hstep_k : ∀ d : ℝ, 0 ≤ d →
      (Real.exp (-((k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) +
        Real.exp ((1 - (k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) / ((k : ℝ) / 2 - 1)) / (k : ℝ) ≤
      (a0 : ℝ) / (SW18 : ℝ) - ((a1 : ℝ) / (SW18 : ℝ)) * d +
      ((a2 : ℝ) / (SW18 : ℝ)) * d ^ 2 - ((a3 : ℝ) / (SW18 : ℝ)) * d ^ 3 +
      ((a4 : ℝ) / (SW18 : ℝ)) * d ^ 4 - ((a5 : ℝ) / (SW18 : ℝ)) * d ^ 5 +
      ((a6 : ℝ) / (SW18 : ℝ)) * d ^ 6 := by
    intro d hd
    have hst : (u0.val + d) / (k : ℝ) ≤ max ((u0.val + d) / (k : ℝ)) (Real.log 2) := le_max_left _ _
    have ht1 : Real.exp (-((k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) ≤ E1 * Real.exp (-(d / 2)) := by
      have hm := mul_le_mul_of_nonpos_left hst (by linarith : -((k : ℝ) / 2) ≤ 0)
      refine (Real.exp_le_exp.mpr hm).trans_eq ?_
      dsimp [E1]; rw [← Real.exp_add]; congr 1; field_simp [hk_pos.ne']; ring
    have ht2 : Real.exp ((1 - (k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) ≤
        E2 * Real.exp (-(((k : ℝ) - 2) / (2 * (k : ℝ)) * d)) := by
      have hm := mul_le_mul_of_nonpos_left hst (by linarith : 1 - (k : ℝ) / 2 ≤ 0)
      refine (Real.exp_le_exp.mpr hm).trans_eq ?_
      dsimp [E2]; rw [← Real.exp_add]; congr 1; field_simp [hk_pos.ne']; ring
    have hT1 := exp_neg_le_taylor6 (show 0 ≤ d / 2 by linarith)
    have hT2 := exp_neg_le_taylor6 (show (0 : ℝ) ≤ ((k : ℝ) - 2) / (2 * (k : ℝ)) * d from mul_nonneg (div_nonneg (by linarith) (by positivity)) hd)
    have hcomb1 : (E1 * Real.exp (-(d / 2)) +
        E2 * Real.exp (-(((k : ℝ) - 2) / (2 * (k : ℝ)) * d)) / ((k : ℝ) / 2 - 1)) / (k : ℝ) ≤
      (E1 * (1 - d / 2 + (d / 2) ^ 2 / 2 - (d / 2) ^ 3 / 6 + (d / 2) ^ 4 / 24 - (d / 2) ^ 5 / 120 + (d / 2) ^ 6 / 720) +
        E2 * (1 - (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) + (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 2 / 2 -
          (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 3 / 6 + (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 4 / 24 -
          (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 5 / 120 + (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 6 / 720) /
          ((k : ℝ) / 2 - 1)) / (k : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hT1 (Real.exp_pos _).le)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT2 (Real.exp_pos _).le) (by linarith))) hk_pos.le
    have hpoly_eq :
        (E1 * (1 - d / 2 + (d / 2) ^ 2 / 2 - (d / 2) ^ 3 / 6 + (d / 2) ^ 4 / 24 - (d / 2) ^ 5 / 120 + (d / 2) ^ 6 / 720) +
          E2 * (1 - (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) + (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 2 / 2 -
            (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 3 / 6 + (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 4 / 24 -
            (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 5 / 120 + (((k : ℝ) - 2) / (2 * (k : ℝ)) * d) ^ 6 / 720) /
            ((k : ℝ) / 2 - 1)) / (k : ℝ) =
        (E1 / (k : ℝ) + 2 * E2 / ((k : ℝ) * ((k : ℝ) - 2))) -
        (E1 / (2 * (k : ℝ)) + E2 / (k : ℝ) ^ 2) * d +
        (E1 / (8 * (k : ℝ)) + ((k : ℝ) - 2) * E2 / (4 * (k : ℝ) ^ 3)) * d ^ 2 -
        (E1 / (48 * (k : ℝ)) + ((k : ℝ) - 2) ^ 2 * E2 / (24 * (k : ℝ) ^ 4)) * d ^ 3 +
        (E1 / (384 * (k : ℝ)) + ((k : ℝ) - 2) ^ 3 * E2 / (192 * (k : ℝ) ^ 5)) * d ^ 4 -
        (E1 / (3840 * (k : ℝ)) + ((k : ℝ) - 2) ^ 4 * E2 / (1920 * (k : ℝ) ^ 6)) * d ^ 5 +
        (E1 / (46080 * (k : ℝ)) + ((k : ℝ) - 2) ^ 5 * E2 / (23040 * (k : ℝ) ^ 7)) * d ^ 6 := by
      field_simp [hk_pos.ne', (show (k : ℝ) - 2 ≠ 0 by linarith)]; ring
    have h0_le := div_le_div_of_nonneg_right (add_le_add ht1 (div_le_div_of_nonneg_right ht2 (show (0 : ℝ) ≤ (k : ℝ) / 2 - 1 by linarith))) hk_pos.le
    have hm1 := mul_le_mul_of_nonneg_right hc1 hd
    have hm2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg d)
    have hm3 := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hd 3)
    have hm4 := mul_le_mul_of_nonneg_right hc4 (pow_nonneg hd 4)
    have hm5 := mul_le_mul_of_nonneg_right hc5 (pow_nonneg hd 5)
    have hm6 := mul_le_mul_of_nonneg_right hc6 (pow_nonneg hd 6)
    linarith [h0_le, hcomb1, hpoly_eq]
  exact ⟨ha0_nn, ha1_nn, ha2_nn, ha3_nn, ha4_nn, ha5_nn, ha6_nn, hstep_k⟩

private lemma computeHppPoly_step_const (u0 : RatQ)
    {log2Lo : ℤ} (hlog2_nn : 0 ≤ log2Lo) (hlog2_le : (log2Lo : ℝ) / (SW18 : ℝ) ≤ Real.log 2)
    {k : ℕ} (hk : 3 ≤ k) :
    let e1 := expNegHi18 (k * log2Lo.toNat) (2 * SW18_NAT)
    let e2 := expNegHi18 ((k - 2) * log2Lo.toNat) (2 * SW18_NAT)
    let term := ceilDiv (e1 + ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ)) (k : ℤ)
    0 ≤ term ∧
    ∀ d : ℝ,
      (Real.exp (-((k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) +
        Real.exp ((1 - (k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) / ((k : ℝ) / 2 - 1)) / (k : ℝ) ≤
      (term : ℝ) / (SW18 : ℝ) := by
  dsimp only
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_nat_pos : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk_nat_pos
  have hkm2Z : (0 : ℤ) < ((k - 2 : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hk))
  have hk2R : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    simpa using Nat.cast_sub (R := ℝ) (Nat.le_trans (by decide : 2 ≤ 3) hk)
  have hsw_pos : 0 < 2 * SW18_NAT := by unfold SW18_NAT; norm_num
  set e1 := expNegHi18 (k * log2Lo.toNat) (2 * SW18_NAT)
  set e2 := expNegHi18 ((k - 2) * log2Lo.toNat) (2 * SW18_NAT)
  set term := ceilDiv (e1 + ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ)) (k : ℤ)
  have he1 : Real.exp (-((k : ℝ) / 2) * Real.log 2) ≤ (e1 : ℝ) / (SW18 : ℝ) := by
    have h := expNegHi18_sound (k * log2Lo.toNat) hsw_pos
    refine le_trans ?_ h; apply Real.exp_le_exp.mpr
    have harg : -(((k * log2Lo.toNat : ℕ) : ℝ) / ((2 * SW18_NAT : ℕ) : ℝ)) =
        -((k : ℝ) / 2) * ((log2Lo : ℝ) / (SW18 : ℝ)) := by
      push_cast; rw [toNat_real_eq hlog2_nn, show (SW18_NAT : ℝ) = (SW18 : ℝ) by rfl]; ring
    rw [harg]
    have hmul := mul_le_mul_of_nonneg_left hlog2_le (show 0 ≤ (k : ℝ) / 2 by linarith)
    linarith
  have he2 : Real.exp ((1 - (k : ℝ) / 2) * Real.log 2) ≤ (e2 : ℝ) / (SW18 : ℝ) := by
    have h := expNegHi18_sound ((k - 2) * log2Lo.toNat) hsw_pos
    refine le_trans ?_ h; apply Real.exp_le_exp.mpr
    have harg : -((((k - 2) * log2Lo.toNat : ℕ) : ℝ) / ((2 * SW18_NAT : ℕ) : ℝ)) =
        (1 - (k : ℝ) / 2) * ((log2Lo : ℝ) / (SW18 : ℝ)) := by
      push_cast; rw [hk2R, toNat_real_eq hlog2_nn, show (SW18_NAT : ℝ) = (SW18 : ℝ) by rfl]; ring
    rw [harg]
    have hmul := mul_le_mul_of_nonneg_left hlog2_le (show 0 ≤ (k : ℝ) / 2 - 1 by linarith)
    linarith
  have he1_nn : 0 ≤ e1 := by
    have h1 := (Real.exp_pos _).le.trans he1
    have h2 : (0 : ℝ) ≤ (e1 : ℝ) := (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith [SW18_real_pos]) |>.1
    exact_mod_cast h2
  have he2_nn : 0 ≤ e2 := by
    have h1 := (Real.exp_pos _).le.trans he2
    have h2 : (0 : ℝ) ≤ (e2 : ℝ) := (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith [SW18_real_pos]) |>.1
    exact_mod_cast h2
  have hterm_nn : 0 ≤ term := ceilDiv_nonneg_int (add_nonneg he1_nn
    (ceilDiv_nonneg_int (mul_nonneg zero_le_two he2_nn) hkm2Z)) hkZ
  have hterm_ge : ∀ d : ℝ,
      (Real.exp (-((k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) +
        Real.exp ((1 - (k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) / ((k : ℝ) / 2 - 1)) / (k : ℝ) ≤
      (term : ℝ) / (SW18 : ℝ) := by
    intro d
    have hst : Real.log 2 ≤ max ((u0.val + d) / (k : ℝ)) (Real.log 2) := le_max_right _ _
    have h1 : Real.exp (-((k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) ≤ (e1 : ℝ) / (SW18 : ℝ) :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans he1
    have h2 : Real.exp ((1 - (k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) ≤ (e2 : ℝ) / (SW18 : ℝ) :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans he2
    have hcd1 := le_ceilDiv_real (2 * e2) hkm2Z
    have hcd2 := le_ceilDiv_real (e1 + ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ)) hkZ
    push_cast at hcd1 hcd2
    have hp2 : Real.exp ((1 - (k : ℝ) / 2) * max ((u0.val + d) / (k : ℝ)) (Real.log 2)) / ((k : ℝ) / 2 - 1) ≤
        (ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ) : ℝ) / (SW18 : ℝ) := by
      calc _ ≤ ((e2 : ℝ) / (SW18 : ℝ)) / ((k : ℝ) / 2 - 1) := div_le_div_of_nonneg_right h2 (by linarith)
        _ = (2 * (e2 : ℝ) / ((k - 2 : ℕ) : ℝ)) / (SW18 : ℝ) := by
            rw [hk2R]; field_simp [(show (k : ℝ) - 2 ≠ 0 by linarith), SW18_real_pos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right hcd1 SW18_real_pos.le
    calc _ ≤ (((e1 : ℝ) + (ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ) : ℝ)) / (k : ℝ)) / (SW18 : ℝ) := by
          rw [div_right_comm]; refine div_le_div_of_nonneg_right ?_ (by linarith); rw [add_div (e1 : ℝ)]; linarith
      _ ≤ (term : ℝ) / (SW18 : ℝ) := div_le_div_of_nonneg_right hcd2 SW18_real_pos.le
  exact ⟨hterm_nn, hterm_ge⟩

private lemma computeHppPoly_loop_sound {u0 : RatQ}
    (hu0_wf : u0.WF) (hu0_num : 0 < u0.num) (hu0_nat_le : u0.num.toNat ≤ 160 * u0.den)
    {log2Lo eHalfHi eHalfLo : ℤ} {log2Rat : RatQ}
    (hlog2_nn : 0 ≤ log2Lo) (hlog2_le : (log2Lo : ℝ) / (SW18 : ℝ) ≤ Real.log 2)
    (heHalfHi_nn : 0 ≤ eHalfHi) (heHalfHi : Real.exp (-u0.val / 2) ≤ (eHalfHi : ℝ) / (SW18 : ℝ))
    (heHalfLo_nn : 0 ≤ eHalfLo) (heHalfLo_le : (eHalfLo : ℝ) / (SW18 : ℝ) ≤ Real.exp (-u0.val / 2)) :
    ∀ (f k : ℕ) (s0 s1 s2 s3 s4 s5 s6 : ℤ), 3 ≤ k →
      0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → 0 ≤ s3 → 0 ≤ s4 → 0 ≤ s5 → 0 ≤ s6 →
      let r := computeHppPoly.loop u0 log2Lo log2Rat eHalfHi eHalfLo f k s0 s1 s2 s3 s4 s5 s6
      0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2.1 ∧ 0 ≤ r.2.2.2.1 ∧
      0 ≤ r.2.2.2.2.1 ∧ 0 ≤ r.2.2.2.2.2.1 ∧ 0 ≤ r.2.2.2.2.2.2 ∧
      ∀ d : ℝ, 0 ≤ d →
        (∑ j ∈ Finset.Icc k (k + f - 1),
          let half : ℝ := (j : ℝ) / 2
          let start : ℝ := max ((u0.val + d) / (j : ℝ)) (Real.log 2)
          (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (j : ℝ)) ≤
        ((r.1 - s0 : ℤ) : ℝ) / (SW18 : ℝ) -
        (((r.2.1 - s1 : ℤ) : ℝ) / (SW18 : ℝ)) * d +
        (((r.2.2.1 - s2 : ℤ) : ℝ) / (SW18 : ℝ)) * d ^ 2 -
        (((r.2.2.2.1 - s3 : ℤ) : ℝ) / (SW18 : ℝ)) * d ^ 3 +
        (((r.2.2.2.2.1 - s4 : ℤ) : ℝ) / (SW18 : ℝ)) * d ^ 4 -
        (((r.2.2.2.2.2.1 - s5 : ℤ) : ℝ) / (SW18 : ℝ)) * d ^ 5 +
        (((r.2.2.2.2.2.2 - s6 : ℤ) : ℝ) / (SW18 : ℝ)) * d ^ 6 := by
  intro f
  induction f with
  | zero =>
    intro k s0 s1 s2 s3 s4 s5 s6 _ h0 h1 h2 h3 h4 h5 h6
    rw [computeHppPoly.loop.eq_1]
    have hemp : Finset.Icc k (k - 1) = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; lia
    simp [hemp, h0, h1, h2, h3, h4, h5, h6]
  | succ f ih =>
    intro k s0 s1 s2 s3 s4 s5 s6 hk h0 h1 h2 h3 h4 h5 h6
    rw [computeHppPoly.loop.eq_2]; dsimp only
    have hsplit : Finset.Icc k (k + (f + 1) - 1) = insert k (Finset.Icc (k + 1) ((k + 1) + f - 1)) := by
      clear * - hk; ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hnotmem : k ∉ Finset.Icc (k + 1) ((k + 1) + f - 1) := by
      clear * -; simp only [Finset.mem_Icc]; lia
    by_cases hbr : RatQ.le log2Rat (u0.div (RatQ.ofNat k)) = true
    · simp only [hbr, ↓reduceIte]
      obtain ⟨ha0_nn, ha1_nn, ha2_nn, ha3_nn, ha4_nn, ha5_nn, ha6_nn, hstep_k⟩ :=
        computeHppPoly_step_active hu0_wf hu0_num hu0_nat_le heHalfHi_nn heHalfHi heHalfLo_nn heHalfLo_le hk
      set e2Hi := expNegHi18 ((k - 2) * u0.num.toNat) (2 * k * u0.den)
      set e2Lo := expNegLo18 ((k - 2) * u0.num.toNat) (2 * k * u0.den)
      set km2 : ℤ := ((k - 2 : ℕ) : ℤ)
      set kI : ℤ := (k : ℤ)
      set a0 := ceilDiv eHalfHi kI + ceilDiv (2 * e2Hi) (kI * km2)
      set a1 := eHalfLo / (2 * kI) + e2Lo / (kI * kI)
      set a2 := ceilDiv eHalfHi (8 * kI) + ceilDiv (km2 * e2Hi) (4 * kI * kI * kI)
      set a3 := eHalfLo / (48 * kI) + (km2 * km2 * e2Lo) / (24 * kI * kI * kI * kI)
      set a4 := ceilDiv eHalfHi (384 * kI) + ceilDiv (km2 * km2 * km2 * e2Hi) (192 * kI * kI * kI * kI * kI)
      set a5 := eHalfLo / (3840 * kI) + (km2 * km2 * km2 * km2 * e2Lo) / (1920 * kI * kI * kI * kI * kI * kI)
      set a6 := ceilDiv eHalfHi (46080 * kI) + ceilDiv (km2 * km2 * km2 * km2 * km2 * e2Hi) (23040 * kI * kI * kI * kI * kI * kI * kI)
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, hrec⟩ := ih (k + 1) (s0 + a0) (s1 + a1) (s2 + a2) (s3 + a3)
        (s4 + a4) (s5 + a5) (s6 + a6) (Nat.le_succ_of_le hk)
        (add_nonneg h0 ha0_nn) (add_nonneg h1 ha1_nn) (add_nonneg h2 ha2_nn) (add_nonneg h3 ha3_nn)
        (add_nonneg h4 ha4_nn) (add_nonneg h5 ha5_nn) (add_nonneg h6 ha6_nn)
      refine ⟨r0, r1, r2, r3, r4, r5, r6, fun d hd => ?_⟩
      rw [hsplit, Finset.sum_insert hnotmem]
      have hrr := hrec d hd
      have hsk := hstep_k d hd
      set res := computeHppPoly.loop u0 log2Lo log2Rat eHalfHi eHalfLo f (k + 1)
        (s0 + a0) (s1 + a1) (s2 + a2) (s3 + a3) (s4 + a4) (s5 + a5) (s6 + a6)
      have hd0 : ((res.1 - s0 : ℤ) : ℝ) / (SW18 : ℝ) = ((res.1 - (s0 + a0) : ℤ) : ℝ) / (SW18 : ℝ) + (a0 : ℝ) / (SW18 : ℝ) := by push_cast; ring
      have hd1 : ((res.2.1 - s1 : ℤ) : ℝ) / (SW18 : ℝ) = ((res.2.1 - (s1 + a1) : ℤ) : ℝ) / (SW18 : ℝ) + (a1 : ℝ) / (SW18 : ℝ) := by push_cast; ring
      have hd2 : ((res.2.2.1 - s2 : ℤ) : ℝ) / (SW18 : ℝ) = ((res.2.2.1 - (s2 + a2) : ℤ) : ℝ) / (SW18 : ℝ) + (a2 : ℝ) / (SW18 : ℝ) := by push_cast; ring
      have hd3 : ((res.2.2.2.1 - s3 : ℤ) : ℝ) / (SW18 : ℝ) = ((res.2.2.2.1 - (s3 + a3) : ℤ) : ℝ) / (SW18 : ℝ) + (a3 : ℝ) / (SW18 : ℝ) := by push_cast; ring
      have hd4 : ((res.2.2.2.2.1 - s4 : ℤ) : ℝ) / (SW18 : ℝ) = ((res.2.2.2.2.1 - (s4 + a4) : ℤ) : ℝ) / (SW18 : ℝ) + (a4 : ℝ) / (SW18 : ℝ) := by push_cast; ring
      have hd5 : ((res.2.2.2.2.2.1 - s5 : ℤ) : ℝ) / (SW18 : ℝ) = ((res.2.2.2.2.2.1 - (s5 + a5) : ℤ) : ℝ) / (SW18 : ℝ) + (a5 : ℝ) / (SW18 : ℝ) := by push_cast; ring
      have hd6 : ((res.2.2.2.2.2.2 - s6 : ℤ) : ℝ) / (SW18 : ℝ) = ((res.2.2.2.2.2.2 - (s6 + a6) : ℤ) : ℝ) / (SW18 : ℝ) + (a6 : ℝ) / (SW18 : ℝ) := by push_cast; ring
      rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6]; linarith
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hterm_nn, hterm_ge⟩ := computeHppPoly_step_const u0 hlog2_nn hlog2_le hk
      set e1 := expNegHi18 (k * log2Lo.toNat) (2 * SW18_NAT)
      set e2 := expNegHi18 ((k - 2) * log2Lo.toNat) (2 * SW18_NAT)
      set term := ceilDiv (e1 + ceilDiv (2 * e2) ((k - 2 : ℕ) : ℤ)) (k : ℤ)
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, hrec⟩ := ih (k + 1) (s0 + term) s1 s2 s3 s4 s5 s6 (Nat.le_succ_of_le hk)
        (add_nonneg h0 hterm_nn) h1 h2 h3 h4 h5 h6
      refine ⟨r0, r1, r2, r3, r4, r5, r6, fun d hd => ?_⟩
      rw [hsplit, Finset.sum_insert hnotmem]
      have hrr := hrec d hd
      have htk := hterm_ge d
      set res := computeHppPoly.loop u0 log2Lo log2Rat eHalfHi eHalfLo f (k + 1)
        (s0 + term) s1 s2 s3 s4 s5 s6
      have hd0 : ((res.1 - s0 : ℤ) : ℝ) / (SW18 : ℝ) = ((res.1 - (s0 + term) : ℤ) : ℝ) / (SW18 : ℝ) + (term : ℝ) / (SW18 : ℝ) := by push_cast; ring
      rw [hd0]; linarith

private lemma computeHppPoly_sound {u0 : RatQ}
    (hu0_wf : u0.WF) (hu0_lo : (15 : ℝ) ≤ u0.val) (hu0_hi : u0.val ≤ 160) :
    let p := computeHppPoly u0
    0 ≤ p.c0 ∧ 0 ≤ p.c1 ∧ 0 ≤ p.c2 ∧ 0 ≤ p.c3 ∧ 0 ≤ p.c4 ∧ 0 ≤ p.c5 ∧ 0 ≤ p.c6 ∧
    0 ≤ p.eHalfHi ∧ Real.exp (-u0.val / 2) ≤ (p.eHalfHi : ℝ) / (SW18 : ℝ) ∧
    Real.exp (-2 * u0.val) ≤ (p.eTwoHi : ℝ) / (SW18 : ℝ) ∧
    ∀ d : ℝ, 0 ≤ d →
      higherPrimePowerFeeReal (u0.val + d) ≤
        (p.c0 : ℝ) / (SW18 : ℝ) - ((p.c1 : ℝ) / (SW18 : ℝ)) * d +
        ((p.c2 : ℝ) / (SW18 : ℝ)) * d ^ 2 - ((p.c3 : ℝ) / (SW18 : ℝ)) * d ^ 3 +
        ((p.c4 : ℝ) / (SW18 : ℝ)) * d ^ 4 - ((p.c5 : ℝ) / (SW18 : ℝ)) * d ^ 5 +
        ((p.c6 : ℝ) / (SW18 : ℝ)) * d ^ 6 := by
  unfold computeHppPoly; dsimp only
  have hu0_num : 0 < u0.num := by
    unfold RatQ.val at hu0_lo
    have hd : (0 : ℝ) < (u0.den : ℝ) := Nat.cast_pos.mpr hu0_wf
    exact_mod_cast (show (0 : ℝ) < (u0.num : ℝ) by nlinarith [div_mul_cancel₀ (u0.num : ℝ) hd.ne'])
  have hu0_nat_le : u0.num.toNat ≤ 160 * u0.den := by
    have hval := RatQ.toNat_num_div_den hu0_num.le
    have hle : (u0.num.toNat : ℝ) / (u0.den : ℝ) ≤ 160 := hval.symm ▸ hu0_hi
    have hd : (0 : ℝ) < (u0.den : ℝ) := Nat.cast_pos.mpr hu0_wf
    exact_mod_cast (show (u0.num.toNat : ℝ) ≤ 160 * (u0.den : ℝ) by have := (div_le_iff₀ hd).mp hle; linarith)
  have hsmall_half : 16 * u0.num.toNat ≤ (2 * u0.den) * 2 ^ 64 := by
    have h1 : 16 * 160 ≤ 2 * 2 ^ 64 := by norm_num
    nlinarith
  have heHalfHi : Real.exp (-u0.val / 2) ≤ (expNegHi18 u0.num.toNat (2 * u0.den) : ℝ) / (SW18 : ℝ) := by
    have h := expNegHi18_sound u0.num.toNat (Nat.mul_pos two_pos hu0_wf)
    have harg : -((u0.num.toNat : ℝ) / ((2 * u0.den : ℕ) : ℝ)) = -u0.val / 2 := by
      push_cast; rw [← RatQ.toNat_num_div_den hu0_num.le]; ring
    rwa [harg] at h
  have heHalfHi_nn : 0 ≤ expNegHi18 u0.num.toNat (2 * u0.den) := by
    have h1 := (Real.exp_pos _).le.trans heHalfHi
    have h2 : (0 : ℝ) ≤ _ := (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith [SW18_real_pos]) |>.1
    exact_mod_cast h2
  have heHalfLo := expNegLo18_sound (num := u0.num.toNat) (den := 2 * u0.den)
    (Nat.mul_pos two_pos hu0_wf) hsmall_half
  have heHalfLo_le : (expNegLo18 u0.num.toNat (2 * u0.den) : ℝ) / (SW18 : ℝ) ≤ Real.exp (-u0.val / 2) := by
    have harg : -((u0.num.toNat : ℝ) / ((2 * u0.den : ℕ) : ℝ)) = -u0.val / 2 := by
      push_cast; rw [← RatQ.toNat_num_div_den hu0_num.le]; ring
    have h2 := heHalfLo.2; rwa [harg] at h2
  have heTwoHi : Real.exp (-2 * u0.val) ≤ (expNegHi18 (2 * u0.num.toNat) u0.den : ℝ) / (SW18 : ℝ) := by
    have h := expNegHi18_sound (2 * u0.num.toNat) hu0_wf
    have harg : -(((2 * u0.num.toNat : ℕ) : ℝ) / (u0.den : ℝ)) = -2 * u0.val := by
      push_cast; rw [← RatQ.toNat_num_div_den hu0_num.le]; ring
    rwa [harg] at h
  set log2Lo : ℤ := ((LOG2_LO22 / 10000 : ℕ) : ℤ)
  set log2Rat : RatQ := ⟨log2Lo, SW18_NAT⟩
  set eHalfHi := expNegHi18 u0.num.toNat (2 * u0.den)
  set eHalfLo := expNegLo18 u0.num.toNat (2 * u0.den)
  have hlog2_le : (log2Lo : ℝ) / (SW18 : ℝ) ≤ Real.log 2 := log2Rat18_le_log2
  have hlog2_nn : 0 ≤ log2Lo := Int.natCast_nonneg _
  obtain ⟨htail_nn, htail_bd⟩ := hpp_tail_bound
  set tail := if bleInt (SW18 - expNegHi18 log2Lo.toNat (2 * SW18_NAT)) 0 then SW18
              else ceilDiv (27 * expNegHi18 (25 * log2Lo.toNat) (2 * SW18_NAT) * SW18)
                (23 * 25 * (SW18 - expNegHi18 log2Lo.toNat (2 * SW18_NAT)))
  have hl := computeHppPoly_loop_sound hu0_wf hu0_num hu0_nat_le hlog2_nn hlog2_le
    heHalfHi_nn heHalfHi heHalfLo.1 heHalfLo_le (log2Rat := log2Rat)
    22 3 tail 0 0 0 0 0 0 le_rfl htail_nn le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  generalize hres : computeHppPoly.loop u0 log2Lo log2Rat eHalfHi eHalfLo 22 3 tail 0 0 0 0 0 0 = tup at hl ⊢
  rcases tup with ⟨s0, s1, s2, s3, s4, s5, s6⟩
  dsimp only at hl ⊢
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hpoly⟩ := hl
  refine ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, heHalfHi_nn, heHalfHi, heTwoHi, fun d hd => ?_⟩
  unfold higherPrimePowerFeeReal
  have hp := hpoly d hd
  have h24 : (3 + 22 - 1 : ℕ) = 24 := rfl
  rw [h24] at hp
  simp only [sub_zero, Int.cast_sub, sub_div] at hp
  linarith

theorem evalHppPoly_sound {i : ℕ} (hi : i < 206) {lo : RatQ}
    (hlo_wf : lo.WF) (hle : (hppGridRat i).val ≤ lo.val) :
    let res := evalHppPoly i (hppPolyTab.get i) lo
    higherPrimePowerFeeReal lo.val ≤ (res.1 : ℝ) / (SW18 : ℝ) ∧
    Real.exp (-lo.val / 2) ≤ (res.2.1 : ℝ) / (SW18 : ℝ) ∧
    Real.exp (-2 * lo.val) ≤ (res.2.2 : ℝ) / (SW18 : ℝ) ∧
    res.2.2 < SW18 := by
  have heTwo_lt : (hppPolyTab.get i).eTwoHi < SW18 := by
    have h := List.all_eq_true.mp hppPolyTab_eTwoHi_lt_all i (List.mem_range.mpr hi)
    exact of_decide_eq_true ((bltInt_eq _ _).symm.trans h)
  rw [hppPolyTab_get_eq i hi] at heTwo_lt ⊢
  obtain ⟨hu0_wf, hu0_lo, hu0_hi⟩ := hppGridRat_bounds hi
  set u0 := hppGridRat i
  have hcp := computeHppPoly_sound hu0_wf hu0_lo hu0_hi
  generalize hp_eq : computeHppPoly u0 = p at hcp heTwo_lt ⊢
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, heH_nn, heH_bd, heT_bd, hpoly⟩ := hcp
  have heTwo_lo : Real.exp (-2 * lo.val) ≤ (p.eTwoHi : ℝ) / (SW18 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans heT_bd
  unfold evalHppPoly; dsimp only
  by_cases hi205 : i = 205
  · have hbeq : (i == 205) = true := beq_iff_eq.mpr hi205
    simp only [hbeq, ↓reduceIte]
    have h0 := hpoly 0 le_rfl
    simp only [add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 6 ≠ 0),
      sub_zero] at h0
    refine ⟨(higherPrimePowerFeeReal_antitone hle).trans h0,
            (Real.exp_le_exp.mpr (by linarith)).trans heH_bd,
            heTwo_lo, heTwo_lt⟩
  · have hne : (i == 205) = false := beq_false_of_ne hi205
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    set d := lo.sub u0
    have hd_wf : d.WF := RatQ.sub_wf lo u0
    have hd_val : d.val = lo.val - u0.val := RatQ.sub_val hlo_wf hu0_wf
    have hd_nn : 0 ≤ d.val := by linarith
    have hd_num_nn : 0 ≤ d.num := by
      unfold RatQ.val at hd_nn
      have hden : (0 : ℝ) < (d.den : ℝ) := Nat.cast_pos.mpr hd_wf
      have h1 : (0 : ℝ) ≤ (d.num : ℝ) := (div_nonneg_iff.mp hd_nn).resolve_right (fun h => by linarith) |>.1
      exact_mod_cast h1
    set dHi := d.to18Hi
    set dLo := d.to18Lo
    have hdLo_nn : 0 ≤ dLo := by
      unfold dLo RatQ.to18Lo
      simp only [beq_false_of_ne hd_wf.ne', Bool.false_eq_true, ↓reduceIte]
      exact Int.ediv_nonneg (mul_nonneg hd_num_nn SW18_pos.le) (Int.natCast_nonneg _)
    have hdLo_le : (dLo : ℝ) / (SW18 : ℝ) ≤ d.val := RatQ.to18Lo_le hd_wf
    have hdHi_ge : d.val ≤ (dHi : ℝ) / (SW18 : ℝ) := RatQ.le_to18Hi hd_wf
    set d2Hi := mulHi18 dHi dHi; set d2Lo := mulLo18 dLo dLo
    set d3Lo := mulLo18 d2Lo dLo; set d4Hi := mulHi18 d2Hi d2Hi
    set d5Lo := mulLo18 d3Lo d2Lo; set d6Hi := mulHi18 d4Hi d2Hi
    have hd2Lo_nn : 0 ≤ d2Lo := Int.ediv_nonneg (mul_nonneg hdLo_nn hdLo_nn) SW18_pos.le
    have hd3Lo_nn : 0 ≤ d3Lo := Int.ediv_nonneg (mul_nonneg hd2Lo_nn hdLo_nn) SW18_pos.le
    have hd5Lo_nn : 0 ≤ d5Lo := Int.ediv_nonneg (mul_nonneg hd3Lo_nn hd2Lo_nn) SW18_pos.le
    have hd2Lo_le : (d2Lo : ℝ) / (SW18 : ℝ) ≤ d.val ^ 2 := by
      rw [sq]; exact mulLo18_sound hdLo_nn hdLo_nn hdLo_le hdLo_le
    have hd3Lo_le : (d3Lo : ℝ) / (SW18 : ℝ) ≤ d.val ^ 3 := by
      rw [show d.val ^ 3 = d.val ^ 2 * d.val by ring]
      exact mulLo18_sound hd2Lo_nn hdLo_nn hd2Lo_le hdLo_le
    have hd5Lo_le : (d5Lo : ℝ) / (SW18 : ℝ) ≤ d.val ^ 5 := by
      rw [show d.val ^ 5 = d.val ^ 3 * d.val ^ 2 by ring]
      exact mulLo18_sound hd3Lo_nn hd2Lo_nn hd3Lo_le hd2Lo_le
    have hd2Hi_ge : d.val ^ 2 ≤ (d2Hi : ℝ) / (SW18 : ℝ) := by
      rw [sq]; exact mulHi18_sound hd_nn hd_nn hdHi_ge hdHi_ge
    have hd4Hi_ge : d.val ^ 4 ≤ (d4Hi : ℝ) / (SW18 : ℝ) := by
      rw [show d.val ^ 4 = d.val ^ 2 * d.val ^ 2 by ring]
      exact mulHi18_sound (sq_nonneg _) (sq_nonneg _) hd2Hi_ge hd2Hi_ge
    have hd6Hi_ge : d.val ^ 6 ≤ (d6Hi : ℝ) / (SW18 : ℝ) := by
      rw [show d.val ^ 6 = d.val ^ 4 * d.val ^ 2 by ring]
      exact mulHi18_sound (pow_nonneg hd_nn 4) (sq_nonneg _) hd4Hi_ge hd2Hi_ge
    have hhpp_bd : higherPrimePowerFeeReal lo.val ≤
        ((p.c0 - mulLo18 p.c1 dLo + mulHi18 p.c2 d2Hi - mulLo18 p.c3 d3Lo +
          mulHi18 p.c4 d4Hi - mulLo18 p.c5 d5Lo + mulHi18 p.c6 d6Hi : ℤ) : ℝ) / (SW18 : ℝ) := by
      have hp := hpoly d.val hd_nn
      rw [show u0.val + d.val = lo.val by linarith] at hp
      have hm1 := mulLo18_sound hc1 hdLo_nn le_rfl hdLo_le
      have hm2 := mulHi18_sound (div_nonneg (by exact_mod_cast hc2) SW18_real_pos.le) (sq_nonneg _) le_rfl hd2Hi_ge
      have hm3 := mulLo18_sound hc3 hd3Lo_nn le_rfl hd3Lo_le
      have hm4 := mulHi18_sound (div_nonneg (by exact_mod_cast hc4) SW18_real_pos.le) (pow_nonneg hd_nn 4) le_rfl hd4Hi_ge
      have hm5 := mulLo18_sound hc5 hd5Lo_nn le_rfl hd5Lo_le
      have hm6 := mulHi18_sound (div_nonneg (by exact_mod_cast hc6) SW18_real_pos.le) (pow_nonneg hd_nn 6) le_rfl hd6Hi_ge
      push_cast; simp only [add_div, sub_div]; linarith
    set efac := SW18 - dLo / 2 + ceilDiv d2Hi 8 - d3Lo / 48 + ceilDiv d4Hi 384 - d5Lo / 3840 + ceilDiv d6Hi 46080
    have hefac_bd : Real.exp (-d.val / 2) ≤ (efac : ℝ) / (SW18 : ℝ) := by
      have hT := exp_neg_le_taylor6 (show 0 ≤ d.val / 2 by linarith)
      have hed : ∀ (v m : ℤ), 0 < m → ((v / m : ℤ) : ℝ) / (SW18 : ℝ) ≤ ((v : ℝ) / (SW18 : ℝ)) / (m : ℝ) := by
        intro v m hm; rw [div_right_comm]; exact div_le_div_of_nonneg_right (ediv_real_le v hm) SW18_real_pos.le
      have hcd : ∀ (v m : ℤ), 0 < m → ((v : ℝ) / (SW18 : ℝ)) / (m : ℝ) ≤ (ceilDiv v m : ℝ) / (SW18 : ℝ) := by
        intro v m hm; rw [div_right_comm]; exact div_le_div_of_nonneg_right (le_ceilDiv_real v hm) SW18_real_pos.le
      have ht1 : ((dLo / 2 : ℤ) : ℝ) / (SW18 : ℝ) ≤ d.val / 2 := (hed dLo 2 (by norm_num)).trans (by push_cast; linarith)
      have ht2 : d.val ^ 2 / 8 ≤ (ceilDiv d2Hi 8 : ℝ) / (SW18 : ℝ) :=
        (by linarith : d.val ^ 2 / 8 ≤ ((d2Hi : ℝ) / (SW18 : ℝ)) / 8).trans (by simpa using hcd d2Hi 8 (by norm_num))
      have ht3 : ((d3Lo / 48 : ℤ) : ℝ) / (SW18 : ℝ) ≤ d.val ^ 3 / 48 := (hed d3Lo 48 (by norm_num)).trans (by push_cast; linarith)
      have ht4 : d.val ^ 4 / 384 ≤ (ceilDiv d4Hi 384 : ℝ) / (SW18 : ℝ) :=
        (by linarith : d.val ^ 4 / 384 ≤ ((d4Hi : ℝ) / (SW18 : ℝ)) / 384).trans (by simpa using hcd d4Hi 384 (by norm_num))
      have ht5 : ((d5Lo / 3840 : ℤ) : ℝ) / (SW18 : ℝ) ≤ d.val ^ 5 / 3840 := (hed d5Lo 3840 (by norm_num)).trans (by push_cast; linarith)
      have ht6 : d.val ^ 6 / 46080 ≤ (ceilDiv d6Hi 46080 : ℝ) / (SW18 : ℝ) :=
        (by linarith : d.val ^ 6 / 46080 ≤ ((d6Hi : ℝ) / (SW18 : ℝ)) / 46080).trans (by simpa using hcd d6Hi 46080 (by norm_num))
      have harg : -d.val / 2 = -(d.val / 2) := by ring
      have hT' : Real.exp (-d.val / 2) ≤
          1 - d.val / 2 + d.val ^ 2 / 8 - d.val ^ 3 / 48 + d.val ^ 4 / 384 - d.val ^ 5 / 3840 + d.val ^ 6 / 46080 := by
        rw [harg]; refine hT.trans_eq ?_; ring
      dsimp [efac]; push_cast; simp only [add_div, sub_div, div_self SW18_real_pos.ne']; linarith
    have heHalf_bd : Real.exp (-lo.val / 2) ≤ (mulHi18 p.eHalfHi efac : ℝ) / (SW18 : ℝ) := by
      have hsplit : Real.exp (-lo.val / 2) = Real.exp (-u0.val / 2) * Real.exp (-d.val / 2) := by
        rw [← Real.exp_add]; congr 1; linarith
      rw [hsplit]
      exact mulHi18_sound (Real.exp_pos _).le (Real.exp_pos _).le heH_bd hefac_bd
    exact ⟨hhpp_bd, heHalf_bd, heTwo_lo, heTwo_lt⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
