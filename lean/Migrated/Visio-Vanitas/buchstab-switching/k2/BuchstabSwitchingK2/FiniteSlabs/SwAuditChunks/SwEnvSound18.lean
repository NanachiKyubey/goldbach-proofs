import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSoundGAlpha
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSoundHpp
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSoundAbel
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundHarmonics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

lemma buildOneEnvChoice_alpha (al rad wid : RatQ) (m : ℕ) :
    (buildOneEnvChoice al rad wid m).alpha = al := by
  unfold buildOneEnvChoice; dsimp only; split_ifs <;> rfl

lemma buildOneEnvChoice_radius (al rad wid : RatQ) (m : ℕ) :
    (buildOneEnvChoice al rad wid m).radius = rad := by
  unfold buildOneEnvChoice; dsimp only; split_ifs <;> rfl

lemma buildOneEnvChoice_width (al rad wid : RatQ) (m : ℕ) :
    (buildOneEnvChoice al rad wid m).width = wid := by
  unfold buildOneEnvChoice; dsimp only; split_ifs <;> rfl

lemma buildOneEnvChoice_gAlpha18 (al rad wid : RatQ) (m : ℕ) :
    (buildOneEnvChoice al rad wid m).gAlpha18 = clampedGAlphaHi18 al := by
  unfold buildOneEnvChoice; dsimp only; split_ifs <;> rfl

lemma buildOneEnvChoice_halfW (al rad wid : RatQ) (m : ℕ) :
    (buildOneEnvChoice al rad wid m).halfW = wid.div (RatQ.ofNat 2) := by
  unfold buildOneEnvChoice; dsimp only; split_ifs <;> rfl

lemma buildOneEnvChoice_multQ (al rad wid : RatQ) (m : ℕ) :
    (buildOneEnvChoice al rad wid m).multQ =
      (((al.mul al).add ((wid.div (RatQ.ofNat 2)).mul (wid.div (RatQ.ofNat 2)))).div
        (al.mul (RatQ.ofNat 2))).mul (RatQ.ofNat 2) := by
  unfold buildOneEnvChoice; dsimp only; split_ifs <;> rfl

lemma buildOneEnvChoice_short0Mul18 (al rad wid : RatQ) (m : ℕ) :
    (buildOneEnvChoice al rad wid m).short0Mul18 =
      (((al.mul al).add (rad.mul rad)).div (al.mul (RatQ.ofNat 2))).to18Hi := by
  unfold buildOneEnvChoice; dsimp only; split_ifs <;> rfl

lemma buildOneEnvChoice_zkMode (al rad wid : RatQ) (m : ℕ) :
    (buildOneEnvChoice al rad wid m).zkMode = m := by
  unfold buildOneEnvChoice; dsimp only
  split_ifs with h0
  · exact (beq_iff_eq.mp h0).symm
  · rfl

lemma buildOneEnvChoice_fixedRows (al rad wid : RatQ) :
    (buildOneEnvChoice al rad wid 0).fixedRows = (List.range 512).map fun n =>
      let tn := rad.add (wid.mul (RatQ.ofNat n))
      let sh := logRatHi18 ((RatQ.ofNat 1).add ((tn.add (wid.div (RatQ.ofNat 2))).div (RatQ.ofNat 4))) (RatQ.ofNat 1)
      (tn.num.toNat, tn.den, sh) := by
  unfold buildOneEnvChoice
  simp only [beq_self_eq_true, ↓reduceIte]

lemma buildOneEnvChoice_endQ_zero (al rad wid : RatQ) :
    (buildOneEnvChoice al rad wid 0).endQ = rad.add (wid.mul (RatQ.ofNat 511)) := by
  unfold buildOneEnvChoice
  simp only [beq_self_eq_true, ↓reduceIte]

lemma buildOneEnvChoice_wideRows (al rad wid : RatQ) {m : ℕ} (hm : m ≠ 0) :
    (buildOneEnvChoice al rad wid m).wideRows = (buildWideBins rad wid al (m == 2)).1 := by
  unfold buildOneEnvChoice; dsimp only
  simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]

lemma buildOneEnvChoice_endQ_wide (al rad wid : RatQ) {m : ℕ} (hm : m ≠ 0) :
    (buildOneEnvChoice al rad wid m).endQ = (buildWideBins rad wid al (m == 2)).2 := by
  unfold buildOneEnvChoice; dsimp only
  simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]

lemma cum_abel_bins_sound
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {S : ℤ} (hS : 0 < S) {scaleSh : ℤ} (hscale : 0 < scaleSh)
    (hs_eq : (S : ℝ) = (SW18 : ℝ) * (scaleSh : ℝ)) (hsc_cases : scaleSh = 1 ∨ scaleSh = 10000)
    (rows : List (ℕ × ℕ × ℤ × RatQ)) (hs : List ℤ) (edges : List ℝ)
    (hn1 : 1 ≤ rows.length) (hed_len : edges.length = rows.length + 1)
    (hcum_ok : checkCumAbelOkFast rows hs = true)
    (hheight_le : ∀ (j : ℕ) (_hj : j < rows.length) (hj' : j < hs.length) (hje : j < edges.length),
      trapezoidFourierEnvelope a b wLo wHi (edges[j]'hje) ≤ (hs[j]'hj' : ℝ) / (S : ℝ)) :
    let n := rows.length
    let edgesF : Fin (n + 1) → ℝ := fun j => edges[j.val]'(by lia)
    let coeffF : Fin n → ℝ := fun j => (rows[j.val]'j.isLt).2.2.2.val
    let shiftF : Fin n → ℝ := fun j => ((rows[j.val]'j.isLt).2.2.1 : ℝ) / (SW18 : ℝ)
    let h_val : Fin (n + 1) → ℝ := fun j =>
      if j.val < n then trapezoidFourierEnvelope a b wLo wHi (edgesF j) else 0
    let res := if scaleSh == 1 then foldCumAbelFast rows hs 0 0 else foldCumAbelFast22 rows hs 0 0
    0 ≤ (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j) ∧
    0 ≤ (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j * shiftF j) ∧
    (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j) ≤ (res.1 : ℝ) / (S : ℝ) ∧
    (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j * shiftF j) ≤ (res.2 : ℝ) / (S : ℝ) := by
  dsimp only
  cases rows with
  | nil => simp at hn1
  | cons r0 rs0 =>
    cases hs with
    | nil => simp [checkCumAbelOkFast] at hcum_ok
    | cons h0_v hs0 =>
      rcases r0 with ⟨p0, q0, sh0, c0⟩
      simp only [checkCumAbelOkFast, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hcum_ok
      obtain ⟨⟨⟨hh0_0, hc0_p⟩, hsh0_0⟩, hgo_ok⟩ := hcum_ok
      obtain ⟨hlen_tl, hall_tl, hadj_tl⟩ := checkCumAbelOkFastGo_props sh0 c0 h0_v rs0 hs0 hc0_p hsh0_0 hgo_ok
      have hhs_len : ((p0, q0, sh0, c0) :: rs0).length = (h0_v :: hs0).length := by simp [hlen_tl]
      have hall_cum : ∀ (j : ℕ) (hj : j < ((p0, q0, sh0, c0) :: rs0).length),
          0 ≤ (h0_v :: hs0)[j]'(by lia) ∧ (((p0, q0, sh0, c0) :: rs0)[j]'hj).2.2.2.isPos = true ∧
          0 ≤ (((p0, q0, sh0, c0) :: rs0)[j]'hj).2.2.1 := by
        intro j hj
        cases j with
        | zero => exact ⟨hh0_0, hc0_p, hsh0_0⟩
        | succ j' =>
          have hj' : j' < rs0.length := Nat.lt_of_succ_lt_succ hj
          obtain ⟨a1, _, a3, a4, _, _⟩ := hall_tl j' hj'
          exact ⟨a1, a3, a4⟩
      have hadj_cum : ∀ (j : ℕ) (hj : j + 1 < ((p0, q0, sh0, c0) :: rs0).length),
          (h0_v :: hs0)[j + 1]'(by lia) ≤ (h0_v :: hs0)[j]'(by lia) ∧
          (((p0, q0, sh0, c0) :: rs0)[j]'(by lia)).2.2.2.val ≤ (((p0, q0, sh0, c0) :: rs0)[j + 1]'hj).2.2.2.val ∧
          (((p0, q0, sh0, c0) :: rs0)[j]'(by lia)).2.2.2.val * ((((p0, q0, sh0, c0) :: rs0)[j]'(by lia)).2.2.1 : ℝ) ≤
            (((p0, q0, sh0, c0) :: rs0)[j + 1]'hj).2.2.2.val * ((((p0, q0, sh0, c0) :: rs0)[j + 1]'hj).2.2.1 : ℝ) := by
        intro j hj
        cases j with
        | zero =>
          have h0_lt : 0 < rs0.length := Nat.lt_of_succ_lt_succ hj
          obtain ⟨_, a2, _, _, a5, a6⟩ := hall_tl 0 h0_lt
          exact ⟨a2, a5, a6⟩
        | succ j' =>
          have hj' : j' + 1 < rs0.length := Nat.lt_of_succ_lt_succ hj
          exact hadj_tl j' hj'
      set rr := (p0, q0, sh0, c0) :: rs0
      set hh := h0_v :: hs0
      set n := rr.length
      set edgesF : Fin (n + 1) → ℝ := fun j => edges[j.val]'(by lia)
      set coeffF : Fin n → ℝ := fun j => (rr[j.val]'j.isLt).2.2.2.val
      set shiftF : Fin n → ℝ := fun j => ((rr[j.val]'j.isLt).2.2.1 : ℝ) / (SW18 : ℝ)
      set h_val : Fin (n + 1) → ℝ := fun j =>
        if j.val < n then trapezoidFourierEnvelope a b wLo wHi (edgesF j) else 0
      set H_val : Fin (n + 1) → ℝ := fun j =>
        if hj : j.val < n then (hh[j.val]'(by lia) : ℝ) / (S : ℝ) else 0
      have hh_le_H : ∀ j : Fin n, h_val j.castSucc ≤ H_val j.castSucc := by
        intro j
        simp only [h_val, H_val, Fin.val_castSucc, j.isLt, ↓reduceDIte, ↓reduceIte]
        exact hheight_le j.val j.isLt (by lia) (by lia)
      have hcoeff_mono : Monotone coeffF := by
        intro j1 j2 hle
        have hind : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < n) →
            (rr[k]'(Nat.lt_of_le_of_lt (Nat.le_add_right k d) hk)).2.2.2.val ≤ (rr[k + d]'hk).2.2.2.val := by
          intro d; induction d with
          | zero => intro k _; exact le_rfl
          | succ d ihd =>
            intro k hk
            exact (ihd k (Nat.lt_of_succ_lt hk)).trans (hadj_cum (k + d) hk).2.1
        have heq : j1.val + (j2.val - j1.val) = j2.val := Nat.add_sub_of_le (Fin.le_def.mp hle)
        have h1 := hind (j2.val - j1.val) j1.val (heq.symm ▸ j2.isLt)
        simpa [coeffF, heq] using h1
      have hcs_mono : Monotone (fun j : Fin n => coeffF j * shiftF j) := by
        intro j1 j2 hle
        have hind : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < n) →
            (rr[k]'(Nat.lt_of_le_of_lt (Nat.le_add_right k d) hk)).2.2.2.val *
              ((rr[k]'(Nat.lt_of_le_of_lt (Nat.le_add_right k d) hk)).2.2.1 : ℝ) ≤
              (rr[k + d]'hk).2.2.2.val * ((rr[k + d]'hk).2.2.1 : ℝ) := by
          intro d; induction d with
          | zero => intro k _; exact le_rfl
          | succ d ihd =>
            intro k hk
            exact (ihd k (Nat.lt_of_succ_lt hk)).trans (hadj_cum (k + d) hk).2.2
        have heq : j1.val + (j2.val - j1.val) = j2.val := Nat.add_sub_of_le (Fin.le_def.mp hle)
        have h1 := hind (j2.val - j1.val) j1.val (heq.symm ▸ j2.isLt)
        dsimp [coeffF, shiftF]
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by simpa [heq] using h1) SW18_real_pos.le
      have habel1 := abel_sum_mono h_val H_val coeffF (by simp [h_val]) (by simp [H_val])
        (fun j => by simp only [h_val, Fin.val_castSucc, j.isLt, ↓reduceIte]; exact trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab)
        hh_le_H (fun j => (RatQ.isPos_val (hall_cum j.val j.isLt).2.1).le) hcoeff_mono
      have habel2 := abel_sum_mono h_val H_val (fun j => coeffF j * shiftF j) (by simp [h_val]) (by simp [H_val])
        (fun j => by simp only [h_val, Fin.val_castSucc, j.isLt, ↓reduceIte]; exact trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab)
        hh_le_H (fun j => mul_nonneg (RatQ.isPos_val (hall_cum j.val j.isLt).2.1).le
          (div_nonneg (by exact_mod_cast (hall_cum j.val j.isLt).2.2) SW18_real_pos.le)) hcs_mono
      have hfold := foldCumAbelFast_sound_aux hS hscale hs_eq
        rr hh 0 0 hn1 hhs_len hall_cum (fun j hj => (hadj_cum j hj).1) hsc_cases
      simp only [Int.cast_zero, zero_div, zero_add] at hfold
      refine ⟨habel1.1, by simpa only [mul_assoc] using habel2.1, habel1.2.trans hfold.1, ?_⟩
      calc (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j * shiftF j)
          = ∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * (coeffF j * shiftF j) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : Fin n, (H_val j.castSucc - H_val j.succ) * (coeffF j * shiftF j) := habel2.2
        _ = ∑ j : Fin n, (H_val j.castSucc - H_val j.succ) * coeffF j * shiftF j :=
            Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := hfold.2

private lemma fixedN_bins_sound (N : ℕ) (hN_hi : N ≤ 512) {al rad wid multQ : RatQ}
    (hal_p : al.isPos = true) (hrad_nn : rad.isNonneg = true) (hrad_hi : rad.val ≤ 100)
    (hwid_p : wid.isPos = true) (hwid_hi : wid.val ≤ 100)
    (hmultQ_val : multQ.val = 2 * ((al.val ^ 2 + (wid.val / 2) ^ 2) / (2 * al.val))) :
    let rows : List (ℕ × ℕ × ℤ) := (List.range N).map fun n =>
      let tn := rad.add (wid.mul (RatQ.ofNat n))
      let sh := logRatHi18 ((RatQ.ofNat 1).add ((tn.add (wid.div (RatQ.ofNat 2))).div (RatQ.ofNat 4))) (RatQ.ofNat 1)
      (tn.num.toNat, tn.den, sh)
    ∃ bins : List (ℝ × ℝ × ℝ × ℝ),
      bins.length = rows.length ∧
      (∀ b4 ∈ bins, 0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
        ValidZeroIntervalCoeff al.val (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2) ∧
      (∀ ξ : ℝ, rad.val < ξ → ξ < rad.val + wid.val * (N : ℝ) →
        ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1) ∧
      (∀ (j : ℕ) (hj1 : j < rows.length) (hj2 : j < bins.length),
        let row := rows[j]'hj1; let b4 := bins[j]'hj2
        0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = b4.1 ∧
        multQ.val = 2 * b4.2.2.1 ∧ 0 ≤ row.2.2 ∧ b4.2.2.2 = (row.2.2 : ℝ) / (SW18 : ℝ)) ∧
      (∀ b4 ∈ bins, 0 ≤ 2 * b4.2.2.1 ∧ 0 ≤ b4.2.2.2) := by
  have hal_pos := RatQ.isPos_val hal_p
  have hrad_wf := RatQ.wf_of_isNonneg hrad_nn
  have hrad_val_nn := RatQ.isNonneg_val hrad_nn
  have hwid_wf := RatQ.wf_of_isPos hwid_p
  have hwid_pos := RatQ.isPos_val hwid_p
  set factorR : ℝ := (al.val ^ 2 + (wid.val / 2) ^ 2) / (2 * al.val)
  set bins : List (ℝ × ℝ × ℝ × ℝ) := (List.range N).map fun n =>
    let tn := rad.add (wid.mul (RatQ.ofNat n))
    let sh := logRatHi18 ((RatQ.ofNat 1).add ((tn.add (wid.div (RatQ.ofNat 2))).div (RatQ.ofNat 4))) (RatQ.ofNat 1)
    (tn.val, tn.val + wid.val, factorR, (sh : ℝ) / (SW18 : ℝ))
  refine ⟨bins, by simp only [bins, List.length_map], ?_, ?_, ?_, ?_⟩
  · intro b4 hb4
    rcases List.mem_map.mp hb4 with ⟨n, hn, rfl⟩
    have hn512 : n < 512 := Nat.lt_of_lt_of_le (List.mem_range.mp hn) hN_hi
    set tn := rad.add (wid.mul (RatQ.ofNat n))
    have htn_wf : tn.WF := RatQ.add_wf _ _
    have htn_val : tn.val = rad.val + wid.val * (n : ℝ) := by
      dsimp [tn]; rw [RatQ.add_val hrad_wf (RatQ.mul_wf _ _), RatQ.mul_val hwid_wf (RatQ.ofNat_wf n), RatQ.ofNat_val]
    have htn_nn : 0 ≤ tn.val := by rw [htn_val]; positivity
    refine ⟨htn_nn, by linarith, Or.inl ⟨?_, ?_⟩⟩
    · have hsub : tn.val + wid.val - tn.val = wid.val := by ring
      rw [hsub]
    · set snum := (RatQ.ofNat 1).add ((tn.add (wid.div (RatQ.ofNat 2))).div (RatQ.ofNat 4))
      have hsnum_wf : snum.WF := RatQ.add_wf _ _
      have hsnum_val : snum.val = 1 + (tn.val + wid.val / 2) / 4 := by
        dsimp [snum]
        rw [RatQ.add_val (RatQ.ofNat_wf 1) (RatQ.div_wf _ _), RatQ.ofNat_val,
            RatQ.div_val (RatQ.add_wf _ _) (RatQ.ofNat_wf 4) (by decide), RatQ.ofNat_val,
            RatQ.add_val htn_wf (RatQ.div_wf _ _), RatQ.div_val hwid_wf (RatQ.ofNat_wf 2) (by decide), RatQ.ofNat_val]
        norm_num
      have hsnum_pos : snum.isPos = true := (RatQ.isPos_iff).mpr ⟨by
        have hv : (0 : ℝ) < snum.val := by rw [hsnum_val]; linarith
        unfold RatQ.val at hv
        have hd : (0 : ℝ) < (snum.den : ℝ) := Nat.cast_pos.mpr hsnum_wf
        exact_mod_cast (show (0 : ℝ) < (snum.num : ℝ) by nlinarith only [hv, hd, div_mul_cancel₀ (snum.num : ℝ) hd.ne']), hsnum_wf⟩
      have hmid_eq : (tn.val + (tn.val + wid.val)) / 2 = tn.val + wid.val / 2 := by ring
      rw [hmid_eq]
      have htn_hi : tn.val ≤ 52000 := by
        have hnR : (n : ℝ) ≤ 512 := by exact_mod_cast hn512.le
        rw [htn_val]; nlinarith only [hrad_hi, hwid_hi, hnR, hwid_pos]
      have hsn_lt : snum.val < (RatQ.ofNat 1).val * ((2 ^ 200 : ℕ) : ℝ) := by
        rw [RatQ.ofNat_val, Nat.cast_one, one_mul, hsnum_val]
        have h200 : (20000 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by norm_num
        linarith
      have hlog := logRatHi18_sound hsnum_pos (by decide : (RatQ.ofNat 1).isPos = true)
        (by rw [RatQ.ofNat_val]; simpa using (by linarith : (1 : ℝ) ≤ snum.val)) hsn_lt
      rw [RatQ.ofNat_val, Nat.cast_one, div_one, hsnum_val] at hlog
      exact hlog
  · intro ξ h1 h2
    set n := Nat.floor ((ξ - rad.val) / wid.val)
    have hn_lt : n < N := by
      have hq : (ξ - rad.val) / wid.val < (N : ℝ) := by
        rw [div_lt_iff₀ hwid_pos]; linarith
      exact (Nat.floor_lt (div_nonneg (by linarith) hwid_pos.le)).mpr hq
    have hfl_le : (n : ℝ) ≤ (ξ - rad.val) / wid.val := Nat.floor_le (div_nonneg (by linarith) hwid_pos.le)
    have hlt_fl : (ξ - rad.val) / wid.val < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have htn_val : (rad.add (wid.mul (RatQ.ofNat n))).val = rad.val + wid.val * (n : ℝ) := by
      rw [RatQ.add_val hrad_wf (RatQ.mul_wf _ _), RatQ.mul_val hwid_wf (RatQ.ofNat_wf n), RatQ.ofNat_val]
    refine ⟨_, List.mem_map.mpr ⟨n, List.mem_range.mpr hn_lt, rfl⟩, ?_, ?_⟩
    · dsimp only; rw [htn_val]; have := (le_div_iff₀ hwid_pos).mp hfl_le; linarith
    · dsimp only; rw [htn_val]; have := (div_lt_iff₀ hwid_pos).mp hlt_fl; linarith
  · intro j hj1 hj2
    simp only [bins, List.getElem_map, List.getElem_range]
    set tn := rad.add (wid.mul (RatQ.ofNat j))
    have htn_wf : tn.WF := RatQ.add_wf _ _
    have htn_val : tn.val = rad.val + wid.val * (j : ℝ) := by
      dsimp [tn]; rw [RatQ.add_val hrad_wf (RatQ.mul_wf _ _), RatQ.mul_val hwid_wf (RatQ.ofNat_wf j), RatQ.ofNat_val]
    have htn_num_nn : 0 ≤ tn.num := by
      have hv : 0 ≤ tn.val := by rw [htn_val]; positivity
      unfold RatQ.val at hv
      have hd : (0 : ℝ) < (tn.den : ℝ) := Nat.cast_pos.mpr htn_wf
      exact_mod_cast (show (0 : ℝ) ≤ (tn.num : ℝ) by nlinarith only [hv, hd, div_mul_cancel₀ (tn.num : ℝ) hd.ne'])
    have hsh_nn : 0 ≤ logRatHi18 ((RatQ.ofNat 1).add ((tn.add (wid.div (RatQ.ofNat 2))).div (RatQ.ofNat 4))) (RatQ.ofNat 1) := by
      unfold logRatHi18; split_ifs
      · exact le_rfl
      · exact logPosHi18_nonneg _ _
    exact ⟨htn_wf, RatQ.toNat_num_div_den htn_num_nn, hmultQ_val, hsh_nn, trivial⟩
  · intro b4 hb4
    rcases List.mem_map.mp hb4 with ⟨n, _, rfl⟩
    have hsh_nn : 0 ≤ logRatHi18 ((RatQ.ofNat 1).add (((rad.add (wid.mul (RatQ.ofNat n))).add (wid.div (RatQ.ofNat 2))).div (RatQ.ofNat 4))) (RatQ.ofNat 1) := by
      unfold logRatHi18; split_ifs
      · exact le_rfl
      · exact logPosHi18_nonneg _ _
    exact ⟨by positivity, div_nonneg (by exact_mod_cast hsh_nn) SW18_real_pos.le⟩


lemma envWin_second_nonneg {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi)
    (hlo : 0 < a - wLo) (hab : a ≤ b) :
    0 ≤ ((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
      ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
        (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi) := by
  have ha : 0 < a := by linarith only [hlo, hwLo]
  have hb : 0 < b := by linarith only [ha, hab]
  have hhi : 0 < b + wHi := by linarith only [hb, hwHi]
  have hvar1 : 0 ≤ (a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo := by
    refine div_nonneg (mul_nonneg hlo.le ?_) hwLo.le
    have := one_div_le_one_div_of_le (sq_pos_of_pos hlo) (by nlinarith only [hlo, hwLo, ha] : (a - wLo) ^ 2 ≤ a ^ 2)
    linarith only [this]
  have hvar2 : 0 ≤ 1 / a ^ 2 - 1 / b ^ 2 := by
    have := one_div_le_one_div_of_le (sq_pos_of_pos ha) (by nlinarith only [ha, hab] : a ^ 2 ≤ b ^ 2)
    linarith only [this]
  have hvar3 : 0 ≤ (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi := by
    refine div_nonneg (mul_nonneg hhi.le ?_) hwHi.le
    have := one_div_le_one_div_of_le (sq_pos_of_pos hb) (by nlinarith only [hb, hwHi] : b ^ 2 ≤ (b + wHi) ^ 2)
    linarith only [this]
  have hj : 0 ≤ (1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi := by positivity
  linarith only [hvar1, hvar2, hvar3, hj]

lemma env_binPartition_AB (hGRH : CitedPremises.UpstreamGRHPremise)
    {bCell a b wLo wHi α r E w secondR : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo8 : 8 ≤ a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hr : 0 ≤ r) (hE1 : 1 ≤ E) (hw : 0 < w)
    (hsec_eq : secondR =
      ((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
      ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
        (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi))
    (hsec_nn : 0 ≤ secondR)
    {S sp1 sp2 shT lgT s0 : ℤ}
    (bins : List (ℝ × ℝ × ℝ × ℝ))
    (hbins_valid : ∀ b4 ∈ bins, 0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
      ValidZeroIntervalCoeff α (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2)
    (hbins_cover : ∀ ξ : ℝ, r < ξ → ξ < E + w → ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1)
    (hb4_nn : ∀ b4 ∈ bins, 0 ≤ 2 * b4.2.2.1 ∧ 0 ≤ b4.2.2.2)
    (hs0_bd : windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α)) ≤ (s0 : ℝ) / (S : ℝ))
    (hfold : (s0 : ℝ) / (S : ℝ) +
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum ≤ (sp1 : ℝ) / (S : ℝ) ∧
      ((0 : ℤ) : ℝ) / (S : ℝ) +
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum ≤ (sp2 : ℝ) / (S : ℝ))
    (hshT_bd : (2 * ((α ^ 2 + (w / 2) ^ 2) / (2 * α)) / w * secondR) / E ≤ (shT : ℝ) / (S : ℝ))
    (hlgT_bd : (2 * ((α ^ 2 + (w / 2) ^ 2) / (2 * α)) / w * secondR) *
        ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) ≤ (lgT : ℝ) / (S : ℝ)) :
    ∃ A B₀ : ℝ, 0 ≤ A ∧ 0 ≤ B₀ ∧
      A ≤ ((sp1 + shT : ℤ) : ℝ) / (S : ℝ) ∧ B₀ ≤ ((sp2 + lgT : ℤ) : ℝ) / (S : ℝ) ∧
      ∀ {N : ℕ}, 0 < N → Real.log (N : ℝ) ≤ bCell →
        ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ t : ℝ,
            ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
              (clampedGAlpha α * A + B₀ +
                windowIntegral a b wLo wHi * (Real.exp (-(a - wLo) / 2) / (1 - Real.exp (-2 * (a - wLo)))) +
                ((1 / 2 : ℝ) * sumInvPrimesIcc ((a - wLo) / 2) ((b + wHi) / 2) + higherPrimePowerFeeReal (a - wLo)) +
                bCell * (Real.exp (-(a - wLo) / 2) / (a - wLo))) +
              (A + Real.exp (-(a - wLo) / 2) / (a - wLo)) * Real.log (f : ℝ) + A * Real.log (4 + |t|) := by
  have hlo_pos : 0 < a - wLo := by linarith only [hlo8]
  have hE_pos : 0 < E := by linarith only [hE1]
  have hα_pos : 0 < α := by linarith only [hα1]
  set factorR := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
  set tailScaleR := (2 * factorR / w) * secondR
  have hts_nn : 0 ≤ tailScaleR := mul_nonneg (div_nonneg (by positivity) hw.le) hsec_nn
  set A := windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α)) +
    (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum + tailScaleR / E
  set B₀ := (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum +
    tailScaleR * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
  have hA_nn : 0 ≤ A := add_nonneg (add_nonneg
    (mul_nonneg (windowIntegral_nonneg hwLo hwHi hlo_pos hab) (by positivity))
    (List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨b4, hb4, rfl⟩
      exact mul_nonneg (hb4_nn b4 hb4).1 (trapezoidFourierEnvelope_nonneg hwLo hwHi hlo_pos hab)))
    (div_nonneg hts_nn hE_pos.le)
  have hB0_nn : 0 ≤ B₀ := add_nonneg
    (List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨b4, hb4, rfl⟩
      exact mul_nonneg (mul_nonneg (hb4_nn b4 hb4).1 (trapezoidFourierEnvelope_nonneg hwLo hwHi hlo_pos hab)) (hb4_nn b4 hb4).2)
    (mul_nonneg hts_nn (add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg hE1) zero_le_one) hE_pos.le) (by positivity)))
  have hA_bd : A ≤ ((sp1 + shT : ℤ) : ℝ) / (S : ℝ) := by
    rw [show ((sp1 + shT : ℤ) : ℝ) / (S : ℝ) = (sp1 : ℝ) / (S : ℝ) + (shT : ℝ) / (S : ℝ) by rw [Int.cast_add, add_div]]
    dsimp only [A, tailScaleR, factorR]; linarith only [hs0_bd, hfold.1, hshT_bd]
  have hB0_bd : B₀ ≤ ((sp2 + lgT : ℤ) : ℝ) / (S : ℝ) := by
    rw [show ((sp2 + lgT : ℤ) : ℝ) / (S : ℝ) = (sp2 : ℝ) / (S : ℝ) + (lgT : ℝ) / (S : ℝ) by rw [Int.cast_add, add_div]]
    dsimp only [B₀, tailScaleR, factorR]
    simp only [Int.cast_zero, zero_div, zero_add] at hfold
    linarith only [hfold.2, hlgT_bd]
  refine ⟨A, B₀, hA_nn, hB0_nn, hA_bd, hB0_bd, fun {N} hN hNB {f} _ ψ hprim hψ t => ?_⟩
  have hcore := trapezoid_primeSum_envelope_of_binPartition hGRH hwLo hwHi hlo8 hab
    hα1 hα2 hr hE1 hw bins hbins_valid hbins_cover hN hNB ψ hprim hψ t
  simpa only [A, B₀, tailScaleR, factorR, hsec_eq, sumInvPrimesIcc] using hcore

lemma env_cumAbel_AB (hGRH : CitedPremises.UpstreamGRHPremise)
    {bCell a b wLo wHi α E w secondR : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo8 : 8 ≤ a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hE1 : 1 ≤ E) (hw : 0 < w)
    (hsec_eq : secondR =
      ((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
      ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
        (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi))
    (hsec_nn : 0 ≤ secondR)
    {S sp1 sp2 shT lgT : ℤ}
    (n : ℕ) (hn1 : 1 ≤ n)
    (edgesF : Fin (n + 1) → ℝ) (hed0 : edgesF 0 = 0) (hed_mono : Monotone edgesF)
    (hed_end : E + w ≤ edgesF (Fin.last n))
    (coeffF shiftF : Fin n → ℝ)
    (hvalid : ∀ j : Fin n, ValidZeroIntervalCoeff α (2 * edgesF j.succ) 0 (coeffF j) (shiftF j))
    (hcum :
      let h_val : Fin (n + 1) → ℝ := fun j =>
        if j.val < n then trapezoidFourierEnvelope a b wLo wHi (edgesF j) else 0
      0 ≤ (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j) ∧
      0 ≤ (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j * shiftF j) ∧
      (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j) ≤ (sp1 : ℝ) / (S : ℝ) ∧
      (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j * shiftF j) ≤ (sp2 : ℝ) / (S : ℝ))
    (hshT_bd : (2 * ((α ^ 2 + (w / 2) ^ 2) / (2 * α)) / w * secondR) / E ≤ (shT : ℝ) / (S : ℝ))
    (hlgT_bd : (2 * ((α ^ 2 + (w / 2) ^ 2) / (2 * α)) / w * secondR) *
        ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) ≤ (lgT : ℝ) / (S : ℝ)) :
    ∃ A B₀ : ℝ, 0 ≤ A ∧ 0 ≤ B₀ ∧
      A ≤ ((sp1 + shT : ℤ) : ℝ) / (S : ℝ) ∧ B₀ ≤ ((sp2 + lgT : ℤ) : ℝ) / (S : ℝ) ∧
      ∀ {N : ℕ}, 0 < N → Real.log (N : ℝ) ≤ bCell →
        ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ t : ℝ,
            ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
              (clampedGAlpha α * A + B₀ +
                windowIntegral a b wLo wHi * (Real.exp (-(a - wLo) / 2) / (1 - Real.exp (-2 * (a - wLo)))) +
                ((1 / 2 : ℝ) * sumInvPrimesIcc ((a - wLo) / 2) ((b + wHi) / 2) + higherPrimePowerFeeReal (a - wLo)) +
                bCell * (Real.exp (-(a - wLo) / 2) / (a - wLo))) +
              (A + Real.exp (-(a - wLo) / 2) / (a - wLo)) * Real.log (f : ℝ) + A * Real.log (4 + |t|) := by
  have hE_pos : 0 < E := by linarith only [hE1]
  have hα_pos : 0 < α := by linarith only [hα1]
  set factorR := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
  set tailScaleR := (2 * factorR / w) * secondR
  have hts_nn : 0 ≤ tailScaleR := mul_nonneg (div_nonneg (by positivity) hw.le) hsec_nn
  set h_val : Fin (n + 1) → ℝ := fun j =>
    if j.val < n then trapezoidFourierEnvelope a b wLo wHi (edgesF j) else 0
  set A := (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j) + tailScaleR / E
  set B₀ := (∑ j : Fin n, (h_val j.castSucc - h_val j.succ) * coeffF j * shiftF j) +
    tailScaleR * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
  have hA_nn : 0 ≤ A := add_nonneg hcum.1 (div_nonneg hts_nn hE_pos.le)
  have hB0_nn : 0 ≤ B₀ := add_nonneg hcum.2.1
    (mul_nonneg hts_nn (add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg hE1) zero_le_one) hE_pos.le) (by positivity)))
  have hA_bd : A ≤ ((sp1 + shT : ℤ) : ℝ) / (S : ℝ) := by
    rw [show ((sp1 + shT : ℤ) : ℝ) / (S : ℝ) = (sp1 : ℝ) / (S : ℝ) + (shT : ℝ) / (S : ℝ) by rw [Int.cast_add, add_div]]
    dsimp only [A, tailScaleR, factorR]; linarith only [hcum.2.2.1, hshT_bd]
  have hB0_bd : B₀ ≤ ((sp2 + lgT : ℤ) : ℝ) / (S : ℝ) := by
    rw [show ((sp2 + lgT : ℤ) : ℝ) / (S : ℝ) = (sp2 : ℝ) / (S : ℝ) + (lgT : ℝ) / (S : ℝ) by rw [Int.cast_add, add_div]]
    dsimp only [B₀, tailScaleR, factorR]; linarith only [hcum.2.2.2, hlgT_bd]
  refine ⟨A, B₀, hA_nn, hB0_nn, hA_bd, hB0_bd, fun {N} hN hNB {f} _ ψ hprim hψ t => ?_⟩
  have hcore := trapezoid_primeSum_envelope_of_cumulativeBins hGRH hwLo hwHi hlo8 hab
    hα1 hα2 hE1 hw n hn1 edgesF hed0 hed_mono hed_end coeffF shiftF hvalid hN hNB ψ hprim hψ t
  simpa only [A, B₀, tailScaleR, factorR, hsec_eq, sumInvPrimesIcc, h_val] using hcore


structure SwChoiceProps (i : ℕ) : Prop where
  hal_p : (swEnvParams i).1.isPos = true
  hrad_nn : (swEnvParams i).2.1.isNonneg = true
  hwid_p : (swEnvParams i).2.2.1.isPos = true
  hal_12 : (1 / 2 : ℝ) < (swEnvParams i).1.val
  hal_52 : (swEnvParams i).1.val ≤ 5 / 2
  hrad_val_nn : 0 ≤ (swEnvParams i).2.1.val
  hrad_val_hi : (swEnvParams i).2.1.val ≤ 100
  hwid_pos : 0 < (swEnvParams i).2.2.1.val
  hwid_val_hi : (swEnvParams i).2.2.1.val ≤ 100
  hm_le2 : (swEnvParams i).2.2.2.ble 2 = true
  hend_p : (swEnvChoice i).endQ.isPos = true
  hmult_p : (swEnvChoice i).multQ.isPos = true
  hhalfW_p : (swEnvChoice i).halfW.isPos = true
  hendLo_pos : 0 < (swEnvChoice i).endQ.to18Lo
  hend2Lo_pos : 0 < mulLo18 (swEnvChoice i).endQ.to18Lo (swEnvChoice i).endQ.to18Lo
  hendLo22_pos : 0 < to22Lo (swEnvChoice i).endQ
  hend2Lo22_pos : 0 < mulLo22 (to22Lo (swEnvChoice i).endQ) (to22Lo (swEnvChoice i).endQ)
  hch_eq : swEnvChoice i = buildOneEnvChoice (swEnvParams i).1 (swEnvParams i).2.1 (swEnvParams i).2.2.1 (swEnvParams i).2.2.2
  hch_wid : (swEnvChoice i).width = (swEnvParams i).2.2.1
  hch_mode : (swEnvChoice i).zkMode = (swEnvParams i).2.2.2
  hgAlpha_bd : clampedGAlpha (swEnvParams i).1.val ≤ ((swEnvChoice i).gAlpha18 : ℝ) / (SW18 : ℝ)
  hhalfW_val : (swEnvChoice i).halfW.val = (swEnvParams i).2.2.1.val / 2
  hmultQ_val : (swEnvChoice i).multQ.val = 2 * (((swEnvParams i).1.val ^ 2 + ((swEnvParams i).2.2.1.val / 2) ^ 2) / (2 * (swEnvParams i).1.val))
  hs0m_bd : ((swEnvParams i).1.val ^ 2 + (swEnvParams i).2.1.val ^ 2) / (2 * (swEnvParams i).1.val) ≤ ((swEnvChoice i).short0Mul18 : ℝ) / (SW18 : ℝ)
  hE1 : (1 : ℝ) ≤ (swEnvChoice i).endQ.val
  hE10k : (swEnvChoice i).endQ.val ≤ 10000

lemma swChoice_props (i : ℕ) : SwChoiceProps i := by
  have hcp := swChoiceParamOk_all i
  unfold swChoiceParamOk at hcp
  simp only [Bool.and_eq_true, bleInt_eq, bltInt_eq, decide_eq_true_eq] at hcp
  rcases hcp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hal_p, hrad_nn⟩, hwid_p⟩, hal_gt⟩, hal_le⟩, hrad_hi⟩, hwid_hi⟩, hm_le2⟩,
    hend_ge1⟩, hend_le10k⟩, hend_p⟩, hmult_p⟩, hhalfW_p⟩, hendLo_pos⟩, hend2Lo_pos⟩, hendLo22_pos⟩, hend2Lo22_pos⟩, _⟩, _⟩
  set p := swEnvParams i
  set al := p.1; set rad := p.2.1; set wid := p.2.2.1; set m := p.2.2.2
  set ch := swEnvChoice i
  have hal_wf := RatQ.wf_of_isPos hal_p; have hrad_wf := RatQ.wf_of_isNonneg hrad_nn; have hwid_wf := RatQ.wf_of_isPos hwid_p
  have hal_12 : (1 / 2 : ℝ) < al.val := by
    have h := (RatQ.lt_iff (by unfold RatQ.WF; norm_num : (⟨1, 2⟩ : RatQ).WF) hal_wf).mp hal_gt
    unfold RatQ.val at h; norm_num at h; exact h
  have hal_610 : (6 / 10 : ℝ) ≤ al.val := by
    have h := (RatQ.le_iff (by unfold RatQ.WF; norm_num : (⟨6, 10⟩ : RatQ).WF) hal_wf).mp (swEnvParams_alpha_ge_6_10 i)
    unfold RatQ.val at h ⊢; norm_num at h; linarith
  have hal_52 : al.val ≤ 5 / 2 := by
    have h := (RatQ.le_iff hal_wf (by unfold RatQ.WF; norm_num : (⟨5, 2⟩ : RatQ).WF)).mp hal_le
    unfold RatQ.val at h; norm_num at h; exact h
  have hrad_val_nn := RatQ.isNonneg_val hrad_nn
  have hrad_val_hi : rad.val ≤ 100 := by
    have h := (RatQ.le_iff hrad_wf (by unfold RatQ.WF; norm_num : (⟨100, 1⟩ : RatQ).WF)).mp hrad_hi
    unfold RatQ.val at h; norm_num at h; exact h
  have hwid_pos := RatQ.isPos_val hwid_p
  have hwid_val_hi : wid.val ≤ 100 := by
    have h := (RatQ.le_iff hwid_wf (by unfold RatQ.WF; norm_num : (⟨100, 1⟩ : RatQ).WF)).mp hwid_hi
    unfold RatQ.val at h; norm_num at h; exact h
  have hch_eq : ch = buildOneEnvChoice al rad wid m := swEnvChoice_eq i
  have hch_wid : ch.width = wid := by rw [hch_eq]; exact buildOneEnvChoice_width al rad wid m
  have hch_gA : ch.gAlpha18 = clampedGAlphaHi18 al := by rw [hch_eq]; exact buildOneEnvChoice_gAlpha18 al rad wid m
  have hch_halfW : ch.halfW = wid.div (RatQ.ofNat 2) := by rw [hch_eq]; exact buildOneEnvChoice_halfW al rad wid m
  have hch_multQ : ch.multQ = (((al.mul al).add ((wid.div (RatQ.ofNat 2)).mul (wid.div (RatQ.ofNat 2)))).div
      (al.mul (RatQ.ofNat 2))).mul (RatQ.ofNat 2) := by rw [hch_eq]; exact buildOneEnvChoice_multQ al rad wid m
  have hch_s0m : ch.short0Mul18 = (((al.mul al).add (rad.mul rad)).div (al.mul (RatQ.ofNat 2))).to18Hi := by
    rw [hch_eq]; exact buildOneEnvChoice_short0Mul18 al rad wid m
  have hch_mode : ch.zkMode = m := by rw [hch_eq]; exact buildOneEnvChoice_zkMode al rad wid m
  have hgAlpha_bd : clampedGAlpha al.val ≤ (ch.gAlpha18 : ℝ) / (SW18 : ℝ) := by
    rw [hch_gA]; exact clampedGAlphaHi18_sound hal_wf hal_610 hal_52
  have hhalfW_val : ch.halfW.val = wid.val / 2 := by
    rw [hch_halfW]; simpa [RatQ.ofNat_val] using RatQ.div_val hwid_wf (RatQ.ofNat_wf 2) (by decide)
  have h2al_wf : (al.mul (RatQ.ofNat 2)).WF := RatQ.mul_wf _ _
  have h2al_val : (al.mul (RatQ.ofNat 2)).val = al.val * 2 := by
    simpa [RatQ.ofNat_val] using RatQ.mul_val hal_wf (RatQ.ofNat_wf 2)
  have h2al_ne : (al.mul (RatQ.ofNat 2)).num ≠ 0 := by
    have : (0 : ℝ) < (al.mul (RatQ.ofNat 2)).val := by linarith only [hal_12, h2al_val]
    intro h0; unfold RatQ.val at this; rw [h0] at this; simp at this
  have hmultQ_val : ch.multQ.val = 2 * ((al.val ^ 2 + (wid.val / 2) ^ 2) / (2 * al.val)) := by
    rw [hch_multQ, RatQ.mul_val (RatQ.div_wf _ _) (RatQ.ofNat_wf 2), RatQ.ofNat_val,
        RatQ.div_val (RatQ.add_wf _ _) h2al_wf h2al_ne,
        RatQ.add_val (RatQ.mul_wf _ _) (RatQ.mul_wf _ _),
        RatQ.mul_val hal_wf hal_wf, RatQ.mul_val (RatQ.div_wf _ _) (RatQ.div_wf _ _),
        RatQ.div_val hwid_wf (RatQ.ofNat_wf 2) (by decide), RatQ.ofNat_val, h2al_val]
    norm_num; ring
  have hs0m_bd : (al.val ^ 2 + rad.val ^ 2) / (2 * al.val) ≤ (ch.short0Mul18 : ℝ) / (SW18 : ℝ) := by
    rw [hch_s0m]
    have hv : (((al.mul al).add (rad.mul rad)).div (al.mul (RatQ.ofNat 2))).val =
        (al.val ^ 2 + rad.val ^ 2) / (2 * al.val) := by
      rw [RatQ.div_val (RatQ.add_wf _ _) h2al_wf h2al_ne,
          RatQ.add_val (RatQ.mul_wf _ _) (RatQ.mul_wf _ _),
          RatQ.mul_val hal_wf hal_wf, RatQ.mul_val hrad_wf hrad_wf, h2al_val]; ring
    rw [← hv]; exact RatQ.le_to18Hi (RatQ.div_wf _ _)
  have hend_wf := RatQ.wf_of_isPos hend_p
  have hE1 : (1 : ℝ) ≤ ch.endQ.val := by
    have h := (RatQ.le_iff (by unfold RatQ.WF; norm_num : (⟨1, 1⟩ : RatQ).WF) hend_wf).mp hend_ge1
    unfold RatQ.val at h; norm_num at h; exact h
  have hE10k : ch.endQ.val ≤ 10000 := by
    have h := (RatQ.le_iff hend_wf (by unfold RatQ.WF; norm_num : (⟨10000, 1⟩ : RatQ).WF)).mp hend_le10k
    unfold RatQ.val at h; norm_num at h; exact h
  exact ⟨hal_p, hrad_nn, hwid_p, hal_12, hal_52, hrad_val_nn, hrad_val_hi, hwid_pos, hwid_val_hi, hm_le2,
    hend_p, hmult_p, hhalfW_p, hendLo_pos, hend2Lo_pos, hendLo22_pos, hend2Lo22_pos, hch_eq, hch_wid, hch_mode,
    hgAlpha_bd, hhalfW_val, hmultQ_val, hs0m_bd, hE1, hE10k⟩

private theorem checkEnv18Core_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    (i : ℕ) (w : EnvWin) (e : SciHi × SciHi × SciHi)
    (hpp18 eHalfLo eTwoLo : ℤ)
    (hbd : envWinBounded w = true)
    (hhpp : higherPrimePowerFeeReal (w.2.1.sub w.2.2.2.1).val ≤ (hpp18 : ℝ) / (SW18 : ℝ))
    (heHalf : Real.exp (-(w.2.1.sub w.2.2.2.1).val / 2) ≤ (eHalfLo : ℝ) / (SW18 : ℝ))
    (heTwo : Real.exp (-2 * (w.2.1.sub w.2.2.2.1).val) ≤ (eTwoLo : ℝ) / (SW18 : ℝ))
    (heTwo_lt : eTwoLo < SW18)
    (hok :
      (let ch := swEnvChoice i
      let tc := swChoiceTail i
      let bCell := w.1; let a := w.2.1; let b := w.2.2.1; let wLo := w.2.2.2.1; let wHi := w.2.2.2.2
      let lo := a.sub wLo; let hi := b.add wHi
      let zero18 := windowIntegralFast18 a b wLo wHi
      let first18 := ((RatQ.ofNat 2).div a).to18Hi
      let invLo := (RatQ.ofNat 1).div lo; let invA := (RatQ.ofNat 1).div a
      let invB := (RatQ.ofNat 1).div b; let invHi := (RatQ.ofNat 1).div hi
      let jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
      let var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
      let var2 := (invA.mul invA).sub (invB.mul invB)
      let var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
      let secondQ := jumps.add ((var1.add var2).add var3)
      let second18 := secondQ.to18Hi
      let m1 := invA.to18Hi; let m2 := invB.to18Hi; let m3 := (invA.sub invB).to18Hi
      let v1 := ((RatQ.ofNat 2).div (wLo.mul lo)).to18Hi
      let v2 := ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).to18Hi
      let v3 := ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi
      let trivial18 := if bleInt SW18 eTwoLo then SW18 else mulHi18 zero18 (divHi18 eHalfLo (SW18 - eTwoLo))
      let harmHalf18 := ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2
      let omit18 := divHi18 eHalfLo lo.to18Lo
      let bOmit18 := mulHi18 bCell.to18Hi omit18
      let sumPair : ℤ × ℤ :=
        if ch.zkMode == 0 then
          let s0 := mulHi18 zero18 ch.short0Mul18
          foldFixedRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3
            ch.multQ.num (ch.multQ.den : ℤ) ch.fixedRows s0 0
        else if ch.zkMode == 1 then
          let s0 := mulHi18 zero18 ch.short0Mul18
          foldWideRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows s0 0
        else
          let hs := mapHeightsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows
          if !checkCumAbelOkFast ch.wideRows hs then (-1, -1)
          else foldCumAbelFast ch.wideRows hs 0 0
      if bltInt sumPair.1 0 then false
      else
        let ts18 := (tc.tsMulQ.mul secondQ).to18Hi
        let shT := divHi18 ts18 tc.endLo
        let lgT := mulHi18 ts18 (divHi18 (tc.logEnd + SW18) tc.endLo + divHi18 tc.oneHalf18 (2 * tc.end2Lo))
        let A18 := sumPair.1 + shT
        let B0_18 := sumPair.2 + lgT
        let cBase := mulHi18 ch.gAlpha18 A18 + B0_18 + trivial18 + harmHalf18 + bOmit18
        let s18 := A18 + omit18
        SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2 && SwSci18.le18SciHi (cBase + hpp18) e.1) = true) :
    ∃ c s f_c : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ 0 ≤ f_c ∧
      SciHi.MemUpper c e.1 ∧ SciHi.MemUpper s e.2.1 ∧ SciHi.MemUpper f_c e.2.2 ∧
      0 < w.2.2.2.1.toReal ∧ 0 < w.2.2.2.2.toReal ∧
      8 ≤ w.2.1.toReal - w.2.2.2.1.toReal ∧ w.2.1.toReal ≤ w.2.2.1.toReal ∧
      ∀ {N : ℕ}, 0 < N → Real.log (N : ℝ) ≤ w.1.toReal →
        ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ t : ℝ,
            ‖trapezoidPrimeSum w.2.1.toReal w.2.2.1.toReal w.2.2.2.1.toReal w.2.2.2.2.toReal N ψ t‖ ≤
              c + s * Real.log (f : ℝ) + f_c * Real.log (4 + |t|) := by
  -- Extract window bounds from `envWinBounded w = true`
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
  -- Window rational identities & `windowIntegralFast18`
  obtain ⟨hlo_p, hhi_p, h2a_eq, hsec_eq, hinvA_eq, hinvB_eq, hinvAB_eq, hv1_eq, hv2_eq, hv3_eq⟩ :=
    envWin_rat_identities ha_p hb_p hwLo_p hwHi_p hlo8
  have hwi := windowIntegralFast18_sound ha_p hb_p hwLo_p hwHi_p hlo_p hab hhi_lt200
  obtain ⟨hal_p, hrad_nn, hwid_p, hal_12, hal_52, hrad_val_nn, hrad_val_hi, hwid_pos, hwid_val_hi, hm_le2,
    hend_p, hmult_p, hhalfW_p, hendLo_pos, hend2Lo_pos, _, _, hch_eq, hch_wid, hch_mode, hgAlpha_bd,
    hhalfW_val, hmultQ_val, hs0m_bd, hE1, hE10k⟩ := swChoice_props i
  set p := swEnvParams i
  set al := p.1; set rad := p.2.1; set wid := p.2.2.1; set m := p.2.2.2
  have hrad_wf := RatQ.wf_of_isNonneg hrad_nn; have hwid_wf := RatQ.wf_of_isPos hwid_p
  have hend_wf := RatQ.wf_of_isPos hend_p
  have htc_eq : swChoiceTail i = mkChoiceTailCache (swEnvChoice i) := (swChoiceTail_eq i).symm
  -- Bind intermediate terms without zeta-inlining `hok`!
  set ch := swEnvChoice i
  set tc := swChoiceTail i
  set zero18 := windowIntegralFast18 a b wLo wHi
  set first18 := ((RatQ.ofNat 2).div a).to18Hi
  set invLo := (RatQ.ofNat 1).div lo; set invA := (RatQ.ofNat 1).div a
  set invB := (RatQ.ofNat 1).div b; set invHi := (RatQ.ofNat 1).div hi
  set jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
  set var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
  set var2 := (invA.mul invA).sub (invB.mul invB)
  set var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
  set secondQ := jumps.add ((var1.add var2).add var3)
  set second18 := secondQ.to18Hi
  set m1 := invA.to18Hi; set m2 := invB.to18Hi; set m3 := (invA.sub invB).to18Hi
  set v1 := ((RatQ.ofNat 2).div (wLo.mul lo)).to18Hi
  set v2 := ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).to18Hi
  set v3 := ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi
  -- Common `trivial`, `harmHalf`, `omit`, `bOmit`, `tailScale` bounds
  set trivialR := windowIntegral a.val b.val wLo.val wHi.val *
    (Real.exp (-lo.val / 2) / (1 - Real.exp (-2 * lo.val)))
  have htriv_nn : 0 ≤ trivialR := by
    have he1 : Real.exp (-2 * lo.val) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    exact mul_nonneg (hwi_nn)
      (div_nonneg (Real.exp_pos _).le (by linarith))
  have htriv_bd : trivialR ≤ ((if bleInt SW18 eTwoLo then SW18 else mulHi18 zero18 (divHi18 eHalfLo (SW18 - eTwoLo)) : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hnot : ¬ (SW18 ≤ eTwoLo) := not_le.mpr heTwo_lt
    simp only [bleInt_eq, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
    have hden_pos : 0 < SW18 - eTwoLo := sub_pos.mpr heTwo_lt
    have hden_le : ((SW18 - eTwoLo : ℤ) : ℝ) / (SW18 : ℝ) ≤ 1 - Real.exp (-2 * lo.val) := by
      rw [Int.cast_sub, sub_div, div_self SW18_real_pos.ne']; linarith
    have hdiv := divHi18_sound (Real.exp_pos _).le hden_pos heHalf hden_le
    exact mulHi18_sound (hwi_nn)
      (div_nonneg (Real.exp_pos _).le (by
        have : Real.exp (-2 * lo.val) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
        linarith)) hwi.2 hdiv
  -- Harmonic prime-square sum `(1/2) * sumInvPrimesIcc (lo/2) (hi/2)`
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
  have hharmHalf : (1 / 2 : ℝ) * sumInvPrimesIcc (lo.val / 2) (hi.val / 2) ≤
      (ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2 : ℝ) / (SW18 : ℝ) := by
    have hcd := le_ceilDiv_real (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) (by norm_num : (0 : ℤ) < 2)
    push_cast at hcd
    calc (1 / 2 : ℝ) * sumInvPrimesIcc (lo.val / 2) (hi.val / 2)
        ≤ (1 / 2 : ℝ) * ((harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2)) : ℝ) / (SW18 : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm (by norm_num)
      _ = ((harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2)) : ℝ) / 2) / (SW18 : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hcd SW18_real_pos.le
  -- `omit` and `bOmit`
  have hloLo_pos : 0 < lo.to18Lo := by
    unfold RatQ.to18Lo
    simp only [beq_false_of_ne hlo_wf.ne', Bool.false_eq_true, ↓reduceIte]
    have hd_pos : (0 : ℤ) < (lo.den : ℤ) := Int.natCast_pos.mpr hlo_wf
    have hmul : SW18 * (lo.den : ℤ) ≤ lo.num * SW18 := by
      have hdR : (0 : ℝ) < (lo.den : ℝ) := Nat.cast_pos.mpr hlo_wf
      have h1 : (lo.den : ℝ) ≤ (lo.num : ℝ) := by
        unfold RatQ.val at hlo8; have := (le_div_iff₀ hdR).mp hlo8; linarith
      have hR : (SW18 : ℝ) * (lo.den : ℝ) ≤ (lo.num : ℝ) * (SW18 : ℝ) := by nlinarith only [h1, SW18_real_pos]
      exact_mod_cast hR
    have := Int.le_ediv_of_mul_le hd_pos hmul
    exact lt_of_lt_of_le SW18_pos this
  set omitR := Real.exp (-lo.val / 2) / lo.val
  have homit_nn : 0 ≤ omitR := div_nonneg (Real.exp_pos _).le (by linarith)
  have homit_bd : omitR ≤ (divHi18 eHalfLo lo.to18Lo : ℝ) / (SW18 : ℝ) :=
    divHi18_sound (Real.exp_pos _).le hloLo_pos heHalf (RatQ.to18Lo_le hlo_wf)
  have hbOmit_bd : bCell.val * omitR ≤ (mulHi18 bCell.to18Hi (divHi18 eHalfLo lo.to18Lo) : ℝ) / (SW18 : ℝ) :=
    mulHi18_sound hbCell_pos.le homit_nn (RatQ.le_to18Hi hbCell_wf) homit_bd
  -- Tail terms (`ts18`, `shT`, `lgT`, `gAlpha`)
  set E := ch.endQ.val
  have hs0_fac_nn : 0 ≤ (al.val ^ 2 + rad.val ^ 2) / (2 * al.val) := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith only [hal_12])
  set secondR := secondQ.val
  have hsec_nn : 0 ≤ secondR := by rw [hsec_eq]; exact envWin_second_nonneg hwLo_pos hwHi_pos hlo_pos hab
  set factorR := (al.val ^ 2 + (wid.val / 2) ^ 2) / (2 * al.val)
  set tailScaleR := (2 * factorR / wid.val) * secondR
  have hts_nn : 0 ≤ tailScaleR := mul_nonneg (div_nonneg (by positivity) hwid_pos.le) hsec_nn
  have htc_tsMulQ : tc.tsMulQ = ch.multQ.div ch.width := by rw [htc_eq]; rfl
  have htc_endLo : tc.endLo = ch.endQ.to18Lo := by rw [htc_eq]; rfl
  have htc_end2Lo : tc.end2Lo = mulLo18 ch.endQ.to18Lo ch.endQ.to18Lo := by rw [htc_eq]; rfl
  have htc_logEnd : tc.logEnd = logRatHi18 ch.endQ (RatQ.ofNat 1) := by rw [htc_eq]; rfl
  have htc_oneHalf18 : tc.oneHalf18 = ((RatQ.ofNat 1).add ch.halfW).to18Hi := by rw [htc_eq]; rfl
  have hts18_bd : tailScaleR ≤ ((tc.tsMulQ.mul secondQ).to18Hi : ℝ) / (SW18 : ℝ) := by
    have hts_eq : (tc.tsMulQ.mul secondQ).val = tailScaleR := by
      rw [htc_tsMulQ, RatQ.mul_val (RatQ.div_wf _ _) (RatQ.add_wf _ _),
          RatQ.div_val (RatQ.wf_of_isPos hmult_p) (by rw [hch_wid]; exact hwid_wf)
            (by rw [hch_wid]; exact (RatQ.num_pos_of_isPos hwid_p).ne'),
          hch_wid, hmultQ_val]
    rw [← hts_eq]; exact RatQ.le_to18Hi (RatQ.mul_wf _ _)
  have hshT_bd : tailScaleR / E ≤ (divHi18 (tc.tsMulQ.mul secondQ).to18Hi tc.endLo : ℝ) / (SW18 : ℝ) := by
    rw [htc_endLo]
    exact divHi18_sound hts_nn hendLo_pos hts18_bd (RatQ.to18Lo_le hend_wf)
  have hlgT_bd : tailScaleR * ((Real.log E + 1) / E + (1 + wid.val / 2) / (2 * E ^ 2)) ≤
      (mulHi18 (tc.tsMulQ.mul secondQ).to18Hi
        (divHi18 (tc.logEnd + SW18) tc.endLo + divHi18 tc.oneHalf18 (2 * tc.end2Lo)) : ℝ) / (SW18 : ℝ) := by
    rw [htc_logEnd, htc_endLo, htc_oneHalf18, htc_end2Lo]
    have hlogE : Real.log E ≤ (logRatHi18 ch.endQ (RatQ.ofNat 1) : ℝ) / (SW18 : ℝ) := by
      have hlt : E < (RatQ.ofNat 1).val * ((2 ^ 200 : ℕ) : ℝ) := by
        rw [RatQ.ofNat_val, Nat.cast_one, one_mul]
        have : (10000 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by norm_num
        linarith
      simpa [RatQ.ofNat_val] using logRatHi18_sound hend_p (by decide : (RatQ.ofNat 1).isPos = true)
        (by rw [RatQ.ofNat_val]; simpa using hE1) hlt
    have ht1 : (Real.log E + 1) / E ≤
        (divHi18 (logRatHi18 ch.endQ (RatQ.ofNat 1) + SW18) ch.endQ.to18Lo : ℝ) / (SW18 : ℝ) :=
      divHi18_sound (add_nonneg (Real.log_nonneg hE1) zero_le_one) hendLo_pos
        (by rw [Int.cast_add, add_div, div_self SW18_real_pos.ne']; linarith) (RatQ.to18Lo_le hend_wf)
    have h1hw : 1 + wid.val / 2 ≤ (((RatQ.ofNat 1).add ch.halfW).to18Hi : ℝ) / (SW18 : ℝ) := by
      have hv : ((RatQ.ofNat 1).add ch.halfW).val = 1 + wid.val / 2 := by
        rw [RatQ.add_val (RatQ.ofNat_wf 1) (RatQ.wf_of_isPos hhalfW_p), RatQ.ofNat_val, hhalfW_val]; norm_num
      rw [← hv]; exact RatQ.le_to18Hi (RatQ.add_wf _ _)
    have h2e2 : ((2 * mulLo18 ch.endQ.to18Lo ch.endQ.to18Lo : ℤ) : ℝ) / (SW18 : ℝ) ≤ 2 * E ^ 2 := by
      have h1 : (mulLo18 ch.endQ.to18Lo ch.endQ.to18Lo : ℝ) / (SW18 : ℝ) ≤ E ^ 2 := by
        rw [sq]; exact mulLo18_sound hendLo_pos.le hendLo_pos.le (RatQ.to18Lo_le hend_wf) (RatQ.to18Lo_le hend_wf)
      push_cast; rw [mul_div_assoc]; linarith
    have ht2 : (1 + wid.val / 2) / (2 * E ^ 2) ≤
        (divHi18 ((RatQ.ofNat 1).add ch.halfW).to18Hi (2 * mulLo18 ch.endQ.to18Lo ch.endQ.to18Lo) : ℝ) / (SW18 : ℝ) :=
      divHi18_sound (by linarith only [hwid_pos]) (mul_pos two_pos hend2Lo_pos) h1hw h2e2
    have hfac_nn : 0 ≤ (Real.log E + 1) / E + (1 + wid.val / 2) / (2 * E ^ 2) :=
      add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg hE1) zero_le_one) (by linarith)) (by positivity)
    exact mulHi18_sound hts_nn hfac_nn hts18_bd ((add_le_add ht1 ht2).trans_eq (by rw [← add_div, ← Int.cast_add]))
  -- Helper to close final existential from `(A, B₀)` with `0 ≤ A`, `0 ≤ B₀`, `A ≤ A18/SW18`, `B₀ ≤ B0_18/SW18`
  set sumPair : ℤ × ℤ :=
    if ch.zkMode == 0 then
      let s0 := mulHi18 zero18 ch.short0Mul18
      foldFixedRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3
        ch.multQ.num (ch.multQ.den : ℤ) ch.fixedRows s0 0
    else if ch.zkMode == 1 then
      let s0 := mulHi18 zero18 ch.short0Mul18
      foldWideRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows s0 0
    else
      let hs := mapHeightsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows
      if !checkCumAbelOkFast ch.wideRows hs then (-1, -1)
      else foldCumAbelFast ch.wideRows hs 0 0
  set ts18 := (tc.tsMulQ.mul secondQ).to18Hi
  set shT := divHi18 ts18 tc.endLo
  set lgT := mulHi18 ts18 (divHi18 (tc.logEnd + SW18) tc.endLo + divHi18 tc.oneHalf18 (2 * tc.end2Lo))
  set A18 := sumPair.1 + shT
  set B0_18 := sumPair.2 + lgT
  set trivial18 := if bleInt SW18 eTwoLo then SW18 else mulHi18 zero18 (divHi18 eHalfLo (SW18 - eTwoLo))
  set harmHalf18 := ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2
  set omit18 := divHi18 eHalfLo lo.to18Lo
  set bOmit18 := mulHi18 bCell.to18Hi omit18
  set cBase := mulHi18 ch.gAlpha18 A18 + B0_18 + trivial18 + harmHalf18 + bOmit18
  set s18 := A18 + omit18
  have hok' : (if bltInt sumPair.1 0 = true then false
      else SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2 && SwSci18.le18SciHi (cBase + hpp18) e.1) = true := hok
  clear hok
  have hsp_nn : ¬ (sumPair.1 < 0) := by
    intro hlt
    have hbt : bltInt sumPair.1 0 = true := by rw [bltInt_eq]; exact decide_eq_true hlt
    simp only [hbt, ↓reduceIte, Bool.false_eq_true] at hok'
  simp only [bltInt_eq, decide_eq_false hsp_nn, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok'
  obtain ⟨⟨hs_le, hA_le⟩, hc_le⟩ := hok' 
  have hfinish : ∀ (A B₀ : ℝ), 0 ≤ A → 0 ≤ B₀ →
      A ≤ (A18 : ℝ) / (SW18 : ℝ) → B₀ ≤ (B0_18 : ℝ) / (SW18 : ℝ) →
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
    have hgA_mul : clampedGAlpha al.val * A ≤ (mulHi18 ch.gAlpha18 A18 : ℝ) / (SW18 : ℝ) :=
      mulHi18_sound (clampedGAlpha_nonneg al.val) hA0 hgAlpha_bd hA_bd
    have hcR_le : cR ≤ ((cBase + hpp18 : ℤ) : ℝ) / (SW18 : ℝ) := by
      dsimp [cR, powersR, cBase]; push_cast; simp only [add_div]; linarith
    have hsR_le : sR ≤ (s18 : ℝ) / (SW18 : ℝ) := by
      dsimp [sR, s18]; rw [Int.cast_add, add_div]; linarith
    exact ⟨cR, sR, A, hcR_nn, hsR_nn, hA0,
      SwSci18.le18SciHi_sound hcR_le hc_le,
      SwSci18.le18SciHi_sound hsR_le hs_le,
      SwSci18.le18SciHi_sound hA_bd hA_le,
      hwLo_pos, hwHi_pos, hlo8', hab,
      fun {N} hN hNB {f} _ ψ hprim hψ t => by
        simpa only [cR, sR, powersR, trivialR, omitR, hlo_val, hhi_val] using hmain hN hNB ψ hprim hψ t⟩
  -- Common `trapEnvFast18_sound` hypotheses
  have h0_env := hwi.2
  have h1_env : 2 / a.val ≤ (first18 : ℝ) / (SW18 : ℝ) := by rw [← h2a_eq]; exact RatQ.le_to18Hi (RatQ.div_wf _ _)
  have h2_env : ((1 / (a.val - wLo.val) + 1 / a.val) / wLo.val + (1 / b.val + 1 / (b.val + wHi.val)) / wHi.val) +
        ((a.val - wLo.val) * (1 / (a.val - wLo.val) ^ 2 - 1 / a.val ^ 2) / wLo.val + (1 / a.val ^ 2 - 1 / b.val ^ 2) +
          (b.val + wHi.val) * (1 / b.val ^ 2 - 1 / (b.val + wHi.val) ^ 2) / wHi.val) ≤ (second18 : ℝ) / (SW18 : ℝ) := by
    rw [← hsec_eq]; exact RatQ.le_to18Hi (RatQ.add_wf _ _)
  have hm1_env : 1 / a.val ≤ (m1 : ℝ) / (SW18 : ℝ) := by rw [← hinvA_eq]; exact RatQ.le_to18Hi (RatQ.div_wf _ _)
  have hm2_env : 1 / b.val ≤ (m2 : ℝ) / (SW18 : ℝ) := by rw [← hinvB_eq]; exact RatQ.le_to18Hi (RatQ.div_wf _ _)
  have hm3_env : 1 / a.val - 1 / b.val ≤ (m3 : ℝ) / (SW18 : ℝ) := by rw [← hinvAB_eq]; exact RatQ.le_to18Hi (RatQ.sub_wf _ _)
  have hv1_env : 2 / (wLo.val * (a.val - wLo.val)) ≤ (v1 : ℝ) / (SW18 : ℝ) := by rw [← hv1_eq]; exact RatQ.le_to18Hi (RatQ.div_wf _ _)
  have hv2_env : 2 * (b.val + wHi.val) / (wHi.val * b.val ^ 2) ≤ (v2 : ℝ) / (SW18 : ℝ) := by rw [← hv2_eq]; exact RatQ.le_to18Hi (RatQ.mul_wf _ _)
  have hv3_env : 2 / a.val ^ 2 ≤ (v3 : ℝ) / (SW18 : ℝ) := by rw [← hv3_eq]; exact RatQ.le_to18Hi (RatQ.mul_wf _ _)
  -- Dispatch on `ch.zkMode` (`0`, `1`, `2`)
  by_cases hm0 : ch.zkMode = 0
  · -- `zkMode = 0`: 512 uniform fixed-width bins
    have hsp_eq : sumPair = foldFixedRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3
        ch.multQ.num (ch.multQ.den : ℤ) ch.fixedRows (mulHi18 zero18 ch.short0Mul18) 0 := by
      dsimp [sumPair]; simp [hm0]
    have hm_zero : m = 0 := by rw [← hch_mode]; exact hm0
    have hfr_eq : ch.fixedRows = (List.range 512).map fun n =>
        let tn := rad.add (wid.mul (RatQ.ofNat n))
        let sh := logRatHi18 ((RatQ.ofNat 1).add ((tn.add (wid.div (RatQ.ofNat 2))).div (RatQ.ofNat 4))) (RatQ.ofNat 1)
        (tn.num.toNat, tn.den, sh) := by
      rw [hch_eq, hm_zero]; exact buildOneEnvChoice_fixedRows al rad wid
    have hend_eq : E = rad.val + wid.val * 511 := by
      have he : ch.endQ = rad.add (wid.mul (RatQ.ofNat 511)) := by
        rw [hch_eq, hm_zero]; exact buildOneEnvChoice_endQ_zero al rad wid
      dsimp [E]; rw [he, RatQ.add_val hrad_wf (RatQ.mul_wf _ _),
        RatQ.mul_val hwid_wf (RatQ.ofNat_wf 511), RatQ.ofNat_val]; norm_num
    obtain ⟨bins, hlen, hbins_valid, hbins_cover0, hcor, hb4_nn⟩ :=
      fixedN_bins_sound 512 le_rfl hal_p hrad_nn hrad_val_hi hwid_p hwid_val_hi hmultQ_val
    rw [← hfr_eq] at hlen hcor
    have hbins_cover : ∀ ξ : ℝ, rad.val < ξ → ξ < E + wid.val → ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1 :=
      fun ξ h1 h2 => hbins_cover0 ξ h1 (by push_cast; linarith [hend_eq])
    have hfold := foldFixedRowsFast_sound hwLo_pos hwHi_pos hlo_pos hab
      h0_env h1_env h2_env hm1_env hm2_env hm3_env hv1_env hv2_env hv3_env hmult_p
      ch.fixedRows bins (mulHi18 zero18 ch.short0Mul18) 0 hlen hcor
    rw [← hsp_eq] at hfold
    have hs0_bd : windowIntegral a.val b.val wLo.val wHi.val *
        ((al.val ^ 2 + rad.val ^ 2) / (2 * al.val)) ≤ (mulHi18 zero18 ch.short0Mul18 : ℝ) / (SW18 : ℝ) :=
      mulHi18_sound (hwi_nn)
        hs0_fac_nn hwi.2 hs0m_bd
    obtain ⟨A, B₀, hA_nn, hB0_nn, hA_bd, hB0_bd, hmain⟩ :=
      env_binPartition_AB hGRH hwLo_pos hwHi_pos hlo8' hab hal_12 hal_52 hrad_val_nn hE1 hwid_pos
        hsec_eq hsec_nn bins hbins_valid hbins_cover hb4_nn hs0_bd hfold hshT_bd hlgT_bd
    exact hfinish A B₀ hA_nn hB0_nn hA_bd hB0_bd hmain
  · by_cases hm1 : ch.zkMode = 1
    · -- `zkMode = 1`: adaptive wide bins
      have hsp_eq : sumPair = foldWideRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3
          ch.wideRows (mulHi18 zero18 ch.short0Mul18) 0 := by
        dsimp [sumPair]; simp [hm1]
      have hwb := buildWideBins_wide_sound hrad_nn hrad_val_hi hwid_p hwid_val_hi hal_p hal_52
      have hm_ne0 : m ≠ 0 := by rw [← hch_mode]; exact hm0
      have hm_ne2 : (m == 2) = false := beq_false_of_ne (by rw [← hch_mode, hm1]; decide)
      have hwr_eq : ch.wideRows = (buildWideBins rad wid al false).1 := by
        rw [hch_eq, buildOneEnvChoice_wideRows al rad wid hm_ne0, hm_ne2]
      have hendQ_eq : ch.endQ = (buildWideBins rad wid al false).2 := by
        rw [hch_eq, buildOneEnvChoice_endQ_wide al rad wid hm_ne0, hm_ne2]
      generalize buildWideBins rad wid al false = wb at hwb hwr_eq hendQ_eq
      obtain ⟨_, bins, hlen, hbins_valid, hbins_cover, hcor⟩ := hwb
      rw [← hwr_eq] at hlen hcor
      rw [← hendQ_eq] at hbins_cover
      have hfold := foldWideRowsFast_sound hwLo_pos hwHi_pos hlo_pos hab
        h0_env h1_env h2_env hm1_env hm2_env hm3_env hv1_env hv2_env hv3_env
        ch.wideRows bins (mulHi18 zero18 ch.short0Mul18) 0 hlen hcor
      rw [← hsp_eq] at hfold
      have hs0_bd : windowIntegral a.val b.val wLo.val wHi.val *
          ((al.val ^ 2 + rad.val ^ 2) / (2 * al.val)) ≤ (mulHi18 zero18 ch.short0Mul18 : ℝ) / (SW18 : ℝ) :=
        mulHi18_sound (hwi_nn)
          hs0_fac_nn hwi.2 hs0m_bd
      have hb4_nn : ∀ b4 ∈ bins, 0 ≤ 2 * b4.2.2.1 ∧ 0 ≤ b4.2.2.2 := by
        intro b4 hb4
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb4
        obtain ⟨_, _, hc_pos, hc_eq, hsh_nn, hsh_eq⟩ := hcor j (hlen ▸ hj) hj
        exact ⟨by rw [← hc_eq]; exact (RatQ.isPos_val hc_pos).le,
               by rw [hsh_eq]; exact div_nonneg (by exact_mod_cast hsh_nn) SW18_real_pos.le⟩
      obtain ⟨A, B₀, hA_nn, hB0_nn, hA_bd, hB0_bd, hmain⟩ :=
        env_binPartition_AB hGRH hwLo_pos hwHi_pos hlo8' hab hal_12 hal_52 hrad_val_nn hE1 hwid_pos
          hsec_eq hsec_nn bins hbins_valid hbins_cover hb4_nn hs0_bd hfold hshT_bd hlgT_bd
      exact hfinish A B₀ hA_nn hB0_nn hA_bd hB0_bd hmain
    · -- `zkMode = 2`: cumulative Abel bins
      have hm2_eq : m = 2 := by
        have hm_le : m ≤ 2 := Nat.le_of_ble_eq_true hm_le2
        rw [hch_mode] at hm0 hm1; clear * - hm_le hm0 hm1; lia
      set hs := mapHeightsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows
      have hcum_ok : checkCumAbelOkFast ch.wideRows hs = true := by
        by_contra hne
        have hfalse : checkCumAbelOkFast ch.wideRows hs = false := Bool.eq_false_iff.mpr hne
        have : sumPair.1 = -1 := by dsimp [sumPair]; simp [hm0, hm1, hs, hfalse]
        exact hsp_nn (by rw [this]; decide)
      have hsp_eq : sumPair = foldCumAbelFast ch.wideRows hs 0 0 := by
        dsimp [sumPair]; simp [hm0, hm1, hs, hcum_ok]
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
        SW18_pos (scaleSh := 1) one_pos (by ring) (Or.inl rfl)
        ch.wideRows hs edges hn1 hed_len hcum_ok (fun j hj hj' hje => by
          have hge := mapHeightsFast_getElem zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows j hj
          obtain ⟨hq_pos, hxi_eq, _, _, _⟩ := hed_cor j hj hje (hed_len ▸ Nat.succ_lt_succ hj)
          have htr := trapEnvFast18_sound hwLo_pos hwHi_pos hlo_pos hab
            h0_env h1_env h2_env hm1_env hm2_env hm3_env hv1_env hv2_env hv3_env (p := (ch.wideRows[j]'hj).1) hq_pos
          rw [← hxi_eq]
          have hhs_eq : hs[j]'hj' = trapEnvFast18 zero18 first18 second18 m1 m2 m3 v1 v2 v3
              (ch.wideRows[j]'hj).1 (ch.wideRows[j]'hj).2.1 := hge
          rw [hhs_eq]; exact htr.2)
      simp only [beq_self_eq_true, ↓reduceIte] at hcum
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
          (fun j => (hed_cor j.val j.isLt (hed_len ▸ Nat.lt_succ_of_lt j.isLt) (hed_len ▸ Nat.succ_lt_succ j.isLt)).2.2.2.2) hcum hshT_bd hlgT_bd
      exact hfinish A B₀ hA_nn hB0_nn hA_bd hB0_bd hmain

lemma bool_if_false_eq_true {c b : Bool}
    (h : (if c = true then false else b) = true) : c = false ∧ b = true := by
  cases c <;> simp_all

/-- Soundness of `checkEnvFast4` (`hppPolyTab` degree-6 Taylor path). -/
theorem checkEnvFast4_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {i : ℕ} {w : EnvWin} {e : SciHi × SciHi × SciHi}
    (hbd : envWinBounded w = true) (hok : checkEnvFast4 i w e = true) :
    ∃ c s f_c : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ 0 ≤ f_c ∧
      SciHi.MemUpper c e.1 ∧ SciHi.MemUpper s e.2.1 ∧ SciHi.MemUpper f_c e.2.2 ∧
      0 < w.2.2.2.1.toReal ∧ 0 < w.2.2.2.2.toReal ∧
      8 ≤ w.2.1.toReal - w.2.2.2.1.toReal ∧ w.2.1.toReal ≤ w.2.2.1.toReal ∧
      ∀ {N : ℕ}, 0 < N → Real.log (N : ℝ) ≤ w.1.toReal →
        ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ t : ℝ,
            ‖trapezoidPrimeSum w.2.1.toReal w.2.2.1.toReal w.2.2.2.1.toReal w.2.2.2.2.toReal N ψ t‖ ≤
              c + s * Real.log (f : ℝ) + f_c * Real.log (4 + |t|) := by
  unfold checkEnvFast4 at hok
  set lo := w.2.1.sub w.2.2.2.1
  set gIdx := hppGridIdx lo
  have h1 := bool_if_false_eq_true hok
  have hguard : (!w.2.2.2.1.isPos || !w.2.2.2.2.isPos || !w.1.isPos ||
      !RatQ.le (hppGridRat gIdx) lo || !RatQ.le ⟨8, 1⟩ (hppGridRat gIdx) || !RatQ.le w.2.1 w.2.2.1) = false := h1.1
  have hbody := h1.2
  clear hok h1
  have hgle_b : RatQ.le (hppGridRat gIdx) lo = true := by
    by_contra h
    have hf : RatQ.le (hppGridRat gIdx) lo = false := Bool.eq_false_iff.mpr h
    simp [hf] at hguard
  have hg_lt : gIdx < 206 := hppGridIdx_lt_206 lo
  have hlo_wf : lo.WF := RatQ.sub_wf w.2.1 w.2.2.2.1
  have hgle : (hppGridRat gIdx).val ≤ lo.val :=
    (RatQ.le_iff (by unfold hppGridRat RatQ.WF; split_ifs <;> norm_num) hlo_wf).mp hgle_b
  have heval := evalHppPoly_sound hg_lt hlo_wf hgle
  generalize hres : evalHppPoly gIdx (hppPolyTab.get gIdx) lo = triple at heval hbody
  rcases triple with ⟨hpp18, eHalfLo, eTwoLo⟩
  exact checkEnv18Core_sound hGRH i w e hpp18 eHalfLo eTwoLo hbd
    heval.1 heval.2.1 heval.2.2.1 heval.2.2.2 hbody

/-- Soundness of `checkEnvFast3` (exact `SW18` fee-grid + direct `higherPrimePowerFeeHi18` path). -/
theorem checkEnvFast3_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {i : ℕ} {w : EnvWin} {e : SciHi × SciHi × SciHi}
    (hbd : envWinBounded w = true)
    (heTwo_lt : bltInt (expNegHi18 (2 * (w.2.1.sub w.2.2.2.1).num.toNat) (w.2.1.sub w.2.2.2.1).den) SW18 = true)
    (hok : checkEnvFast3 i w e = true) :
    ∃ c s f_c : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ 0 ≤ f_c ∧
      SciHi.MemUpper c e.1 ∧ SciHi.MemUpper s e.2.1 ∧ SciHi.MemUpper f_c e.2.2 ∧
      0 < w.2.2.2.1.toReal ∧ 0 < w.2.2.2.2.toReal ∧
      8 ≤ w.2.1.toReal - w.2.2.2.1.toReal ∧ w.2.1.toReal ≤ w.2.2.1.toReal ∧
      ∀ {N : ℕ}, 0 < N → Real.log (N : ℝ) ≤ w.1.toReal →
        ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ t : ℝ,
            ‖trapezoidPrimeSum w.2.1.toReal w.2.2.1.toReal w.2.2.2.1.toReal w.2.2.2.2.toReal N ψ t‖ ≤
              c + s * Real.log (f : ℝ) + f_c * Real.log (4 + |t|) := by
  have hlo_wf : (w.2.1.sub w.2.2.2.1).WF := RatQ.sub_wf _ _
  have hlo8_b : RatQ.le ⟨8, 1⟩ (w.2.1.sub w.2.2.2.1) = true := by
    unfold envWinBounded at hbd; simp only [Bool.and_eq_true] at hbd; exact hbd.1.1.1.1.1.1.2
  have hlo8 : (8 : ℝ) ≤ (w.2.1.sub w.2.2.2.1).val := by
    have h := (RatQ.le_iff (by unfold RatQ.WF; norm_num : (⟨8, 1⟩ : RatQ).WF) hlo_wf).mp hlo8_b
    unfold RatQ.val at h; norm_num at h; exact h
  have hlo_num_nn : 0 ≤ (w.2.1.sub w.2.2.2.1).num := by
    unfold RatQ.val at hlo8
    have hd : (0 : ℝ) < ((w.2.1.sub w.2.2.2.1).den : ℝ) := Nat.cast_pos.mpr hlo_wf
    exact_mod_cast (show (0 : ℝ) ≤ ((w.2.1.sub w.2.2.2.1).num : ℝ) by nlinarith only [hlo8, hd, div_mul_cancel₀ ((w.2.1.sub w.2.2.2.1).num : ℝ) hd.ne'])
  have hlo_nn : (w.2.1.sub w.2.2.2.1).isNonneg = true := (RatQ.isNonneg_iff).mpr ⟨hlo_num_nn, hlo_wf⟩
  have heHalf : Real.exp (-(w.2.1.sub w.2.2.2.1).val / 2) ≤
      (expNegHi18 (w.2.1.sub w.2.2.2.1).num.toNat (2 * (w.2.1.sub w.2.2.2.1).den) : ℝ) / (SW18 : ℝ) := by
    have h := expNegHi18_sound (w.2.1.sub w.2.2.2.1).num.toNat (Nat.mul_pos two_pos hlo_wf)
    have harg : -(((w.2.1.sub w.2.2.2.1).num.toNat : ℝ) / ((2 * (w.2.1.sub w.2.2.2.1).den : ℕ) : ℝ)) =
        -(w.2.1.sub w.2.2.2.1).val / 2 := by
      push_cast; rw [← RatQ.toNat_num_div_den hlo_num_nn]; ring
    rwa [harg] at h
  have heTwo : Real.exp (-2 * (w.2.1.sub w.2.2.2.1).val) ≤
      (expNegHi18 (2 * (w.2.1.sub w.2.2.2.1).num.toNat) (w.2.1.sub w.2.2.2.1).den : ℝ) / (SW18 : ℝ) := by
    have h := expNegHi18_sound (2 * (w.2.1.sub w.2.2.2.1).num.toNat) hlo_wf
    have harg : -(((2 * (w.2.1.sub w.2.2.2.1).num.toNat : ℕ) : ℝ) / ((w.2.1.sub w.2.2.2.1).den : ℝ)) =
        -2 * (w.2.1.sub w.2.2.2.1).val := by
      push_cast; rw [← RatQ.toNat_num_div_den hlo_num_nn]; ring
    rwa [harg] at h
  have heTwo_lt' := of_decide_eq_true ((bltInt_eq _ _).symm.trans heTwo_lt)
  unfold checkEnvFast3 at hok
  set ch := swEnvChoice i
  set tc := swChoiceTail i
  set bCell := w.1; set a := w.2.1; set b := w.2.2.1; set wLo := w.2.2.2.1; set wHi := w.2.2.2.2
  set lo := a.sub wLo; set hi := b.add wHi
  set fIdx := feeIdxOfFixed lo
  have h1 := bool_if_false_eq_true hok
  have hguard : (!wLo.isPos || !wHi.isPos || !bCell.isPos ||
      !RatQ.le (feeGridRat fIdx) lo || !RatQ.le ⟨8, 1⟩ (feeGridRat fIdx) || !RatQ.le a b) = false := h1.1
  have hbody := h1.2
  clear hok h1
  have hf_le_b : RatQ.le (feeGridRat fIdx) lo = true := by
    by_contra h
    have hf : RatQ.le (feeGridRat fIdx) lo = false := Bool.eq_false_iff.mpr h
    simp [hf] at hguard
  have hf8_b : RatQ.le ⟨8, 1⟩ (feeGridRat fIdx) = true := by
    by_contra h
    have hf : RatQ.le ⟨8, 1⟩ (feeGridRat fIdx) = false := Bool.eq_false_iff.mpr h
    simp [hf] at hguard
  set zero18 := windowIntegralFast18 a b wLo wHi
  set first18 := ((RatQ.ofNat 2).div a).to18Hi
  set invLo := (RatQ.ofNat 1).div lo; set invA := (RatQ.ofNat 1).div a
  set invB := (RatQ.ofNat 1).div b; set invHi := (RatQ.ofNat 1).div hi
  set jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
  set var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
  set var2 := (invA.mul invA).sub (invB.mul invB)
  set var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
  set secondQ := jumps.add ((var1.add var2).add var3)
  set second18 := secondQ.to18Hi
  set m1 := invA.to18Hi; set m2 := invB.to18Hi; set m3 := (invA.sub invB).to18Hi
  set v1 := ((RatQ.ofNat 2).div (wLo.mul lo)).to18Hi
  set v2 := ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).to18Hi
  set v3 := ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi
  set eHalfLo := expNegHi18 lo.num.toNat (2 * lo.den)
  set eTwoLo := expNegHi18 (2 * lo.num.toNat) lo.den
  set trivial18 := if bleInt SW18 eTwoLo then SW18 else mulHi18 zero18 (divHi18 eHalfLo (SW18 - eTwoLo))
  set harmHalf18 := ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2
  set omit18 := divHi18 eHalfLo lo.to18Lo
  set bOmit18 := mulHi18 bCell.to18Hi omit18
  set sumPair : ℤ × ℤ :=
    if ch.zkMode == 0 then
      let s0 := mulHi18 zero18 ch.short0Mul18
      foldFixedRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3
        ch.multQ.num (ch.multQ.den : ℤ) ch.fixedRows s0 0
    else if ch.zkMode == 1 then
      let s0 := mulHi18 zero18 ch.short0Mul18
      foldWideRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows s0 0
    else
      let hs := mapHeightsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows
      if !checkCumAbelOkFast ch.wideRows hs then (-1, -1)
      else foldCumAbelFast ch.wideRows hs 0 0
  set ts18 := (tc.tsMulQ.mul secondQ).to18Hi
  set shT := divHi18 ts18 tc.endLo
  set lgT := mulHi18 ts18 (divHi18 (tc.logEnd + SW18) tc.endLo + divHi18 tc.oneHalf18 (2 * tc.end2Lo))
  set A18 := sumPair.1 + shT
  set B0_18 := sumPair.2 + lgT
  set cBase := mulHi18 ch.gAlpha18 A18 + B0_18 + trivial18 + harmHalf18 + bOmit18
  set s18 := A18 + omit18
  have hbody' : (if bltInt sumPair.1 0 = true then false
      else if (!(SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2)) = true then false
      else if SwSci18.le18SciHi (cBase + feeGridVal fIdx) e.1 = true then true
      else SwSci18.le18SciHi (cBase + higherPrimePowerFeeHi18 lo) e.1) = true := hbody
  clear hbody
  have hsplit_bool : ∀ (p b1 b2 b3 : Bool),
      (if p = true then false else if (!b1) = true then false else if b2 = true then true else b3) = true →
      (p = false ∧ b1 = true ∧ b2 = true) ∨ (p = false ∧ b1 = true ∧ b3 = true) := by
    intro p b1 b2 b3 h
    cases p <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all
  rcases hsplit_bool _ _ _ _ hbody' with ⟨hsp, hbase, hgrid⟩ | ⟨hsp, hbase, hdir⟩
  · have hfg_wf : (feeGridRat fIdx).WF := by unfold feeGridRat RatQ.WF; split_ifs <;> norm_num
    have hfg_le : (feeGridRat fIdx).val ≤ lo.val := (RatQ.le_iff hfg_wf hlo_wf).mp hf_le_b
    have hfg8 : (8 : ℝ) ≤ (feeGridRat fIdx).val := by
      have h := (RatQ.le_iff (by unfold RatQ.WF; norm_num : (⟨8, 1⟩ : RatQ).WF) hfg_wf).mp hf8_b
      unfold RatQ.val at h; norm_num at h; exact h
    have hfg_nn : (feeGridRat fIdx).isNonneg = true := (RatQ.isNonneg_iff).mpr ⟨by
      unfold RatQ.val at hfg8
      have hd : (0 : ℝ) < ((feeGridRat fIdx).den : ℝ) := Nat.cast_pos.mpr hfg_wf
      exact_mod_cast (show (0 : ℝ) ≤ ((feeGridRat fIdx).num : ℝ) by nlinarith only [hfg8, hd, div_mul_cancel₀ ((feeGridRat fIdx).num : ℝ) hd.ne']), hfg_wf⟩
    have hhpp_grid : higherPrimePowerFeeReal lo.val ≤ (feeGridVal fIdx : ℝ) / (SW18 : ℝ) := by
      rw [← feeGridVal_eq (feeIdxOfFixed_lt_69 lo)]
      exact (higherPrimePowerFeeReal_antitone hfg_le).trans (higherPrimePowerFeeHi18_sound hfg_nn)
    have hcore_ok : (if bltInt sumPair.1 0 = true then false
        else SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2 && SwSci18.le18SciHi (cBase + feeGridVal fIdx) e.1) = true := by
      rw [hsp]; simp only [Bool.false_eq_true, ↓reduceIte, hbase, hgrid, Bool.and_self]
    exact checkEnv18Core_sound hGRH i w e (feeGridVal fIdx) eHalfLo eTwoLo hbd
      hhpp_grid heHalf heTwo heTwo_lt' hcore_ok
  · have hhpp_dir := higherPrimePowerFeeHi18_sound hlo_nn
    have hcore_ok : (if bltInt sumPair.1 0 = true then false
        else SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2 && SwSci18.le18SciHi (cBase + higherPrimePowerFeeHi18 lo) e.1) = true := by
      rw [hsp]; simp only [Bool.false_eq_true, ↓reduceIte, hbase, hdir, Bool.and_self]
    exact checkEnv18Core_sound hGRH i w e (higherPrimePowerFeeHi18 lo) eHalfLo eTwoLo hbd
      hhpp_dir heHalf heTwo heTwo_lt' hcore_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
