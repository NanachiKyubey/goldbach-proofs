import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSoundBins
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundHarmonics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

/-!
# Soundness of `SwEnvAll` (`envLookupAll_valid`) (`SwEnvSound.lean`)

Connects `envLookupAll` (covering all 21,849 trapezoid prime-sum envelope entries across
chunks `1..18` via `checkEnvFast4`, `checkEnvFast3`, and `checkEnvFast22`) to Mathlib
`SwitchedAnalyticCore.trapezoid_primeSum_envelope_of_binPartition` (`zkMode ∈ {0, 1}`) and
`SwitchedAnalyticCore.trapezoid_primeSum_envelope_of_cumulativeBins` (`zkMode = 2`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-! ## Section 1: Parameter & Fold Helpers (`fixed`, `wide`, `cumulative` Abel) -/

lemma swEnvParams_alpha_ge_6_10 (i : ℕ) :
    RatQ.le ⟨6, 10⟩ (swEnvParams i).1 = true := by
  by_cases hi : i < 20
  · have h20 : (List.range 20).all (fun j => RatQ.le ⟨6, 10⟩ (swEnvParams j).1) = true := by decide +kernel
    exact List.all_eq_true.mp h20 i (List.mem_range.mpr hi)
  · have hp : swEnvParams i = swEnvParams 0 := by
      cases i with
      | zero => rfl
      | succ n =>
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => exfalso; lia
        | _ + 19 => rfl
    rw [hp]; decide +kernel

lemma foldFixedRowsFast_sound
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
    {multQ : RatQ} (hmult : multQ.isPos = true) :
    ∀ (rows : List (ℕ × ℕ × ℤ)) (bins : List (ℝ × ℝ × ℝ × ℝ)) (s l : ℤ),
      bins.length = rows.length →
      (∀ (j : ℕ) (hj1 : j < rows.length) (hj2 : j < bins.length),
        let row := rows[j]'hj1; let b4 := bins[j]'hj2
        0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = b4.1 ∧
        multQ.val = 2 * b4.2.2.1 ∧ 0 ≤ row.2.2 ∧ b4.2.2.2 = (row.2.2 : ℝ) / (SW18 : ℝ)) →
      let res := foldFixedRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3
        multQ.num (multQ.den : ℤ) rows s l
      (s : ℝ) / (SW18 : ℝ) + (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum ≤
        (res.1 : ℝ) / (SW18 : ℝ) ∧
      (l : ℝ) / (SW18 : ℝ) + (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum ≤
        (res.2 : ℝ) / (SW18 : ℝ) := by
  intro rows
  induction rows with
  | nil =>
    intro bins s l hlen _
    cases bins with
    | nil => simp [foldFixedRowsFast]
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    intro bins s l hlen hcor
    cases bins with
    | nil => simp at hlen
    | cons b4 bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hq_pos, hxi_eq, hmult_eq, hsh_nn, hsh_eq⟩ := hcor 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at hq_pos hxi_eq hmult_eq hsh_nn hsh_eq
      rcases r with ⟨p, q, sh⟩
      dsimp only at hq_pos hxi_eq hsh_nn hsh_eq
      have henv := trapEnvFast18_sound hwLo hwHi hlo hab h0 h1 h2 hm1 hm2 hm3 hv1 hv2 hv3 (p := p) hq_pos
      set env := trapEnvFast18 zero18 first18 second18 m1 m2 m3 v1 v2 v3 p q
      set wgt := ceilDiv (multQ.num * env) (multQ.den : ℤ)
      have hmult_wf := RatQ.wf_of_isPos hmult
      have hmult_pos := RatQ.isPos_val hmult
      have henv_nn : 0 ≤ trapezoidFourierEnvelope a b wLo wHi b4.1 :=
        trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab
      have hwgt_bd : (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 ≤ (wgt : ℝ) / (SW18 : ℝ) := by
        rw [← hmult_eq, ← hxi_eq]
        have hcd := le_ceilDiv_real (multQ.num * env) (Int.natCast_pos.mpr hmult_wf)
        push_cast at hcd
        calc multQ.val * trapezoidFourierEnvelope a b wLo wHi ((p : ℝ) / (q : ℝ))
            ≤ multQ.val * ((env : ℝ) / (SW18 : ℝ)) := mul_le_mul_of_nonneg_left henv.2 hmult_pos.le
          _ = ((multQ.num : ℝ) * (env : ℝ) / (multQ.den : ℝ)) / (SW18 : ℝ) := by unfold RatQ.val; ring
          _ ≤ (wgt : ℝ) / (SW18 : ℝ) := div_le_div_of_nonneg_right hcd SW18_real_pos.le
      have hlog_bd : (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2 ≤
          (mulHi18 wgt sh : ℝ) / (SW18 : ℝ) := by
        have h2b_nn : 0 ≤ 2 * b4.2.2.1 := by linarith
        have hshR_nn : 0 ≤ b4.2.2.2 := by rw [hsh_eq]; exact div_nonneg (by exact_mod_cast hsh_nn) SW18_real_pos.le
        exact mulHi18_sound (mul_nonneg h2b_nn henv_nn) hshR_nn hwgt_bd (by rw [hsh_eq])
      have hrec := ih bs (s + wgt) (l + mulHi18 wgt sh) hlen fun j hj1 hj2 =>
        hcor (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)
      simp only [foldFixedRowsFast, List.map_cons, List.sum_cons]
      rw [Int.cast_add, add_div] at hrec
      rw [Int.cast_add, add_div] at hrec
      exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩

lemma foldWideRowsFast_sound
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
    (hv3 : 2 / a ^ 2 ≤ (v3 : ℝ) / (SW18 : ℝ)) :
    ∀ (rows : List (ℕ × ℕ × ℤ × RatQ)) (bins : List (ℝ × ℝ × ℝ × ℝ)) (s l : ℤ),
      bins.length = rows.length →
      (∀ (j : ℕ) (hj1 : j < rows.length) (hj2 : j < bins.length),
        let row := rows[j]'hj1; let b4 := bins[j]'hj2
        0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = b4.1 ∧
        row.2.2.2.isPos = true ∧ row.2.2.2.val = 2 * b4.2.2.1 ∧
        0 ≤ row.2.2.1 ∧ b4.2.2.2 = (row.2.2.1 : ℝ) / (SW18 : ℝ)) →
      let res := foldWideRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 rows s l
      (s : ℝ) / (SW18 : ℝ) + (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum ≤
        (res.1 : ℝ) / (SW18 : ℝ) ∧
      (l : ℝ) / (SW18 : ℝ) + (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum ≤
        (res.2 : ℝ) / (SW18 : ℝ) := by
  intro rows
  induction rows with
  | nil =>
    intro bins s l hlen _
    cases bins with
    | nil => simp [foldWideRowsFast]
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    intro bins s l hlen hcor
    cases bins with
    | nil => simp at hlen
    | cons b4 bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hq_pos, hxi_eq, hc_pos, hc_eq, hsh_nn, hsh_eq⟩ := hcor 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at hq_pos hxi_eq hc_pos hc_eq hsh_nn hsh_eq
      rcases r with ⟨p, q, sh, c⟩
      dsimp only at hq_pos hxi_eq hc_pos hc_eq hsh_nn hsh_eq
      have henv := trapEnvFast18_sound hwLo hwHi hlo hab h0 h1 h2 hm1 hm2 hm3 hv1 hv2 hv3 (p := p) hq_pos
      set env := trapEnvFast18 zero18 first18 second18 m1 m2 m3 v1 v2 v3 p q
      set wgt := ceilDiv (c.num * env) (c.den : ℤ)
      have hc_wf := RatQ.wf_of_isPos hc_pos
      have hc_val_pos := RatQ.isPos_val hc_pos
      have henv_nn : 0 ≤ trapezoidFourierEnvelope a b wLo wHi b4.1 :=
        trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab
      have hwgt_bd : (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 ≤ (wgt : ℝ) / (SW18 : ℝ) := by
        rw [← hc_eq, ← hxi_eq]
        have hcd := le_ceilDiv_real (c.num * env) (Int.natCast_pos.mpr hc_wf)
        push_cast at hcd
        calc c.val * trapezoidFourierEnvelope a b wLo wHi ((p : ℝ) / (q : ℝ))
            ≤ c.val * ((env : ℝ) / (SW18 : ℝ)) := mul_le_mul_of_nonneg_left henv.2 hc_val_pos.le
          _ = ((c.num : ℝ) * (env : ℝ) / (c.den : ℝ)) / (SW18 : ℝ) := by unfold RatQ.val; ring
          _ ≤ (wgt : ℝ) / (SW18 : ℝ) := div_le_div_of_nonneg_right hcd SW18_real_pos.le
      have hlog_bd : (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2 ≤
          (mulHi18 wgt sh : ℝ) / (SW18 : ℝ) := by
        have h2b_nn : 0 ≤ 2 * b4.2.2.1 := by linarith
        have hshR_nn : 0 ≤ b4.2.2.2 := by rw [hsh_eq]; exact div_nonneg (by exact_mod_cast hsh_nn) SW18_real_pos.le
        exact mulHi18_sound (mul_nonneg h2b_nn henv_nn) hshR_nn hwgt_bd (by rw [hsh_eq])
      have hrec := ih bs (s + wgt) (l + mulHi18 wgt sh) hlen fun j hj1 hj2 =>
        hcor (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)
      simp only [foldWideRowsFast, List.map_cons, List.sum_cons]
      rw [Int.cast_add, add_div] at hrec
      rw [Int.cast_add, add_div] at hrec
      exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩

lemma foldWideRowsFast22_sound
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
    (hv3 : 2 / a ^ 2 ≤ (v3 : ℝ) / (SW22 : ℝ)) :
    ∀ (rows : List (ℕ × ℕ × ℤ × RatQ)) (bins : List (ℝ × ℝ × ℝ × ℝ)) (s l : ℤ),
      bins.length = rows.length →
      (∀ (j : ℕ) (hj1 : j < rows.length) (hj2 : j < bins.length),
        let row := rows[j]'hj1; let b4 := bins[j]'hj2
        0 < row.2.1 ∧ (row.1 : ℝ) / (row.2.1 : ℝ) = b4.1 ∧
        row.2.2.2.isPos = true ∧ row.2.2.2.val = 2 * b4.2.2.1 ∧
        0 ≤ row.2.2.1 ∧ b4.2.2.2 = (row.2.2.1 : ℝ) / (SW18 : ℝ)) →
      let res := foldWideRowsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 rows s l
      (s : ℝ) / (SW22 : ℝ) + (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum ≤
        (res.1 : ℝ) / (SW22 : ℝ) ∧
      (l : ℝ) / (SW22 : ℝ) + (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum ≤
        (res.2 : ℝ) / (SW22 : ℝ) := by
  intro rows
  induction rows with
  | nil =>
    intro bins s l hlen _
    cases bins with
    | nil => simp [foldWideRowsFast22]
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    intro bins s l hlen hcor
    cases bins with
    | nil => simp at hlen
    | cons b4 bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hq_pos, hxi_eq, hc_pos, hc_eq, hsh_nn, hsh_eq⟩ := hcor 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at hq_pos hxi_eq hc_pos hc_eq hsh_nn hsh_eq
      rcases r with ⟨p, q, sh18, c⟩
      dsimp only at hq_pos hxi_eq hc_pos hc_eq hsh_nn hsh_eq
      have henv := trapEnvFast22_sound hwLo hwHi hlo hab h0 h1 h2 hm1 hm2 hm3 hv1 hv2 hv3 (p := p) hq_pos
      set env := trapEnvFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 p q
      set wgt := ceilDiv (c.num * env) (c.den : ℤ)
      have hc_wf := RatQ.wf_of_isPos hc_pos
      have hc_val_pos := RatQ.isPos_val hc_pos
      have henv_nn : 0 ≤ trapezoidFourierEnvelope a b wLo wHi b4.1 :=
        trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab
      have hwgt_bd : (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 ≤ (wgt : ℝ) / (SW22 : ℝ) := by
        rw [← hc_eq, ← hxi_eq]
        have hcd := le_ceilDiv_real (c.num * env) (Int.natCast_pos.mpr hc_wf)
        push_cast at hcd
        calc c.val * trapezoidFourierEnvelope a b wLo wHi ((p : ℝ) / (q : ℝ))
            ≤ c.val * ((env : ℝ) / (SW22 : ℝ)) := mul_le_mul_of_nonneg_left henv.2 hc_val_pos.le
          _ = ((c.num : ℝ) * (env : ℝ) / (c.den : ℝ)) / (SW22 : ℝ) := by unfold RatQ.val; ring
          _ ≤ (wgt : ℝ) / (SW22 : ℝ) := div_le_div_of_nonneg_right hcd SW22_real_pos.le
      have hsh22_eq : b4.2.2.2 = ((sh18 * 10000 : ℤ) : ℝ) / (SW22 : ℝ) := by
        rw [hsh_eq]
        have hsw : (SW22 : ℝ) = (SW18 : ℝ) * 10000 := by unfold SW22 SW18; norm_num
        push_cast; rw [hsw]; field_simp [SW18_real_pos.ne']
      have hlog_bd : (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2 ≤
          (mulHi22 wgt (sh18 * 10000) : ℝ) / (SW22 : ℝ) := by
        have h2b_nn : 0 ≤ 2 * b4.2.2.1 := by linarith
        have hshR_nn : 0 ≤ b4.2.2.2 := by rw [hsh_eq]; exact div_nonneg (by exact_mod_cast hsh_nn) SW18_real_pos.le
        exact mulHi22_sound (mul_nonneg h2b_nn henv_nn) hshR_nn hwgt_bd (le_of_eq hsh22_eq)
      have hrec := ih bs (s + wgt) (l + mulHi22 wgt (sh18 * 10000)) hlen fun j hj1 hj2 =>
        hcor (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)
      simp only [foldWideRowsFast22, List.map_cons, List.sum_cons]
      rw [Int.cast_add, add_div] at hrec
      rw [Int.cast_add, add_div] at hrec
      exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩

/-- Pure Abel summation monotonicity identity & bound for cumulative bins (`Fin n`). -/
lemma abel_sum_mono {n : ℕ} (h H : Fin (n + 1) → ℝ) (w : Fin n → ℝ)
    (h_end : h (Fin.last n) = 0) (H_end : H (Fin.last n) = 0)
    (h_nn : ∀ i : Fin n, 0 ≤ h i.castSucc)
    (h_le : ∀ i : Fin n, h i.castSucc ≤ H i.castSucc)
    (w_nn : ∀ i : Fin n, 0 ≤ w i)
    (w_mono : Monotone w) :
    0 ≤ ∑ i : Fin n, (h i.castSucc - h i.succ) * w i ∧
    ∑ i : Fin n, (h i.castSucc - h i.succ) * w i ≤
      ∑ i : Fin n, (H i.castSucc - H i.succ) * w i := by
  have hab_gen : ∀ {k : ℕ} (f : Fin (k + 1) → ℝ) (v : Fin k → ℝ),
      ∑ i : Fin k, (f i.castSucc - f i.succ) * v i =
        (∑ i : Fin k, f i.castSucc *
          (if h0 : i.val = 0 then v i else v i - v ⟨i.val - 1, by lia⟩)) -
        if hk : k = 0 then 0 else f (Fin.last k) * v ⟨k - 1, by lia⟩ := by
    intro k
    induction k with
    | zero => intro f v; simp
    | succ m ih =>
      intro f v
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := ih (fun i => f i.castSucc) (fun i => v i.castSucc)
      have h1 : ∑ i : Fin m, (f i.castSucc.castSucc - f i.castSucc.succ) * v i.castSucc =
          ∑ i : Fin m, (f i.castSucc.castSucc - f i.succ.castSucc) * v i.castSucc := rfl
      have h2 : ∑ i : Fin m, f i.castSucc.castSucc *
            (if h0 : i.castSucc.val = 0 then v i.castSucc else v i.castSucc - v ⟨i.castSucc.val - 1, by lia⟩) =
          ∑ i : Fin m, f i.castSucc.castSucc *
            (if h0 : i.val = 0 then v i.castSucc else v i.castSucc - v ⟨i.val - 1, by lia⟩) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h0 : i.val = 0
        · simp [h0]
        · simp only [Fin.val_castSucc, h0, ↓reduceDIte]
      rw [h2, h1, hih]
      by_cases hm : m = 0
      · subst hm; simp [Fin.last]; ring
      · simp only [hm, Nat.succ_ne_zero, ↓reduceDIte, Fin.val_last, Nat.add_sub_cancel]
        have heq2 : f (Fin.last m).succ = f (Fin.last (m + 1)) := rfl
        have heq3 : v ⟨m - 1, by lia⟩ = v (⟨m - 1, by lia⟩ : Fin m).castSucc := rfl
        have heq4 : v ⟨m, by lia⟩ = v (Fin.last m) := rfl
        have heq5 : (∑ x : Fin m, f x.castSucc.castSucc *
              if h : x.val = 0 then v x.castSucc else v x.castSucc - v (⟨x.val - 1, by lia⟩ : Fin m).castSucc) =
            ∑ x : Fin m, f x.castSucc.castSucc *
              if h : x.val = 0 then v x.castSucc else v x.castSucc - v ⟨x.val - 1, by lia⟩ :=
          Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
        rw [heq2, heq3, heq4, heq5]; ring
  have hab : ∀ (f : Fin (n + 1) → ℝ), f (Fin.last n) = 0 →
      ∑ i : Fin n, (f i.castSucc - f i.succ) * w i =
        ∑ i : Fin n, f i.castSucc *
          (if h0 : i.val = 0 then w i else w i - w ⟨i.val - 1, by lia⟩) := by
    intro f hf
    have h := hab_gen f w
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceDIte, hf, zero_mul, sub_zero] at h; exact h
  rw [hab h h_end, hab H H_end]
  have hdw_nn : ∀ i : Fin n, 0 ≤ (if h0 : i.val = 0 then w i else w i - w ⟨i.val - 1, by lia⟩) := by
    intro i
    split_ifs with h0
    · exact w_nn i
    · have hle : (⟨i.val - 1, by lia⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (by lia)
      linarith [w_mono hle]
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (h_nn i) (hdw_nn i),
         Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h_le i) (hdw_nn i)⟩

lemma checkCumAbelOkFastGo_props :
    ∀ (shPrev : ℤ) (cPrev : RatQ) (hPrev : ℤ) (rs : List (ℕ × ℕ × ℤ × RatQ)) (hs : List ℤ),
      cPrev.isPos = true → 0 ≤ shPrev →
      checkCumAbelOkFastGo shPrev cPrev hPrev rs hs = true →
      ∃ hlen : rs.length = hs.length,
      (∀ (i : ℕ) (hi : i < rs.length),
        let r := rs[i]'hi; let h := hs[i]'(by lia)
        0 ≤ h ∧ h ≤ hPrev ∧ r.2.2.2.isPos = true ∧ 0 ≤ r.2.2.1 ∧
        cPrev.val ≤ r.2.2.2.val ∧ cPrev.val * (shPrev : ℝ) ≤ r.2.2.2.val * (r.2.2.1 : ℝ)) ∧
      (∀ (i : ℕ) (hi : i + 1 < rs.length),
        let r1 := rs[i]'(by lia); let r2 := rs[i + 1]'hi
        let h1 := hs[i]'(by lia); let h2 := hs[i + 1]'(by lia)
        h2 ≤ h1 ∧ r1.2.2.2.val ≤ r2.2.2.2.val ∧
        r1.2.2.2.val * (r1.2.2.1 : ℝ) ≤ r2.2.2.2.val * (r2.2.2.1 : ℝ)) := by
  intro shPrev cPrev hPrev rs
  induction rs generalizing shPrev cPrev hPrev with
  | nil =>
    intro hs _ _ hok
    cases hs with
    | nil => exact ⟨rfl, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
    | cons _ _ => simp [checkCumAbelOkFastGo] at hok
  | cons r rs ih =>
    intro hs hcPrev hshPrev hok
    cases hs with
    | nil => simp [checkCumAbelOkFastGo] at hok
    | cons h hs =>
      rcases r with ⟨p, q, sh, c⟩
      simp only [checkCumAbelOkFastGo, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨hh0, hhle⟩, hc_pos⟩, hsh0⟩, hcle⟩, hcsle⟩, hrec_ok⟩ := hok
      have hcPrev_wf := RatQ.wf_of_isPos hcPrev
      have hc_wf := RatQ.wf_of_isPos hc_pos
      have hcleR : cPrev.val ≤ c.val := (RatQ.le_iff hcPrev_wf hc_wf).mp hcle
      have hcsleR : cPrev.val * (shPrev : ℝ) ≤ c.val * (sh : ℝ) := by
        have h1 : ((cPrev.num * shPrev * (c.den : ℤ) : ℤ) : ℝ) ≤ ((c.num * sh * (cPrev.den : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hcsle
        push_cast at h1
        unfold RatQ.val
        have hd1 : (0 : ℝ) < (cPrev.den : ℝ) := Nat.cast_pos.mpr hcPrev_wf
        have hd2 : (0 : ℝ) < (c.den : ℝ) := Nat.cast_pos.mpr hc_wf
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hd1 hd2]
        exact h1
      obtain ⟨hlen, hall, hadj⟩ := ih sh c h hs hc_pos hsh0 hrec_ok
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact ⟨hh0, hhle, hc_pos, hsh0, hcleR, hcsleR⟩
        | succ j =>
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hall j (Nat.lt_of_succ_lt_succ hi)
          exact ⟨a1, a2.trans hhle, a3, a4, hcleR.trans a5, hcsleR.trans a6⟩
      · intro i hi
        cases i with
        | zero =>
          obtain ⟨a1, a2, _, _, a5, a6⟩ := hall 0 (by simp at hi; lia)
          exact ⟨a2, a5, a6⟩
        | succ j =>
          exact hadj j (Nat.lt_of_succ_lt_succ hi)

lemma foldCumAbelFast_sound_aux {S : ℤ} (hS : 0 < S) {scaleSh : ℤ} (hscale : 0 < scaleSh)
    (hs_eq : (S : ℝ) = (SW18 : ℝ) * (scaleSh : ℝ)) :
    ∀ (rows : List (ℕ × ℕ × ℤ × RatQ)) (hs : List ℤ) (s l : ℤ),
      1 ≤ rows.length → (hlen : rows.length = hs.length) →
      (∀ (i : ℕ) (hi : i < rows.length),
        0 ≤ hs[i]'(by lia) ∧ (rows[i]'hi).2.2.2.isPos = true ∧ 0 ≤ (rows[i]'hi).2.2.1) →
      (∀ (i : ℕ) (hi : i + 1 < rows.length), hs[i + 1]'(by lia) ≤ hs[i]'(by lia)) →
      (scaleSh = 1 ∨ scaleSh = 10000) →
      let H : Fin (rows.length + 1) → ℝ := fun j =>
        if hj : j.val < rows.length then (hs[j.val]'(by lia) : ℝ) / (S : ℝ) else 0
      let res :=
        if scaleSh == 1 then foldCumAbelFast rows hs s l
        else foldCumAbelFast22 rows hs s l
      (s : ℝ) / (S : ℝ) + ∑ i : Fin rows.length, (H i.castSucc - H i.succ) * (rows[i.val]'i.isLt).2.2.2.val ≤
        (res.1 : ℝ) / (S : ℝ) ∧
      (l : ℝ) / (S : ℝ) + ∑ i : Fin rows.length, (H i.castSucc - H i.succ) * (rows[i.val]'i.isLt).2.2.2.val *
          (((rows[i.val]'i.isLt).2.2.1 : ℝ) / (SW18 : ℝ)) ≤
        (res.2 : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hscR : (0 : ℝ) < (scaleSh : ℝ) := by exact_mod_cast hscale
  intro rows
  induction rows with
  | nil => intro _ _ _ h1; simp at h1
  | cons r rs ih =>
    intro hs s l _ hlen hall hadj hsc_cases
    cases rs with
    | nil =>
      cases hs with
      | nil => simp at hlen
      | cons h hs' =>
        cases hs' with
        | cons _ _ => simp at hlen
        | nil =>
          rcases r with ⟨p, q, sh18, c⟩
          obtain ⟨hh0, hc_pos, hsh0⟩ := hall 0 (by simp)
          dsimp only [List.getElem_cons_zero] at hh0 hc_pos hsh0
          have hc_wf := RatQ.wf_of_isPos hc_pos
          have hc_val_pos := RatQ.isPos_val hc_pos
          set wgt := ceilDiv (c.num * h) (c.den : ℤ)
          have hwgt_bd : ((h : ℝ) / (S : ℝ)) * c.val ≤ (wgt : ℝ) / (S : ℝ) := by
            have hcd := le_ceilDiv_real (c.num * h) (Int.natCast_pos.mpr hc_wf)
            push_cast at hcd
            calc ((h : ℝ) / (S : ℝ)) * c.val
                = ((c.num : ℝ) * (h : ℝ) / (c.den : ℝ)) / (S : ℝ) := by unfold RatQ.val; ring
              _ ≤ (wgt : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcd hSR.le
          have hsum1 : ∑ i : Fin 1, ((if hj : i.castSucc.val < 1 then (([h] : List ℤ)[i.castSucc.val]'(by lia) : ℝ) / (S : ℝ) else 0) -
              (if hj : i.succ.val < 1 then (([h] : List ℤ)[i.succ.val]'(by lia) : ℝ) / (S : ℝ) else 0)) *
              (([(p, q, sh18, c)] : List (ℕ × ℕ × ℤ × RatQ))[i.val]'i.isLt).2.2.2.val =
              ((h : ℝ) / (S : ℝ)) * c.val := by
            rw [Fin.sum_univ_one]; simp
          have hsum2 : ∑ i : Fin 1, ((if hj : i.castSucc.val < 1 then (([h] : List ℤ)[i.castSucc.val]'(by lia) : ℝ) / (S : ℝ) else 0) -
              (if hj : i.succ.val < 1 then (([h] : List ℤ)[i.succ.val]'(by lia) : ℝ) / (S : ℝ) else 0)) *
              (([(p, q, sh18, c)] : List (ℕ × ℕ × ℤ × RatQ))[i.val]'i.isLt).2.2.2.val *
              (((([(p, q, sh18, c)] : List (ℕ × ℕ × ℤ × RatQ))[i.val]'i.isLt).2.2.1 : ℝ) / (SW18 : ℝ)) =
              ((h : ℝ) / (S : ℝ)) * c.val * ((sh18 : ℝ) / (SW18 : ℝ)) := by
            rw [Fin.sum_univ_one]; simp
          rcases hsc_cases with rfl | rfl
          · have hS18 : S = SW18 := by
              have : (S : ℝ) = (SW18 : ℝ) := by simpa using hs_eq
              exact_mod_cast this
            subst hS18
            simp only [beq_self_eq_true, ↓reduceIte, foldCumAbelFast, List.length_singleton]
            rw [hsum1, hsum2, Int.cast_add, add_div, Int.cast_add, add_div]
            have hmul := mulHi18_sound (mul_nonneg (div_nonneg (by exact_mod_cast hh0) SW18_real_pos.le) hc_val_pos.le)
              (div_nonneg (by exact_mod_cast hsh0) SW18_real_pos.le) hwgt_bd le_rfl
            exact ⟨by linarith, by linarith⟩
          · have hS22 : S = SW22 := by
              have : (S : ℝ) = (SW22 : ℝ) := by rw [hs_eq]; unfold SW22 SW18; norm_num
              exact_mod_cast this
            subst hS22
            simp only [show ((10000 : ℤ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
              foldCumAbelFast22, List.length_singleton]
            rw [hsum1, hsum2, Int.cast_add, add_div, Int.cast_add, add_div]
            have hsh_eq : (sh18 : ℝ) / (SW18 : ℝ) = ((sh18 * 10000 : ℤ) : ℝ) / (SW22 : ℝ) := by
              push_cast; rw [hs_eq]; field_simp [SW18_real_pos.ne']; norm_num
            have hmul := mulHi22_sound (mul_nonneg (div_nonneg (by exact_mod_cast hh0) SW22_real_pos.le) hc_val_pos.le)
              (div_nonneg (by exact_mod_cast hsh0) SW18_real_pos.le) hwgt_bd (le_of_eq hsh_eq)
            exact ⟨by linarith, by linarith⟩
    | cons r2 rs' =>
      cases hs with
      | nil => simp at hlen
      | cons h1 hs1 =>
        cases hs1 with
        | nil => simp at hlen
        | cons h2 hs2 =>
          rcases r with ⟨p, q, sh18, c⟩
          obtain ⟨hh1_0, hc_pos, hsh0⟩ := hall 0 (by simp)
          dsimp only [List.getElem_cons_zero] at hh1_0 hc_pos hsh0
          have hh2_le : h2 ≤ h1 := hadj 0 (by simp)
          have hc_wf := RatQ.wf_of_isPos hc_pos
          have hc_val_pos := RatQ.isPos_val hc_pos
          set dh := h1 - h2
          set wgt := ceilDiv (c.num * dh) (c.den : ℤ)
          have hdh_nn : 0 ≤ dh := by lia
          have hwgt_bd : (((h1 : ℝ) / (S : ℝ)) - ((h2 : ℝ) / (S : ℝ))) * c.val ≤ (wgt : ℝ) / (S : ℝ) := by
            have hcd := le_ceilDiv_real (c.num * dh) (Int.natCast_pos.mpr hc_wf)
            push_cast at hcd
            calc (((h1 : ℝ) / (S : ℝ)) - ((h2 : ℝ) / (S : ℝ))) * c.val
                = ((c.num : ℝ) * ((h1 : ℝ) - (h2 : ℝ)) / (c.den : ℝ)) / (S : ℝ) := by unfold RatQ.val; ring
              _ ≤ (wgt : ℝ) / (S : ℝ) := by
                  have hdhR : (dh : ℝ) = (h1 : ℝ) - (h2 : ℝ) := by dsimp [dh]; push_cast; rfl
                  rw [← hdhR]; exact div_le_div_of_nonneg_right hcd hSR.le
          have hlen' : (r2 :: rs').length = (h2 :: hs2).length := by simpa using hlen
          have hrec := ih (h2 :: hs2) (s + wgt)
            (if scaleSh == 1 then l + mulHi18 wgt sh18 else l + mulHi22 wgt (sh18 * 10000))
            (by simp) hlen'
            (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))
            (fun i hi => hadj (i + 1) (Nat.succ_lt_succ hi)) hsc_cases
          rcases hsc_cases with rfl | rfl
          · have hS18 : S = SW18 := by
              have : (S : ℝ) = (SW18 : ℝ) := by simpa using hs_eq
              exact_mod_cast this
            subst hS18
            simp only [beq_self_eq_true, ↓reduceIte, foldCumAbelFast, bleInt_eq, decide_eq_true hh2_le] at hrec ⊢
            have hmul := mulHi18_sound (mul_nonneg (by
                have : (h2 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hh2_le
                have := div_le_div_of_nonneg_right this SW18_real_pos.le; linarith) hc_val_pos.le)
              (div_nonneg (by exact_mod_cast hsh0) SW18_real_pos.le) hwgt_bd le_rfl
            have hs1 : (∑ i : Fin ((p, q, sh18, c) :: r2 :: rs').length,
                ((if hj : i.castSucc.val < ((p, q, sh18, c) :: r2 :: rs').length then ((h1 :: h2 :: hs2)[i.castSucc.val]'(by lia) : ℝ) / (SW18 : ℝ) else 0) -
                 (if hj : i.succ.val < ((p, q, sh18, c) :: r2 :: rs').length then ((h1 :: h2 :: hs2)[i.succ.val]'(by lia) : ℝ) / (SW18 : ℝ) else 0)) *
                 (((p, q, sh18, c) :: r2 :: rs')[i.val]'i.isLt).2.2.2.val) =
                (((h1 : ℝ) / (SW18 : ℝ)) - ((h2 : ℝ) / (SW18 : ℝ))) * c.val +
                ∑ i : Fin (r2 :: rs').length,
                  ((if hj : i.castSucc.val < (r2 :: rs').length then ((h2 :: hs2)[i.castSucc.val]'(by lia) : ℝ) / (SW18 : ℝ) else 0) -
                   (if hj : i.succ.val < (r2 :: rs').length then ((h2 :: hs2)[i.succ.val]'(by lia) : ℝ) / (SW18 : ℝ) else 0)) *
                   ((r2 :: rs')[i.val]'i.isLt).2.2.2.val := by
              exact (Fin.sum_univ_succ (n := (r2 :: rs').length) _).trans (by simp)
            have hs2 : (∑ i : Fin ((p, q, sh18, c) :: r2 :: rs').length,
                ((if hj : i.castSucc.val < ((p, q, sh18, c) :: r2 :: rs').length then ((h1 :: h2 :: hs2)[i.castSucc.val]'(by lia) : ℝ) / (SW18 : ℝ) else 0) -
                 (if hj : i.succ.val < ((p, q, sh18, c) :: r2 :: rs').length then ((h1 :: h2 :: hs2)[i.succ.val]'(by lia) : ℝ) / (SW18 : ℝ) else 0)) *
                 (((p, q, sh18, c) :: r2 :: rs')[i.val]'i.isLt).2.2.2.val *
                 (((((p, q, sh18, c) :: r2 :: rs')[i.val]'i.isLt).2.2.1 : ℝ) / (SW18 : ℝ))) =
                (((h1 : ℝ) / (SW18 : ℝ)) - ((h2 : ℝ) / (SW18 : ℝ))) * c.val * ((sh18 : ℝ) / (SW18 : ℝ)) +
                ∑ i : Fin (r2 :: rs').length,
                  ((if hj : i.castSucc.val < (r2 :: rs').length then ((h2 :: hs2)[i.castSucc.val]'(by lia) : ℝ) / (SW18 : ℝ) else 0) -
                   (if hj : i.succ.val < (r2 :: rs').length then ((h2 :: hs2)[i.succ.val]'(by lia) : ℝ) / (SW18 : ℝ) else 0)) *
                   ((r2 :: rs')[i.val]'i.isLt).2.2.2.val *
                   ((((r2 :: rs')[i.val]'i.isLt).2.2.1 : ℝ) / (SW18 : ℝ)) := by
              exact (Fin.sum_univ_succ (n := (r2 :: rs').length) _).trans (by simp)
            rw [hs1, hs2]
            rw [Int.cast_add, add_div, Int.cast_add, add_div] at hrec
            exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩
          · have hS22 : S = SW22 := by
              have : (S : ℝ) = (SW22 : ℝ) := by rw [hs_eq]; unfold SW22 SW18; norm_num
              exact_mod_cast this
            subst hS22
            simp only [show ((10000 : ℤ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
              foldCumAbelFast22, bleInt_eq, decide_eq_true hh2_le] at hrec ⊢
            have hsh_eq : (sh18 : ℝ) / (SW18 : ℝ) = ((sh18 * 10000 : ℤ) : ℝ) / (SW22 : ℝ) := by
              push_cast; rw [hs_eq]; field_simp [SW18_real_pos.ne']; norm_num
            have hmul := mulHi22_sound (mul_nonneg (by
                have : (h2 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hh2_le
                have := div_le_div_of_nonneg_right this SW22_real_pos.le; linarith) hc_val_pos.le)
              (div_nonneg (by exact_mod_cast hsh0) SW18_real_pos.le) hwgt_bd (le_of_eq hsh_eq)
            have hs1 : (∑ i : Fin ((p, q, sh18, c) :: r2 :: rs').length,
                ((if hj : i.castSucc.val < ((p, q, sh18, c) :: r2 :: rs').length then ((h1 :: h2 :: hs2)[i.castSucc.val]'(by lia) : ℝ) / (SW22 : ℝ) else 0) -
                 (if hj : i.succ.val < ((p, q, sh18, c) :: r2 :: rs').length then ((h1 :: h2 :: hs2)[i.succ.val]'(by lia) : ℝ) / (SW22 : ℝ) else 0)) *
                 (((p, q, sh18, c) :: r2 :: rs')[i.val]'i.isLt).2.2.2.val) =
                (((h1 : ℝ) / (SW22 : ℝ)) - ((h2 : ℝ) / (SW22 : ℝ))) * c.val +
                ∑ i : Fin (r2 :: rs').length,
                  ((if hj : i.castSucc.val < (r2 :: rs').length then ((h2 :: hs2)[i.castSucc.val]'(by lia) : ℝ) / (SW22 : ℝ) else 0) -
                   (if hj : i.succ.val < (r2 :: rs').length then ((h2 :: hs2)[i.succ.val]'(by lia) : ℝ) / (SW22 : ℝ) else 0)) *
                   ((r2 :: rs')[i.val]'i.isLt).2.2.2.val := by
              exact (Fin.sum_univ_succ (n := (r2 :: rs').length) _).trans (by simp)
            have hs2 : (∑ i : Fin ((p, q, sh18, c) :: r2 :: rs').length,
                ((if hj : i.castSucc.val < ((p, q, sh18, c) :: r2 :: rs').length then ((h1 :: h2 :: hs2)[i.castSucc.val]'(by lia) : ℝ) / (SW22 : ℝ) else 0) -
                 (if hj : i.succ.val < ((p, q, sh18, c) :: r2 :: rs').length then ((h1 :: h2 :: hs2)[i.succ.val]'(by lia) : ℝ) / (SW22 : ℝ) else 0)) *
                 (((p, q, sh18, c) :: r2 :: rs')[i.val]'i.isLt).2.2.2.val *
                 (((((p, q, sh18, c) :: r2 :: rs')[i.val]'i.isLt).2.2.1 : ℝ) / (SW18 : ℝ))) =
                (((h1 : ℝ) / (SW22 : ℝ)) - ((h2 : ℝ) / (SW22 : ℝ))) * c.val * ((sh18 : ℝ) / (SW18 : ℝ)) +
                ∑ i : Fin (r2 :: rs').length,
                  ((if hj : i.castSucc.val < (r2 :: rs').length then ((h2 :: hs2)[i.castSucc.val]'(by lia) : ℝ) / (SW22 : ℝ) else 0) -
                   (if hj : i.succ.val < (r2 :: rs').length then ((h2 :: hs2)[i.succ.val]'(by lia) : ℝ) / (SW22 : ℝ) else 0)) *
                   ((r2 :: rs')[i.val]'i.isLt).2.2.2.val *
                   ((((r2 :: rs')[i.val]'i.isLt).2.2.1 : ℝ) / (SW18 : ℝ)) := by
              exact (Fin.sum_univ_succ (n := (r2 :: rs').length) _).trans (by simp)
            rw [hs1, hs2]
            rw [Int.cast_add, add_div, Int.cast_add, add_div] at hrec
            exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩

lemma mapHeightsFast_len (zero18 first18 second18 m1 m2 m3 v1 v2 v3 : ℤ) :
    ∀ rows : List (ℕ × ℕ × ℤ × RatQ),
      (mapHeightsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 rows).length = rows.length
  | [] => rfl
  | _ :: rs => by simp [mapHeightsFast, mapHeightsFast_len _ _ _ _ _ _ _ _ _ rs]

lemma mapHeightsFast_getElem (zero18 first18 second18 m1 m2 m3 v1 v2 v3 : ℤ) :
    ∀ (rows : List (ℕ × ℕ × ℤ × RatQ)) (i : ℕ) (hi : i < rows.length),
      (mapHeightsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 rows)[i]'(by rw [mapHeightsFast_len]; exact hi) =
        trapEnvFast18 zero18 first18 second18 m1 m2 m3 v1 v2 v3 (rows[i]'hi).1 (rows[i]'hi).2.1
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: rs, i + 1, hi => mapHeightsFast_getElem _ _ _ _ _ _ _ _ _ rs i (Nat.lt_of_succ_lt_succ hi)

lemma mapHeightsFast22_len (zero22 first22 second22 m1 m2 m3 v1 v2 v3 : ℤ) :
    ∀ rows : List (ℕ × ℕ × ℤ × RatQ),
      (mapHeightsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 rows).length = rows.length
  | [] => rfl
  | _ :: rs => by simp [mapHeightsFast22, mapHeightsFast22_len _ _ _ _ _ _ _ _ _ rs]

lemma mapHeightsFast22_getElem (zero22 first22 second22 m1 m2 m3 v1 v2 v3 : ℤ) :
    ∀ (rows : List (ℕ × ℕ × ℤ × RatQ)) (i : ℕ) (hi : i < rows.length),
      (mapHeightsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 rows)[i]'(by rw [mapHeightsFast22_len]; exact hi) =
        trapEnvFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 (rows[i]'hi).1 (rows[i]'hi).2.1
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: rs, i + 1, hi => mapHeightsFast22_getElem _ _ _ _ _ _ _ _ _ rs i (Nat.lt_of_succ_lt_succ hi)

/-! ## Section 2: Window Rational Geometry & Shared `SW18` / `SW22` Soundness -/

/-- Exact rational arithmetic identities for `(jumps, variation, secondQ, m1..m3, v1..v3)`. -/
lemma envWin_rat_identities {a b wLo wHi : RatQ}
    (ha : a.isPos = true) (hb : b.isPos = true) (hwLo : wLo.isPos = true) (hwHi : wHi.isPos = true)
    (hlo8 : 8 ≤ (a.sub wLo).val) :
    let lo := a.sub wLo; let hi := b.add wHi
    let invLo := (RatQ.ofNat 1).div lo; let invA := (RatQ.ofNat 1).div a
    let invB := (RatQ.ofNat 1).div b; let invHi := (RatQ.ofNat 1).div hi
    let jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
    let var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
    let var2 := (invA.mul invA).sub (invB.mul invB)
    let var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
    let secondQ := jumps.add ((var1.add var2).add var3)
    lo.isPos = true ∧ hi.isPos = true ∧
    ((RatQ.ofNat 2).div a).val = 2 / a.val ∧
    secondQ.val = ((1 / (a.val - wLo.val) + 1 / a.val) / wLo.val + (1 / b.val + 1 / (b.val + wHi.val)) / wHi.val) +
      ((a.val - wLo.val) * (1 / (a.val - wLo.val) ^ 2 - 1 / a.val ^ 2) / wLo.val + (1 / a.val ^ 2 - 1 / b.val ^ 2) +
        (b.val + wHi.val) * (1 / b.val ^ 2 - 1 / (b.val + wHi.val) ^ 2) / wHi.val) ∧
    invA.val = 1 / a.val ∧ invB.val = 1 / b.val ∧ (invA.sub invB).val = 1 / a.val - 1 / b.val ∧
    ((RatQ.ofNat 2).div (wLo.mul lo)).val = 2 / (wLo.val * (a.val - wLo.val)) ∧
    ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).val = 2 * (b.val + wHi.val) / (wHi.val * b.val ^ 2) ∧
    ((RatQ.ofNat 2).mul (invA.mul invA)).val = 2 / a.val ^ 2 := by
  have ha_wf := RatQ.wf_of_isPos ha; have hb_wf := RatQ.wf_of_isPos hb
  have hwLo_wf := RatQ.wf_of_isPos hwLo; have hwHi_wf := RatQ.wf_of_isPos hwHi
  have ha_pos := RatQ.isPos_val ha; have hb_pos := RatQ.isPos_val hb
  have hwLo_pos := RatQ.isPos_val hwLo; have hwHi_pos := RatQ.isPos_val hwHi
  set lo := a.sub wLo; set hi := b.add wHi
  have hlo_wf : lo.WF := RatQ.sub_wf a wLo
  have hhi_wf : hi.WF := RatQ.add_wf b wHi
  have hlo_val : lo.val = a.val - wLo.val := RatQ.sub_val ha_wf hwLo_wf
  have hhi_val : hi.val = b.val + wHi.val := RatQ.add_val hb_wf hwHi_wf
  have hlo_pos : lo.isPos = true := (RatQ.isPos_iff).mpr ⟨by
    have hv : (0 : ℝ) < lo.val := by linarith
    unfold RatQ.val at hv
    have hd : (0 : ℝ) < (lo.den : ℝ) := Nat.cast_pos.mpr hlo_wf
    exact_mod_cast (show (0 : ℝ) < (lo.num : ℝ) by nlinarith [div_mul_cancel₀ (lo.num : ℝ) hd.ne']), hlo_wf⟩
  have hhi_pos : hi.isPos = true := (RatQ.isPos_iff).mpr ⟨by
    have hv : (0 : ℝ) < hi.val := by linarith
    unfold RatQ.val at hv
    have hd : (0 : ℝ) < (hi.den : ℝ) := Nat.cast_pos.mpr hhi_wf
    exact_mod_cast (show (0 : ℝ) < (hi.num : ℝ) by nlinarith [div_mul_cancel₀ (hi.num : ℝ) hd.ne']), hhi_wf⟩
  have hnum_ne : ∀ {q : RatQ}, q.isPos = true → q.num ≠ 0 := fun h => (RatQ.num_pos_of_isPos h).ne'
  have hinvLo : ((RatQ.ofNat 1).div lo).val = 1 / lo.val := by
    simpa [RatQ.ofNat_val] using RatQ.div_val (RatQ.ofNat_wf 1) hlo_wf (hnum_ne hlo_pos)
  have hinvA : ((RatQ.ofNat 1).div a).val = 1 / a.val := by
    simpa [RatQ.ofNat_val] using RatQ.div_val (RatQ.ofNat_wf 1) ha_wf (hnum_ne ha)
  have hinvB : ((RatQ.ofNat 1).div b).val = 1 / b.val := by
    simpa [RatQ.ofNat_val] using RatQ.div_val (RatQ.ofNat_wf 1) hb_wf (hnum_ne hb)
  have hinvHi : ((RatQ.ofNat 1).div hi).val = 1 / hi.val := by
    simpa [RatQ.ofNat_val] using RatQ.div_val (RatQ.ofNat_wf 1) hhi_wf (hnum_ne hhi_pos)
  have h2a : ((RatQ.ofNat 2).div a).val = 2 / a.val := by
    simpa [RatQ.ofNat_val] using RatQ.div_val (RatQ.ofNat_wf 2) ha_wf (hnum_ne ha)
  have hwLolo_wf : (wLo.mul lo).WF := RatQ.mul_wf _ _
  have hwLolo_val : (wLo.mul lo).val = wLo.val * lo.val := RatQ.mul_val hwLo_wf hlo_wf
  have hwLolo_ne : (wLo.mul lo).num ≠ 0 := by
    have : (0 : ℝ) < (wLo.mul lo).val := by rw [hwLolo_val]; nlinarith
    intro h0; unfold RatQ.val at this; rw [h0] at this; simp at this
  have hwHib2_wf : (wHi.mul (b.mul b)).WF := RatQ.mul_wf _ _
  have hwHib2_val : (wHi.mul (b.mul b)).val = wHi.val * (b.val * b.val) := by
    rw [RatQ.mul_val hwHi_wf (RatQ.mul_wf _ _), RatQ.mul_val hb_wf hb_wf]
  have hwHib2_ne : (wHi.mul (b.mul b)).num ≠ 0 := by
    have : (0 : ℝ) < (wHi.mul (b.mul b)).val := by rw [hwHib2_val]; positivity
    intro h0; unfold RatQ.val at this; rw [h0] at this; simp at this
  refine ⟨hlo_pos, hhi_pos, h2a, ?_, hinvA, hinvB, ?_, ?_, ?_, ?_⟩
  · rw [RatQ.add_val (RatQ.add_wf _ _) (RatQ.add_wf _ _),
        RatQ.add_val (RatQ.div_wf _ _) (RatQ.div_wf _ _),
        RatQ.div_val (RatQ.add_wf _ _) hwLo_wf (hnum_ne hwLo),
        RatQ.div_val (RatQ.add_wf _ _) hwHi_wf (hnum_ne hwHi),
        RatQ.add_val (RatQ.div_wf _ _) (RatQ.div_wf _ _),
        RatQ.add_val (RatQ.div_wf _ _) (RatQ.div_wf _ _),
        RatQ.add_val (RatQ.add_wf _ _) (RatQ.div_wf _ _),
        RatQ.add_val (RatQ.div_wf _ _) (RatQ.sub_wf _ _),
        RatQ.div_val (RatQ.mul_wf _ _) hwLo_wf (hnum_ne hwLo),
        RatQ.mul_val hlo_wf (RatQ.sub_wf _ _),
        RatQ.sub_val (RatQ.mul_wf _ _) (RatQ.mul_wf _ _),
        RatQ.sub_val (RatQ.mul_wf _ _) (RatQ.mul_wf _ _),
        RatQ.div_val (RatQ.mul_wf _ _) hwHi_wf (hnum_ne hwHi),
        RatQ.mul_val hhi_wf (RatQ.sub_wf _ _),
        RatQ.sub_val (RatQ.mul_wf _ _) (RatQ.mul_wf _ _),
        RatQ.mul_val (RatQ.div_wf _ _) (RatQ.div_wf _ _),
        RatQ.mul_val (RatQ.div_wf _ _) (RatQ.div_wf _ _),
        RatQ.mul_val (RatQ.div_wf _ _) (RatQ.div_wf _ _),
        RatQ.mul_val (RatQ.div_wf _ _) (RatQ.div_wf _ _),
        hinvLo, hinvA, hinvB, hinvHi, hlo_val, hhi_val]
    field_simp [(show a.val - wLo.val ≠ 0 by linarith), ha_pos.ne', hb_pos.ne',
      hwLo_pos.ne', hwHi_pos.ne', (show b.val + wHi.val ≠ 0 by linarith)]
  · rw [RatQ.sub_val (RatQ.div_wf _ _) (RatQ.div_wf _ _), hinvA, hinvB]
  · rw [RatQ.div_val (RatQ.ofNat_wf 2) hwLolo_wf hwLolo_ne, RatQ.ofNat_val, hwLolo_val, hlo_val]; norm_num
  · rw [RatQ.mul_val (RatQ.ofNat_wf 2) (RatQ.div_wf _ _), RatQ.ofNat_val,
        RatQ.div_val hhi_wf hwHib2_wf hwHib2_ne, hhi_val, hwHib2_val]; norm_num; ring
  · rw [RatQ.mul_val (RatQ.ofNat_wf 2) (RatQ.mul_wf _ _), RatQ.ofNat_val,
        RatQ.mul_val (RatQ.div_wf _ _) (RatQ.div_wf _ _), hinvA]; norm_num; ring


end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
