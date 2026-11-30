import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwBinData
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveSound
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of All 5 Switched Braun Prime Grids (`SwBinValidSound.lean`)

Certifies `SwBinFullValid` (extending `SwBin18Valid` with exact/GRH count upper bounds)
for EVERY bin of ALL 5 switched Braun grids in `SwBinData.olean` (`si = 16, 8, 4, 2, 1`,
covering `1..282`, `1..600`, `1..455`, `1..587`, `1..1199`) under pure
`CitedPremises.UpstreamGRHPremise`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

/-- Strengthened switched prime-bin validity: `SwBin18Valid` plus exact/GRH prime-count upper bounds
    needed by `runSwWeightedDp18Of` / `runSwMomLoop` (`σ = 0`). -/
structure SwBinFullValid (stepInv j : ℕ) (b : SwBin18) : Prop where
  binValid : SwBin18Valid stepInv j b
  exactCount_eq : 0 < b.exactCount → (swBinPrimes stepInv j).card = b.exactCount
  restCount_nn : 0 ≤ b.restCountSci.mant
  restCount_ge : (((swBinPrimes stepInv j) \ b.small.toFinset).card : ℝ) ≤
    b.restCountSci.val

/-! ## Helper Arithmetic Lemmas -/

private lemma le_ceilDivN_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivN a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold ceilDivN
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv; lia
  exact_mod_cast h1

private lemma nat_div_real_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma int_ediv_real_le (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h : (a / b) * b ≤ a := by
    have h1 := Int.mul_ediv_add_emod a b
    have h2 : 0 ≤ a % b := Int.emod_nonneg a (by lia)
    rw [Int.mul_comm] at h1; lia
  exact_mod_cast h

private lemma le_ceilDiv_real_sw (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have h : a ≤ ceilDiv a b * b := by
    unfold ceilDiv
    cases a with
    | ofNat nn =>
      cases b with
      | ofNat dd =>
        cases dd with
        | zero => lia
        | succ d =>
          change Int.ofNat nn ≤ Int.ofNat ((nn + d) / (d + 1)) * Int.ofNat (d + 1)
          have hdiv := Nat.div_add_mod (nn + d) (d + 1)
          have hmod := Nat.mod_lt (nn + d) (Nat.succ_pos d)
          have hle : nn ≤ (nn + d) / (d + 1) * (d + 1) := by rw [Nat.mul_comm] at hdiv; lia
          exact Int.ofNat_le.mpr hle
      | negSucc _ => lia
    | negSucc nn =>
      have h1 := Int.mul_ediv_add_emod (-(Int.negSucc nn)) b
      have h2 : 0 ≤ (-(Int.negSucc nn)) % b := Int.emod_nonneg _ (by lia)
      rw [Int.mul_comm] at h1
      have h3 : -(-(Int.negSucc nn) / b) * b = -((-(Int.negSucc nn) / b) * b) := by ring
      rw [h3]; lia
  exact_mod_cast h

private lemma ceilDiv_nonneg_sw {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ ceilDiv a b := by
  have hR := le_ceilDiv_real_sw a b hb
  have hnn : (0 : ℝ) ≤ (ceilDiv a b : ℝ) :=
    (div_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb.le)).trans hR
  exact_mod_cast hnn

private lemma normSci20_ge_sw (m : ℕ) (e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ (e - 20) ≤ ((normSci20 m e).1 : ℝ) * (10 : ℝ) ^ ((normSci20 m e).2 - 20) := by
  unfold normSci20
  split_ifs with h
  · have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hcd : (m : ℝ) / (10 : ℝ) ≤ (ceilDivN m 10 : ℝ) := by
      simpa using le_ceilDivN_real m 10 (by decide)
    have hmul := mul_le_mul_of_nonneg_right hcd (zpow_pos h10 (e - 20 + 1)).le
    have hlhs : (m : ℝ) / (10 : ℝ) * (10 : ℝ) ^ (e - 20 + 1) = (m : ℝ) * (10 : ℝ) ^ (e - 20) := by
      rw [zpow_add_one₀ h10.ne']; ring
    rw [hlhs] at hmul
    have hexp : e + 1 - 20 = e - 20 + 1 := by lia
    simpa only [hexp] using hmul
  · exact le_rfl

private lemma M28N_eq_SW28 : (M28N : ℝ) = (SW28 : ℝ) := by unfold M28N SW28; norm_num
private lemma SW28_pos_real : (0 : ℝ) < (SW28 : ℝ) := by unfold SW28; norm_num
private lemma SW28_eq_PREC20_mul : (SW28 : ℝ) = (PREC20 : ℝ) * (100000000 : ℝ) := by
  unfold SW28 PREC20; norm_num

private lemma swBinPrimes_eq_oddPrimesInBin (stepInv j : ℕ) (_hsi : 0 < stepInv) (hj : 1 ≤ j) :
    swBinPrimes stepInv j = oddPrimesInBin (binLo stepInv j) (binHi stepInv j) := by
  ext p
  simp only [swBinPrimes, oddPrimesInBin, oddPrimesIoc, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc,
    binLo, binHi]
  constructor
  · rintro ⟨hlt, hpr, hp3, hgt⟩
    refine ⟨⟨?_, Nat.lt_succ_iff.mp hlt⟩, hpr, hp3⟩
    by_cases hj1 : j ≤ 1
    · have hj_eq : j = 1 := by lia
      subst hj_eq
      simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.exp_zero, Nat.floor_one]; lia
    · simp only [hj1, ↓reduceIte] at hgt
      by_contra hle; push Not at hle
      have h1 : (p : ℝ) ≤ (Nat.floor (Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ))) : ℝ) := by exact_mod_cast hle
      have h2 := Nat.floor_le (Real.exp_pos (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ))).le
      linarith
  · rintro ⟨⟨hgt, hle⟩, hpr, hp3⟩
    refine ⟨Nat.lt_succ_iff.mpr hle, hpr, hp3, ?_⟩
    by_cases hj1 : j ≤ 1
    · simp only [hj1, ↓reduceIte]; exact_mod_cast (show 2 < p by lia)
    · simp only [hj1, ↓reduceIte]
      have hlt_fl : Nat.floor (Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ))) + 1 ≤ p := hgt
      have h1 := Nat.lt_floor_add_one (Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)))
      have h2 : (Nat.floor (Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ))) + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt_fl
      linarith

/-! ## Part 1: Exact + Quad (`u ≤ 19`) Soundness -/

private lemma evalShardRange_go_len :
    ∀ (f s : ℕ), (evalShardRange.go s f).length = f
  | 0, _ => rfl
  | f + 1, s => by simp [evalShardRange.go, evalShardRange_go_len f (s + 1)]

private lemma evalShardRange_go_getElem :
    ∀ (f s t : ℕ), t < f → (evalShardRange.go s f)[t]? = some (certElemBin (s + t))
  | 0, _, _, ht => by lia
  | f + 1, s, 0, _ => by simp [evalShardRange.go]
  | f + 1, s, t + 1, ht => by
    simp only [evalShardRange.go, List.getElem?_cons_succ]
    rw [evalShardRange_go_getElem f (s + 1) t (by lia)]
    congr 2; lia

private lemma allShardSummaries_getD_eq {q : ℕ} (hq1 : 1 ≤ q) (hq304 : q ≤ 304) :
    allShardSummaries.getD (q - 1) emptySummary = certElemBin q := by
  have h1 : allShardSummaries = evalShardRange 1 304 := evalShardRange_1_304.symm
  rw [h1, evalShardRange]
  simp only [show ¬ (304 < 1) by decide, ↓reduceIte, show 304 - 1 + 1 = 304 by decide]
  have hg := evalShardRange_go_getElem 304 1 (q - 1) (by lia)
  have hqeq : 1 + (q - 1) = q := by lia
  rw [hqeq] at hg
  rw [List.getD_eq_getElem?_getD, hg]; rfl

private lemma allShardSummaries_sLo_nn {q : ℕ} (hq1 : 1 ≤ q) (hq304 : q ≤ 304) :
    0 ≤ (allShardSummaries.getD (q - 1) emptySummary).sLo := by
  have hlen : allShardSummaries.length = 304 := by
    rw [← evalShardRange_1_304, evalShardRange]
    simp only [show ¬ (304 < 1) by decide, ↓reduceIte, show 304 - 1 + 1 = 304 by decide]
    exact evalShardRange_go_len 304 1
  have hlt : q - 1 < allShardSummaries.length := by lia
  have hmem : allShardSummaries.getD (q - 1) emptySummary ∈ allShardSummaries := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  have hall := List.all_eq_true.mp allShardSummaries_sLo_nonneg _ hmem
  rwa [bleInt_eq, decide_eq_true_eq] at hall

private lemma swBinPrimes_16_eq_oddPrimesIoc {q : ℕ} (hq1 : 1 ≤ q) (hq304 : q ≤ 304) :
    swBinPrimes 16 q = oddPrimesIoc (eps16 (q - 1)) (eps16 q) := by
  rw [swBinPrimes_eq_oddPrimesInBin 16 q (by decide) hq1]
  unfold oddPrimesInBin binLo binHi
  rw [eps16_eq_floor_exp (by lia : q - 1 ≤ 304), eps16_eq_floor_exp hq304]
  rfl

private lemma mul_sub_one_add {j gsz : ℕ} (hj1 : 1 ≤ j) : (j - 1) * gsz + gsz = j * gsz := by
  cases j with
  | zero => lia
  | succ m => simp [Nat.succ_mul]

private lemma swBinPrimes_partition_16 {si j : ℕ}
    (hsi : si = 16 ∨ si = 8 ∨ si = 4 ∨ si = 2 ∨ si = 1) (hj1 : 1 ≤ j) :
    let gsz := 16 / si
    let j0 := (j - 1) * gsz + 1
    swBinPrimes si j = (Finset.Ico j0 (j0 + gsz)).biUnion (swBinPrimes 16) := by
  intro gsz j0
  have hsi_pos : 0 < si := by rcases hsi with rfl | rfl | rfl | rfl | rfl <;> decide
  have hgsz_pos : 0 < gsz := by rcases hsi with rfl | rfl | rfl | rfl | rfl <;> decide
  have hprod : si * gsz = 16 := by rcases hsi with rfl | rfl | rfl | rfl | rfl <;> decide
  have hprodR : (si : ℝ) * (gsz : ℝ) = ((16 : ℕ) : ℝ) := by exact_mod_cast hprod
  have hsiR : (0 : ℝ) < (si : ℝ) := Nat.cast_pos.mpr hsi_pos
  have hgszR : (0 : ℝ) < (gsz : ℝ) := Nat.cast_pos.mpr hgsz_pos
  have hmul : (j - 1) * gsz + gsz = j * gsz := mul_sub_one_add hj1
  have hEqIcc : Finset.Ico j0 (j0 + gsz) = Finset.Icc ((j - 1) * gsz + 1) (j * gsz) := by
    ext q; simp only [Finset.mem_Ico, Finset.mem_Icc, j0]; lia
  rw [hEqIcc, ← oddPrimes_Ioc_eq_biUnion_swBinPrimes (by decide : 0 < 16) (Nat.mul_le_mul_right gsz (Nat.sub_le j 1))]
  ext p
  simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range]
  have hhi_eq : ((j * gsz : ℕ) : ℝ) / ((16 : ℕ) : ℝ) = (j : ℝ) / (si : ℝ) := by
    rw [← hprodR]; push_cast; field_simp [hsiR.ne', hgszR.ne']
  have hlo_eq : (((j - 1) * gsz : ℕ) : ℝ) / ((16 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) / (si : ℝ) := by
    rw [← hprodR]; push_cast; field_simp [hsiR.ne', hgszR.ne']
  have hz_iff : (j - 1) * gsz = 0 ↔ j ≤ 1 := by
    constructor
    · intro h; rcases Nat.mul_eq_zero.mp h with h1 | h2 <;> lia
    · intro h; have : j - 1 = 0 := by lia
      rw [this, Nat.zero_mul]
  rw [hhi_eq, hlo_eq]
  by_cases hj_le : j ≤ 1
  · have h0 : (j - 1) * gsz = 0 := hz_iff.mpr hj_le
    simp only [hj_le, h0, ↓reduceIte]
  · have h0 : (j - 1) * gsz ≠ 0 := fun h => hj_le (hz_iff.mp h)
    simp only [hj_le, h0, ↓reduceIte]

private lemma swBinPrimes_16_pairwiseDisjoint (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q) :
    (S : Set ℕ).PairwiseDisjoint (swBinPrimes 16) := by
  intro q1 hq1 q2 hq2 hne
  have h1pos : 1 ≤ q1 := hS q1 (Finset.mem_coe.mp hq1)
  have h2pos : 1 ≤ q2 := hS q2 (Finset.mem_coe.mp hq2)
  change Disjoint (swBinPrimes 16 q1) (swBinPrimes 16 q2)
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
    have h2 := (Finset.mem_filter.mp hp2).2.2.2
    have hq2_gt1 : ¬ q2 ≤ 1 := by lia
    simp only [hq2_gt1, ↓reduceIte] at h2
    have hp_le : (p : ℝ) ≤ Real.exp ((q1 : ℝ) / ((16 : ℕ) : ℝ)) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp h1)).trans (Nat.floor_le (Real.exp_pos _).le)
    have hexp : Real.exp ((q1 : ℝ) / ((16 : ℕ) : ℝ)) ≤ Real.exp (((q2 - 1 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (show q1 ≤ q2 - 1 by lia)) (by norm_num))
    linarith
  · have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp2).1
    have h2 := (Finset.mem_filter.mp hp1).2.2.2
    have hq1_gt1 : ¬ q1 ≤ 1 := by lia
    simp only [hq1_gt1, ↓reduceIte] at h2
    have hp_le : (p : ℝ) ≤ Real.exp ((q2 : ℝ) / ((16 : ℕ) : ℝ)) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp h1)).trans (Nat.floor_le (Real.exp_pos _).le)
    have hexp : Real.exp ((q2 : ℝ) / ((16 : ℕ) : ℝ)) ≤ Real.exp (((q1 - 1 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (show q2 ≤ q1 - 1 by lia)) (by norm_num))
    linarith

private lemma aggExactQuadRange_valid :
    ∀ (f q0 cnt0 : ℕ) (mHi0 sLo0 sHi0 : ℤ),
      1 ≤ q0 → q0 + f - 1 ≤ 304 →
      0 ≤ sLo0 → 0 ≤ sHi0 →
      (let res := aggExactQuadRange f q0 cnt0 mHi0 sLo0 sHi0
       let U := (Finset.Ico q0 (q0 + f)).biUnion (swBinPrimes 16)
       res.1 = cnt0 + U.card ∧
       (mHi0 : ℝ) / (SW28 : ℝ) + ∑ p ∈ U, (1 : ℝ) / ((p : ℝ) - 1) ≤ (res.2.1 : ℝ) / (SW28 : ℝ) ∧
       0 ≤ res.2.2.1 ∧
       (res.2.2.1 : ℝ) / (SW28 : ℝ) ≤ ((sLo0 : ℝ) / (SW28 : ℝ)) * ∏ p ∈ U, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ∧
       0 ≤ res.2.2.2 ∧
       ((sHi0 : ℝ) / (SW28 : ℝ)) * ∏ p ∈ U, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ (res.2.2.2 : ℝ) / (SW28 : ℝ))
  | 0, q0, cnt0, mHi0, sLo0, sHi0, _, _, hsLo0, hsHi0 => by
    simp [aggExactQuadRange, hsLo0, hsHi0]
  | f + 1, q0, cnt0, mHi0, sLo0, sHi0, hq0, hqhi, hsLo0, hsHi0 => by
    have hq304 : q0 ≤ 304 := by lia
    have hS_pos := SW28_pos_real
    have hS_int : (0 : ℤ) < SW28 := by unfold SW28; decide
    have hP_pos : (0 : ℝ) < (PREC20 : ℝ) := by unfold PREC20; norm_num
    have hEq := allShardSummaries_getD_eq hq0 hq304
    have hv := certElemBin_valid hq0 hq304
    have hsLo_q_nn : 0 ≤ (allShardSummaries.getD (q0 - 1) emptySummary).sLo := allShardSummaries_sLo_nn hq0 hq304
    rw [hEq] at hsLo_q_nn
    have hbin_eq := swBinPrimes_16_eq_oddPrimesIoc hq0 hq304
    have hprod_nn : 0 ≤ ∏ p ∈ swBinPrimes 16 q0, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
      have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hsHi_q_nn : 0 ≤ (certElemBin q0).sHi := by
      have h1 := hv.sHi_ge
      rw [← hbin_eq] at h1
      have h2 : (0 : ℝ) ≤ ((certElemBin q0).sHi : ℝ) / (PREC20 : ℝ) := hprod_nn.trans h1
      have h3 : (0 : ℝ) ≤ ((certElemBin q0).sHi : ℝ) := by
        have := mul_nonneg h2 hP_pos.le; rwa [div_mul_cancel₀ _ hP_pos.ne'] at this
      exact_mod_cast h3
    set es := allShardSummaries.getD (q0 - 1) emptySummary
    have hes_eq : es = certElemBin q0 := hEq
    set mq : ℤ := if 225 ≤ q0 then quadMassHi28Table q0 else es.mHi * 100000000
    set sLo1 : ℤ := mulSLo28 sLo0 (es.sLo * 100000000)
    set sHi1 : ℤ := mulSHi28 sHi0 (es.sHi * 100000000)
    have hsLo1_nn : 0 ≤ sLo1 := by
      unfold sLo1 mulSLo28; rw [hes_eq]
      exact Int.ediv_nonneg (mul_nonneg hsLo0 (mul_nonneg hsLo_q_nn (by decide))) hS_int.le
    have hsHi1_nn : 0 ≤ sHi1 := by
      unfold sHi1 mulSHi28; rw [hes_eq]
      exact ceilDiv_nonneg_sw (mul_nonneg hsHi0 (mul_nonneg hsHi_q_nn (by decide))) hS_int
    have ih := aggExactQuadRange_valid f (q0 + 1) (cnt0 + es.cnt) (mHi0 + mq) sLo1 sHi1
      (by lia) (by lia) hsLo1_nn hsHi1_nn
    have hIco : Finset.Ico q0 (q0 + (f + 1)) = insert q0 (Finset.Ico (q0 + 1) (q0 + 1 + f)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    have hdisj : Disjoint (swBinPrimes 16 q0) ((Finset.Ico (q0 + 1) (q0 + 1 + f)).biUnion (swBinPrimes 16)) := by
      rw [Finset.disjoint_biUnion_right]
      intro q hq
      have hq_mem : q ∈ Finset.Ico q0 (q0 + (f + 1)) := by
        simp only [Finset.mem_Ico] at hq ⊢; lia
      have hq0_mem : q0 ∈ Finset.Ico q0 (q0 + (f + 1)) := by
        simp only [Finset.mem_Ico]; lia
      have hne : q0 ≠ q := by simp only [Finset.mem_Ico] at hq; lia
      exact swBinPrimes_16_pairwiseDisjoint (Finset.Ico q0 (q0 + (f + 1))) (fun x hx => by simp only [Finset.mem_Ico] at hx; lia)
        (Finset.mem_coe.mpr hq0_mem) (Finset.mem_coe.mpr hq_mem) hne
    have hUeq : (Finset.Ico q0 (q0 + (f + 1))).biUnion (swBinPrimes 16) =
        swBinPrimes 16 q0 ∪ (Finset.Ico (q0 + 1) (q0 + 1 + f)).biUnion (swBinPrimes 16) := by
      rw [hIco, Finset.biUnion_insert]
    dsimp only [aggExactQuadRange] at ih ⊢
    obtain ⟨hcnt, hm, hsl_nn, hsl, hsh_nn, hsh⟩ := ih
    rw [hUeq]
    refine ⟨?_, ?_, hsl_nn, ?_, hsh_nn, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hcnt, hes_eq, hv.cnt_eq, hbin_eq]; lia
    · rw [Finset.sum_union hdisj]
      have hmq : ∑ p ∈ swBinPrimes 16 q0, (1 : ℝ) / ((p : ℝ) - 1) ≤ (mq : ℝ) / (SW28 : ℝ) := by
        dsimp only [mq]; split_ifs with h225
        · exact quadMassHi28Table_valid h225 hq304
        · rw [hes_eq, hbin_eq]
          have h1 := hv.mHi_ge
          push_cast; rw [SW28_eq_PREC20_mul]
          have : ((certElemBin q0).mHi : ℝ) * (100000000 : ℝ) / ((PREC20 : ℝ) * (100000000 : ℝ)) =
              ((certElemBin q0).mHi : ℝ) / (PREC20 : ℝ) := by field_simp
          rwa [this]
      have hadd : ((mHi0 + mq : ℤ) : ℝ) / (SW28 : ℝ) = (mHi0 : ℝ) / (SW28 : ℝ) + (mq : ℝ) / (SW28 : ℝ) := by
        push_cast; rw [add_div]
      linarith [hm, hmq, hadd]
    · rw [Finset.prod_union hdisj]
      have hprod_rest_nn : 0 ≤ ∏ p ∈ (Finset.Ico (q0 + 1) (q0 + 1 + f)).biUnion (swBinPrimes 16),
          (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
        refine Finset.prod_nonneg fun p hp => ?_
        obtain ⟨q, _, hpq⟩ := Finset.mem_biUnion.mp hp
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpq).2.2.1
        have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have hsl1_le : (sLo1 : ℝ) / (SW28 : ℝ) ≤
          ((sLo0 : ℝ) / (SW28 : ℝ)) * ∏ p ∈ swBinPrimes 16 q0, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
        have h1 : (sLo1 : ℝ) ≤ ((sLo0 : ℝ) * (((es.sLo : ℝ) * (100000000 : ℝ)))) / (SW28 : ℝ) := by
          unfold sLo1 mulSLo28
          have hdiv := int_ediv_real_le (sLo0 * (es.sLo * 100000000)) SW28 hS_int
          push_cast at hdiv; exact hdiv
        have h2 : (sLo1 : ℝ) / (SW28 : ℝ) ≤
            ((sLo0 : ℝ) / (SW28 : ℝ)) * ((es.sLo : ℝ) / (PREC20 : ℝ)) := by
          calc (sLo1 : ℝ) / (SW28 : ℝ)
              ≤ (((sLo0 : ℝ) * ((es.sLo : ℝ) * (100000000 : ℝ))) / (SW28 : ℝ)) / (SW28 : ℝ) :=
                div_le_div_of_nonneg_right h1 hS_pos.le
            _ = ((sLo0 : ℝ) / (SW28 : ℝ)) * ((es.sLo : ℝ) / (PREC20 : ℝ)) := by
                rw [SW28_eq_PREC20_mul]; field_simp [hP_pos.ne']
        have h3 : (es.sLo : ℝ) / (PREC20 : ℝ) ≤ ∏ p ∈ swBinPrimes 16 q0, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
          rw [hes_eq, hbin_eq]; exact hv.sLo_le
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (div_nonneg (by exact_mod_cast hsLo0) hS_pos.le))
      calc _ ≤ ((sLo1 : ℝ) / (SW28 : ℝ)) * _ := hsl
        _ ≤ (((sLo0 : ℝ) / (SW28 : ℝ)) * _) * _ := mul_le_mul_of_nonneg_right hsl1_le hprod_rest_nn
        _ = _ := by ring
    · rw [Finset.prod_union hdisj]
      have hprod_rest_nn : 0 ≤ ∏ p ∈ (Finset.Ico (q0 + 1) (q0 + 1 + f)).biUnion (swBinPrimes 16),
          (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
        refine Finset.prod_nonneg fun p hp => ?_
        obtain ⟨q, _, hpq⟩ := Finset.mem_biUnion.mp hp
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpq).2.2.1
        have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have hsh1_ge : ((sHi0 : ℝ) / (SW28 : ℝ)) * ∏ p ∈ swBinPrimes 16 q0, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
          (sHi1 : ℝ) / (SW28 : ℝ) := by
        have h1 : ((sHi0 : ℝ) * ((es.sHi : ℝ) * (100000000 : ℝ))) / (SW28 : ℝ) ≤ (sHi1 : ℝ) := by
          unfold sHi1 mulSHi28
          have hcd := le_ceilDiv_real_sw (sHi0 * (es.sHi * 100000000)) SW28 hS_int
          push_cast at hcd; exact hcd
        have h2 : ((sHi0 : ℝ) / (SW28 : ℝ)) * ((es.sHi : ℝ) / (PREC20 : ℝ)) ≤ (sHi1 : ℝ) / (SW28 : ℝ) := by
          calc ((sHi0 : ℝ) / (SW28 : ℝ)) * ((es.sHi : ℝ) / (PREC20 : ℝ))
              = (((sHi0 : ℝ) * ((es.sHi : ℝ) * (100000000 : ℝ))) / (SW28 : ℝ)) / (SW28 : ℝ) := by
                rw [SW28_eq_PREC20_mul]; field_simp [hP_pos.ne']
            _ ≤ (sHi1 : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right h1 hS_pos.le
        have h3 : ∏ p ∈ swBinPrimes 16 q0, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ (es.sHi : ℝ) / (PREC20 : ℝ) := by
          rw [hes_eq, hbin_eq]; exact hv.sHi_ge
        exact (mul_le_mul_of_nonneg_left h3 (div_nonneg (by exact_mod_cast hsHi0) hS_pos.le)).trans h2
      calc _ = (((sHi0 : ℝ) / (SW28 : ℝ)) * _) * _ := by ring
        _ ≤ ((sHi1 : ℝ) / (SW28 : ℝ)) * _ := mul_le_mul_of_nonneg_right hsh1_ge hprod_rest_nn
        _ ≤ _ := hsh

private lemma checkSmallPrimesInBin_go_sound {hiLim : ℕ} :
    ∀ (prev : ℕ) (ps : List ℕ),
      checkSmallPrimesInBin.go hiLim prev ps = true →
      ps.Nodup ∧ ∀ p ∈ ps, prev < p ∧ p ≤ hiLim ∧ p.Prime
  | _, [], _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | prev, p :: rest, h => by
    simp only [checkSmallPrimesInBin.go, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hlt, hle⟩, hpr⟩, hrest⟩
    obtain ⟨hnd, hmem⟩ := checkSmallPrimesInBin_go_sound p rest hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hp => by linarith [(hmem p hp).1], hnd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hlt, hle, isSmallPrime_sound hpr⟩
    · obtain ⟨h1, h2, h3⟩ := hmem x hx'
      exact ⟨by lia, h2, h3⟩

private lemma checkSmallPrimesInBin_sound {si j : ℕ} {ps : List ℕ}
    (hsi : si = 16 ∨ si = 8 ∨ si = 4 ∨ si = 2 ∨ si = 1) (hj1 : 1 ≤ j) (hjb : j * (16 / si) ≤ 304)
    (hchk : checkSmallPrimesInBin si j ps = true) :
    ps.Nodup ∧ ∀ p ∈ ps, p ∈ swBinPrimes si j := by
  have hsi_pos : 0 < si := by rcases hsi with rfl | rfl | rfl | rfl | rfl <;> decide
  have hgsz_pos : 0 < 16 / si := by rcases hsi with rfl | rfl | rfl | rfl | rfl <;> decide
  have hprod : si * (16 / si) = 16 := by rcases hsi with rfl | rfl | rfl | rfl | rfl <;> decide
  have hprodR : (si : ℝ) * ((16 / si : ℕ) : ℝ) = 16 := by exact_mod_cast hprod
  have hsiR : (0 : ℝ) < (si : ℝ) := Nat.cast_pos.mpr hsi_pos
  have hgszR : (0 : ℝ) < ((16 / si : ℕ) : ℝ) := Nat.cast_pos.mpr hgsz_pos
  unfold checkSmallPrimesInBin at hchk
  obtain ⟨hnd, hall⟩ := checkSmallPrimesInBin_go_sound _ ps hchk
  refine ⟨hnd, fun p hp => ?_⟩
  obtain ⟨hgt, hle, hpr⟩ := hall p hp
  have hp3 : 3 ≤ p := by have := le_max_left 2 (if j ≤ 1 then 2 else eps16 ((j - 1) * (16 / si))); lia
  have hhi_eq : ((j * (16 / si) : ℕ) : ℝ) / (16 : ℝ) = (j : ℝ) / (si : ℝ) := by
    rw [← hprodR]; push_cast; field_simp [hsiR.ne', hgszR.ne']
  have hlo_eq : (((j - 1) * (16 / si) : ℕ) : ℝ) / (16 : ℝ) = ((j - 1 : ℕ) : ℝ) / (si : ℝ) := by
    rw [← hprodR]; push_cast; field_simp [hsiR.ne', hgszR.ne']
  rw [eps16_eq_floor_exp hjb, hhi_eq] at hle
  simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.lt_succ_iff.mpr hle, hpr, hp3, ?_⟩
  by_cases hj_le : j ≤ 1
  · simp only [hj_le, ↓reduceIte]; exact_mod_cast (show 2 < p by lia)
  · simp only [hj_le, ↓reduceIte]
    have hge_eps : eps16 ((j - 1) * (16 / si)) < p := by
      have h1 := le_max_right 2 (if j ≤ 1 then 2 else eps16 ((j - 1) * (16 / si)))
      simp only [hj_le, ↓reduceIte] at h1; lia
    have hqLo_le : (j - 1) * (16 / si) ≤ 304 := (Nat.mul_le_mul_right _ (Nat.sub_le j 1)).trans hjb
    rw [eps16_eq_floor_exp hqLo_le, hlo_eq] at hge_eps
    have hge_eps' := hge_eps
    have hfl := Nat.lt_floor_add_one (Real.exp (((j - 1 : ℕ) : ℝ) / (si : ℝ)))
    have hp_ge : (Nat.floor (Real.exp (((j - 1 : ℕ) : ℝ) / (si : ℝ))) + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge_eps'
    linarith

private lemma smallMassLo28_le :
    ∀ (ps : List ℕ) (acc : ℤ),
      ps.Nodup → (∀ p ∈ ps, 3 ≤ p) →
      ((ps.foldl (fun a p => a + SW28 / ((p - 1 : ℕ) : ℤ)) acc : ℤ) : ℝ) / (SW28 : ℝ) ≤
        (acc : ℝ) / (SW28 : ℝ) + ∑ p ∈ ps.toFinset, (1 : ℝ) / ((p : ℝ) - 1)
  | [], acc, _, _ => by simp
  | p :: rest, acc, hnd, hp3 => by
    rw [List.nodup_cons] at hnd
    have hp3_p : 3 ≤ p := hp3 p (List.mem_cons_self ..)
    have hpm1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by lia
    have hpm1R : (((p - 1 : ℕ) : ℤ) : ℝ) = (p : ℝ) - 1 := by
      rw [Int.cast_natCast, Nat.cast_sub (by lia), Nat.cast_one]
    have hdiv := int_ediv_real_le SW28 ((p - 1 : ℕ) : ℤ) hpm1_pos
    rw [hpm1R] at hdiv
    have hstep : ((SW28 / ((p - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (SW28 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
      calc _ ≤ ((SW28 : ℝ) / ((p : ℝ) - 1)) / (SW28 : ℝ) :=
            div_le_div_of_nonneg_right hdiv SW28_pos_real.le
        _ = (1 : ℝ) / ((p : ℝ) - 1) := by field_simp [SW28_pos_real.ne']
    have ih := smallMassLo28_le rest (acc + SW28 / ((p - 1 : ℕ) : ℤ)) hnd.2
      (fun q hq => hp3 q (List.mem_cons_of_mem _ hq))
    simp only [List.foldl_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hnd.1])]
    have hadd : ((acc + SW28 / ((p - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (SW28 : ℝ) =
        (acc : ℝ) / (SW28 : ℝ) + ((SW28 / ((p - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (SW28 : ℝ) := by
      push_cast; rw [add_div]
    linarith [ih, hstep, hadd]

private lemma checkSwBinExactQuad_valid {si j : ℕ} {b : SwBin18}
    (hsi : si = 16 ∨ si = 8 ∨ si = 4 ∨ si = 2 ∨ si = 1) (hj1 : 1 ≤ j) (hjb : j * (16 / si) ≤ 304)
    (hchk : checkSwBinExactQuad si j b = true) :
    SwBinFullValid si j b := by
  have hS_pos := SW28_pos_real
  have hS_nn : (0 : ℤ) ≤ SW28 := by unfold SW28; decide
  have hgsz_pos : 0 < 16 / si := by rcases hsi with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold checkSwBinExactQuad at hchk
  set gsz := 16 / si
  set j0 := (j - 1) * gsz + 1
  have hmul : (j - 1) * gsz + gsz = j * gsz := mul_sub_one_add hj1
  have hagg := aggExactQuadRange_valid gsz j0 0 0 SW28 SW28 (by lia) (by dsimp [j0]; lia) hS_nn hS_nn
  have hUeq := (swBinPrimes_partition_16 hsi hj1).symm
  change (Finset.Ico j0 (j0 + gsz)).biUnion (swBinPrimes 16) = swBinPrimes si j at hUeq
  rw [hUeq] at hagg
  set res := aggExactQuadRange gsz j0 0 0 SW28 SW28
  rcases hagg with ⟨hcnt_eq, hm_le, _, hsLo_le, _, hsHi_ge⟩
  simp only [Int.cast_zero, zero_div, zero_add, div_self hS_pos.ne', one_mul] at hcnt_eq hm_le hsLo_le hsHi_ge
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, bltInt_eq, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨_hlen_le, hsm_chk⟩, hex_eq⟩, hrc_eq⟩, hrm_eq⟩, hsl_eq⟩, hsh_eq⟩, hsl_pos⟩, hsh_nn⟩
  obtain ⟨hnd, hsub⟩ := checkSmallPrimesInBin_sound hsi hj1 hjb hsm_chk
  have hsub_fin : b.small.toFinset ⊆ swBinPrimes si j := fun p hp => hsub p (List.mem_toFinset.mp hp)
  have hcard_sm : b.small.toFinset.card = b.small.length := List.toFinset_card_of_nodup hnd
  have hcard_sdiff : ((swBinPrimes si j) \ b.small.toFinset).card = res.1 - b.small.length := by
    have hadd := Finset.card_sdiff_add_card_eq_card hsub_fin
    rw [hcard_sm, ← hcnt_eq] at hadd; lia
  have hrm_nn : 0 ≤ b.restMassHi28 := by
    rw [hrm_eq]; split_ifs with h1 h2
    · exact le_rfl
    · exact le_rfl
    · lia
  have hrm_ge : ∑ p ∈ (swBinPrimes si j) \ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) ≤
      (b.restMassHi28 : ℝ) / (SW28 : ℝ) := by
    rw [hrm_eq]; split_ifs with hrc0 hneg
    · have hcard0 : ((swBinPrimes si j) \ b.small.toFinset).card = 0 := by
        rw [hcard_sdiff]; exact hrc0
      rw [Finset.card_eq_zero.mp hcard0]; simp
    · have hsm_le := smallMassLo28_le b.small 0 hnd (fun p hp => (Finset.mem_filter.mp (hsub p hp)).2.2.1)
      simp only [Int.cast_zero, zero_div, zero_add] at hsm_le
      have hsdiff_sum : ∑ p ∈ (swBinPrimes si j) \ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) +
          ∑ p ∈ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) =
          ∑ p ∈ swBinPrimes si j, (1 : ℝ) / ((p : ℝ) - 1) := Finset.sum_sdiff hsub_fin
      have hsubR : ((res.2.1 - smallMassLo28 b.small : ℤ) : ℝ) / (SW28 : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hneg) hS_pos
      unfold smallMassLo28 at hsubR
      push_cast at hsubR; rw [sub_div] at hsubR
      have hsum_nn : 0 ≤ ∑ p ∈ (swBinPrimes si j) \ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) := by
        refine Finset.sum_nonneg fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2.1
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      linarith
    · have hsm_le := smallMassLo28_le b.small 0 hnd (fun p hp => (Finset.mem_filter.mp (hsub p hp)).2.2.1)
      simp only [Int.cast_zero, zero_div, zero_add] at hsm_le
      have hsdiff_sum : ∑ p ∈ (swBinPrimes si j) \ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) +
          ∑ p ∈ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) =
          ∑ p ∈ swBinPrimes si j, (1 : ℝ) / ((p : ℝ) - 1) := Finset.sum_sdiff hsub_fin
      unfold smallMassLo28; push_cast; rw [sub_div]; linarith
  have hrc_mem : SwSci18.MemUpper (((swBinPrimes si j) \ b.small.toFinset).card : ℝ) b.restCountSci := by
    rw [hrc_eq, hcard_sdiff]
    split_ifs with h0
    · rw [h0]; exact SwSci18.zero_mem (by simp)
    · unfold SwSci18.ofNat; exact SwSci18.normPos_mem _ 0 (by simp [res, j0])
  exact {
    binValid := {
      survLo_pos := hsl_pos
      survLo_le := by rw [hsl_eq]; exact hsLo_le
      survHi_nn := hsh_nn
      survHi_ge := by rw [hsh_eq]; exact hsHi_ge
      small_nodup := hnd
      small_sub := hsub
      restMass_nn := hrm_nn
      restMass_ge := hrm_ge
    }
    exactCount_eq := fun _ => by rw [hex_eq, hcnt_eq]
    restCount_nn := hrc_mem.1
    restCount_ge := hrc_mem.2
  }

/-! ## Part 2: Mid-Range 28-Digit Pure-GRH Soundness (`19 < u ≤ 110`, Modular Lemmas!) -/

private lemma log_deg7_m28_ub {stepInv j : ℕ} (hs : 0 < stepInv) (hj : 2 ≤ j) :
    let k := j - 1
    let k2 := k * k; let k3 := k2 * k; let k4 := k2 * k2
    let k5 := k4 * k; let k6 := k3 * k3; let k7 := k6 * k
    Real.log (binHi stepInv j / binLo stepInv j) ≤
      (((ceilDivN M28N k : ℤ) - (M28N / (2 * k2) : ℤ) + (ceilDivN M28N (3 * k3) : ℤ) -
        (M28N / (4 * k4) : ℤ) + (ceilDivN M28N (5 * k5) : ℤ) - (M28N / (6 * k6) : ℤ) +
        (ceilDivN M28N (7 * k7) : ℤ) : ℤ) : ℝ) / (SW28 : ℝ) := by
  intro k k2 k3 k4 k5 k6 k7
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hM28_pos : (0 : ℝ) < (M28N : ℝ) := by rw [M28N_eq_SW28]; exact SW28_pos_real
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / (k : ℝ) := by
    unfold binHi binLo
    have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]; dsimp only [k] at hkR ⊢; field_simp [hkR.ne']
  rw [hlog_eq, ← M28N_eq_SW28, le_div_iff₀ hM28_pos]
  have ht := log_one_add_le_deg7 (t := 1 / (k : ℝ)) (by positivity)
  have h1 := le_ceilDivN_real M28N k hk_pos
  have h2 := int_ediv_real_le (M28N : ℤ) (2 * (k2 : ℤ)) (by positivity)
  have h3 := le_ceilDivN_real M28N (3 * k3) (by positivity)
  have h4 := int_ediv_real_le (M28N : ℤ) (4 * (k4 : ℤ)) (by positivity)
  have h5 := le_ceilDivN_real M28N (5 * k5) (by positivity)
  have h6 := int_ediv_real_le (M28N : ℤ) (6 * (k6 : ℤ)) (by positivity)
  have h7 := le_ceilDivN_real M28N (7 * k7) (by positivity)
  push_cast at h2 h4 h6
  have hpow : (1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3 -
      (1 / (k : ℝ)) ^ 4 / 4 + (1 / (k : ℝ)) ^ 5 / 5 - (1 / (k : ℝ)) ^ 6 / 6 +
      (1 / (k : ℝ)) ^ 7 / 7) * (M28N : ℝ) =
      (M28N : ℝ) / (k : ℝ) - (M28N : ℝ) / (2 * (k2 : ℝ)) +
      (M28N : ℝ) / ((3 * k3 : ℕ) : ℝ) - (M28N : ℝ) / (4 * (k4 : ℝ)) +
      (M28N : ℝ) / ((5 * k5 : ℕ) : ℝ) - (M28N : ℝ) / (6 * (k6 : ℝ)) +
      (M28N : ℝ) / ((7 * k7 : ℕ) : ℝ) := by
    dsimp [k2, k3, k4, k5, k6, k7]; push_cast; field_simp [hkR.ne']
  have hmul := mul_le_mul_of_nonneg_right ht hM28_pos.le
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  linarith only [hmul, hpow, h1, h2, h3, h4, h5, h6, h7]

private lemma mid28_count_mem (hPsi : PsiSchoenfeldBound19)
    {stepInv j mantV em2v omHi em2Hi : ℕ} {e10V : ℤ}
    (hs : 0 < stepInv) (hlo : 19 ≤ binLo stepInv j)
    (hExpV : Real.exp (binHi stepInv j) ≤ (mantV : ℝ) * (10 : ℝ) ^ (e10V - 20))
    (hEm2v : Real.exp (-(binHi stepInv j / 2)) ≤ (em2v : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hEm2Hi : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ (em2Hi : ℝ) / (M20 : ℝ)) :
    let k := j - 1
    let cntErr20 := ceilDivN (199 * em2v * (j * j * M20 + k * k * em2Hi)) (5000 * stepInv * stepInv * M20)
    let cMant := ceilDivN (mantV * (omHi + cntErr20) * stepInv) (M20 * k)
    SwSci18.MemUpper ((swBinPrimes stepInv j).card : ℝ) (SwSci18.normPos (cMant : ℤ) (e10V - 20)) := by
  intro k cntErr20 cMant
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
  have hdiff : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binHi binLo; rw [hj_cast]; field_simp [hsR.ne']; ring
  rw [swBinPrimes_eq_oddPrimesInBin stepInv j hs (by lia)]
  have hcnt := oddPrimeBinCount_le_of_psi hPsi hlo (binLo_le_binHi stepInv j)
  have hcntErr : (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
      (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ))))) ≤
      (cntErr20 : ℝ) / (M20 : ℝ) := by
    have hinner : binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
        ((j * j * M20 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M20 : ℝ)) := by
      unfold binHi binLo
      have h1 := mul_le_mul_of_nonneg_left hEm2Hi (sq_nonneg ((k : ℝ) / (stepInv : ℝ)))
      calc ((j : ℝ) / (stepInv : ℝ)) ^ 2 + ((k : ℝ) / (stepInv : ℝ)) ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ))))
          ≤ ((j : ℝ) / (stepInv : ℝ)) ^ 2 + ((k : ℝ) / (stepInv : ℝ)) ^ 2 * ((em2Hi : ℝ) / (M20 : ℝ)) := by linarith
        _ = ((j * j * M20 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M20 : ℝ)) := by
            push_cast; field_simp [hsR.ne', hM20_pos.ne']
    have hmul := mul_le_mul hEm2v hinner (by positivity) (by positivity)
    have hcd := le_ceilDivN_real (199 * em2v * (j * j * M20 + k * k * em2Hi)) (5000 * stepInv * stepInv * M20) (by positivity)
    calc _ ≤ (199 / 5000 : ℝ) * (((em2v : ℝ) / (M20 : ℝ)) *
            (((j * j * M20 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M20 : ℝ)))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (((199 * em2v * (j * j * M20 + k * k * em2Hi) : ℕ) : ℝ) / ((5000 * stepInv * stepInv * M20 : ℕ) : ℝ)) / (M20 : ℝ) := by
          push_cast; field_simp [hsR.ne', hM20_pos.ne']
      _ ≤ (cntErr20 : ℝ) / (M20 : ℝ) := div_le_div_of_nonneg_right hcd hM20_pos.le
  rw [hdiff, show 1 / (stepInv : ℝ) / 2 = 1 / (2 * (stepInv : ℝ)) by ring] at hcnt
  have hfac : (1 - Real.exp (-(1 / (stepInv : ℝ)))) +
      (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
        (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ))))) ≤
      ((omHi + cntErr20 : ℕ) : ℝ) / (M20 : ℝ) := by
    push_cast; rw [add_div]; linarith
  have hcd := le_ceilDivN_real (mantV * (omHi + cntErr20) * stepInv) (M20 * k) (by positivity)
  have hbound : (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) ≤ (cMant : ℝ) * (10 : ℝ) ^ (e10V - 20) := by
    calc (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ)
        ≤ Real.exp (binHi stepInv j) * ((1 - Real.exp (-(1 / (stepInv : ℝ)))) +
            (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
              (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))))) / binLo stepInv j := hcnt
      _ ≤ Real.exp (binHi stepInv j) * (((omHi + cntErr20 : ℕ) : ℝ) / (M20 : ℝ)) / binLo stepInv j :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le) (by linarith)
      _ ≤ ((mantV : ℝ) * (10 : ℝ) ^ (e10V - 20)) * (((omHi + cntErr20 : ℕ) : ℝ) / (M20 : ℝ)) / binLo stepInv j :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExpV (by positivity)) (by linarith)
      _ = (((mantV * (omHi + cntErr20) * stepInv : ℕ) : ℝ) / ((M20 * k : ℕ) : ℝ)) * (10 : ℝ) ^ (e10V - 20) := by
          unfold binLo; dsimp only [k] at hkR ⊢; push_cast; field_simp [hsR.ne', hM20_pos.ne', hkR.ne']
      _ ≤ (cMant : ℝ) * (10 : ℝ) ^ (e10V - 20) :=
          mul_le_mul_of_nonneg_right hcd (zpow_pos (by norm_num : (0 : ℝ) < 10) _).le
  exact SwSci18.normPos_mem (cMant : ℤ) (e10V - 20) (by simpa [oddPrimeBinCount] using hbound)

private lemma mid28_errPsi_bd {stepInv j em2u em2Lo : ℕ}
    (hs : 0 < stepInv) (hlo : 19 ≤ binLo stepInv j)
    (hEm2u : Real.exp (-(binLo stepInv j / 2)) ≤ (em2u : ℝ) / (M20 : ℝ))
    (hEm2Lo : (em2Lo : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ))))) :
    let k := j - 1
    let aNum := (3 * k + 6 * stepInv) * M20 - (j + 6 * stepInv) * em2Lo
    let errPsi28 := ceilDivN (199 * em2u * aNum * 100000000) (5000 * stepInv * M20)
    (199 / 5000 : ℝ) * ((3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
      (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2))) ≤ (errPsi28 : ℝ) / (SW28 : ℝ) := by
  intro k aNum errPsi28
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hS_pos := SW28_pos_real
  have hM28_eq : (M28N : ℝ) = (M20 : ℝ) * (100000000 : ℝ) := by unfold M28N M20; norm_num
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
  have hexp_le1 : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [show (0 : ℝ) ≤ 1 / (2 * (stepInv : ℝ)) by positivity]
  have hem2Lo_le_M20 : em2Lo ≤ M20 := by
    have h2 : (em2Lo : ℝ) / (M20 : ℝ) ≤ 1 := hEm2Lo.trans hexp_le1
    rw [div_le_one hM20_pos] at h2; exact_mod_cast h2
  have hexp_split : Real.exp (-(binHi stepInv j / 2)) =
      Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
    rw [← Real.exp_add]; congr 1; unfold binLo binHi; rw [hj_cast]; ring
  have ha_ge : (j + 6 * stepInv) * em2Lo ≤ (3 * k + 6 * stepInv) * M20 :=
    Nat.mul_le_mul (by dsimp [k]; lia) hem2Lo_le_M20
  have hdiff_le : (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
      (aNum : ℝ) / ((stepInv : ℝ) * (M20 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hEm2Lo (show (0 : ℝ) ≤ binHi stepInv j + 6 by linarith [binLo_le_binHi stepInv j])
    have haR : (aNum : ℝ) = ((3 * k + 6 * stepInv : ℕ) : ℝ) * (M20 : ℝ) - ((j + 6 * stepInv : ℕ) : ℝ) * (em2Lo : ℝ) := by
      dsimp [aNum]; rw [Nat.cast_sub ha_ge]; push_cast; ring
    rw [haR]; unfold binLo binHi at hmul ⊢
    have heq : (3 * ((k : ℝ) / (stepInv : ℝ)) + 6) - ((j : ℝ) / (stepInv : ℝ) + 6) * ((em2Lo : ℝ) / (M20 : ℝ)) =
        (((3 * k + 6 * stepInv : ℕ) : ℝ) * (M20 : ℝ) - ((j + 6 * stepInv : ℕ) : ℝ) * (em2Lo : ℝ)) / ((stepInv : ℝ) * (M20 : ℝ)) := by
      push_cast; field_simp [hsR.ne', hM20_pos.ne']
    dsimp only [k] at heq; rw [← heq]; linarith
  have hfac_nn : 0 ≤ (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
    have hstep1 : binHi stepInv j ≤ binLo stepInv j + 1 := by
      unfold binHi binLo; rw [hj_cast, add_div]; dsimp only [k]
      have : 1 / (stepInv : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs); linarith
    have hmul1 : (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ binHi stepInv j + 6 :=
      mul_le_of_le_one_right (by linarith [binLo_le_binHi stepInv j]) hexp_le1
    linarith
  have hprod_le : ((3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ))))) *
      Real.exp (-(binLo stepInv j / 2)) ≤ ((aNum : ℝ) / ((stepInv : ℝ) * (M20 : ℝ))) * ((em2u : ℝ) / (M20 : ℝ)) :=
    mul_le_mul hdiff_le hEm2u (Real.exp_pos _).le (by positivity)
  have hcd := le_ceilDivN_real (199 * em2u * aNum * 100000000) (5000 * stepInv * M20) (by positivity)
  calc (199 / 5000 : ℝ) * ((3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
          (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2)))
      = (199 / 5000 : ℝ) * (((3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ))))) *
          Real.exp (-(binLo stepInv j / 2))) := by rw [hexp_split]; ring
    _ ≤ (199 / 5000 : ℝ) * (((aNum : ℝ) / ((stepInv : ℝ) * (M20 : ℝ))) * ((em2u : ℝ) / (M20 : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_le (by norm_num)
    _ = (((199 * em2u * aNum * 100000000 : ℕ) : ℝ) / ((5000 * stepInv * M20 : ℕ) : ℝ)) / (SW28 : ℝ) := by
        rw [← M28N_eq_SW28, hM28_eq]; push_cast; field_simp [hsR.ne', hM20_pos.ne']
    _ ≤ (errPsi28 : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right hcd hS_pos.le

private lemma mid28_sLo_valid {stepInv j em2u errHi28 : ℕ}
    (hs : 0 < stepInv) (hlo : 19 ≤ binLo stepInv j)
    (hem2u_sq : Real.exp (-binLo stepInv j) ≤ ((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2))
    (hmass_log_err : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      Real.log (binHi stepInv j / binLo stepInv j) + (errHi28 : ℝ) / (SW28 : ℝ))
    (herrSLo_le : errHi28 + ceilDivN (3 * (em2u * em2u) * 100000000) M20 ≤ M28N) :
    let k := j - 1
    let errSLo28 := errHi28 + ceilDivN (3 * (em2u * em2u) * 100000000) M20
    let sLo28 : ℤ := ((k : ℤ) * ((M28N - errSLo28 : ℕ) : ℤ)) / (j : ℤ)
    (sLo28 : ℝ) / (SW28 : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
  intro k errSLo28 sLo28
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hS_pos := SW28_pos_real
  have hM28_eq : (M28N : ℝ) = (M20 : ℝ) * (100000000 : ℝ) := by unfold M28N M20; norm_num
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / (k : ℝ) := by
    unfold binHi binLo; rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]; dsimp only [k] at hkR ⊢; field_simp [hkR.ne']
  have hlo_exp := oddPrimeBinSurvival_ge_of_exp_lo (hi := binHi stepInv j) (by linarith : 1 ≤ binLo stepInv j)
  set m : ℝ := 1 / (Real.exp (binLo stepInv j) - 1)
  have heu_gt : (1000 : ℝ) < Real.exp (binLo stepInv j) := by
    linarith [exp_19_gt_178482300, Real.exp_le_exp.mpr hlo]
  have h1m_pos : 0 < 1 - m := by
    dsimp [m]; have : 1 / (Real.exp (binLo stepInv j) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  have hm_le : m / (1 - m) ≤ (3 / 2 : ℝ) * Real.exp (-binLo stepInv j) := by
    dsimp [m]
    have hne : Real.exp (binLo stepInv j) - 1 ≠ 0 := by linarith
    have hsub : 1 - 1 / (Real.exp (binLo stepInv j) - 1) = (Real.exp (binLo stepInv j) - 2) / (Real.exp (binLo stepInv j) - 1) := by
      field_simp [hne]; ring
    rw [hsub, div_div_div_cancel_right₀ hne, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (by linarith) (Real.exp_pos _)]
    linarith
  have hmass_le2 : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ 2 := by
    have hlog1 : Real.log (binHi stepInv j / binLo stepInv j) ≤ 1 := by
      rw [hlog_eq]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by
        have : 1 / (k : ℝ) ≤ 1 := (div_le_one hkR).mpr (by exact_mod_cast hk_pos); linarith)
    have herr1 : (errHi28 : ℝ) / (SW28 : ℝ) ≤ 1 := by
      rw [div_le_one hS_pos, ← M28N_eq_SW28]; exact_mod_cast (show errHi28 ≤ M28N by lia)
    linarith [hmass_log_err]
  have hm_nn : 0 ≤ oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) := by
    unfold oddPrimeBinMass; refine Finset.sum_nonneg fun p hp => ?_
    have hp2 : 2 < p := (mem_oddPrimesInBin_iff.mp hp).2.2.2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by lia)
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hmass_div_le : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) / (1 - m) ≤
      Real.log (binHi stepInv j / binLo stepInv j) + (errSLo28 : ℝ) / (SW28 : ℝ) := by
    have h1 : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) / (1 - m) =
        oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) +
          oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) * (m / (1 - m)) := by
      field_simp [h1m_pos.ne']; ring
    have hm_div_nn : 0 ≤ m / (1 - m) := div_nonneg (by dsimp [m]; exact div_nonneg zero_le_one (by linarith)) h1m_pos.le
    have h2 : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) * (m / (1 - m)) ≤
        3 * Real.exp (-binLo stepInv j) := by
      calc _ ≤ 2 * ((3 / 2 : ℝ) * Real.exp (-binLo stepInv j)) := mul_le_mul hmass_le2 hm_le hm_div_nn (by norm_num)
        _ = 3 * Real.exp (-binLo stepInv j) := by ring
    have h3 : 3 * Real.exp (-binLo stepInv j) ≤ (ceilDivN (3 * (em2u * em2u) * 100000000) M20 : ℝ) / (SW28 : ℝ) := by
      have hcd := le_ceilDivN_real (3 * (em2u * em2u) * 100000000) M20 hM20_nat
      calc 3 * Real.exp (-binLo stepInv j)
          ≤ 3 * (((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hem2u_sq (by norm_num)
        _ = (((3 * (em2u * em2u) * 100000000 : ℕ) : ℝ) / (M20 : ℝ)) / (SW28 : ℝ) := by
            rw [← M28N_eq_SW28, hM28_eq]; push_cast; field_simp [hM20_pos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right hcd hS_pos.le
    have hadd : (errSLo28 : ℝ) / (SW28 : ℝ) = (errHi28 : ℝ) / (SW28 : ℝ) +
        (ceilDivN (3 * (em2u * em2u) * 100000000) M20 : ℝ) / (SW28 : ℝ) := by
      dsimp [errSLo28]; push_cast; rw [add_div]
    linarith
  have hlog_inv : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) = (k : ℝ) / (j : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by rw [hlog_eq]; positivity)]
    unfold binHi binLo; dsimp only [k]; rw [div_div_div_cancel_right₀ hsR.ne', inv_div]
  have hexp_ge : ((k : ℝ) / (j : ℝ)) * (1 - (errSLo28 : ℝ) / (SW28 : ℝ)) ≤
      Real.exp (-(oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) / (1 - m))) := by
    have h1sub : 1 - (errSLo28 : ℝ) / (SW28 : ℝ) ≤ Real.exp (-((errSLo28 : ℝ) / (SW28 : ℝ))) := by
      linarith [Real.add_one_le_exp (-((errSLo28 : ℝ) / (SW28 : ℝ)))]
    calc ((k : ℝ) / (j : ℝ)) * (1 - (errSLo28 : ℝ) / (SW28 : ℝ))
        ≤ Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) * Real.exp (-((errSLo28 : ℝ) / (SW28 : ℝ))) := by
          rw [hlog_inv]; exact mul_le_mul_of_nonneg_left h1sub (by positivity)
      _ = Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) + (errSLo28 : ℝ) / (SW28 : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hmass_div_le)
  have hdiv := int_ediv_real_le ((k : ℤ) * ((M28N - errSLo28 : ℕ) : ℤ)) (j : ℤ) (by lia)
  have hsLo_le_fac : (sLo28 : ℝ) / (SW28 : ℝ) ≤ ((k : ℝ) / (j : ℝ)) * (1 - (errSLo28 : ℝ) / (SW28 : ℝ)) := by
    calc (sLo28 : ℝ) / (SW28 : ℝ)
        ≤ ((((k : ℤ) * ((M28N - errSLo28 : ℕ) : ℤ) : ℤ) : ℝ) / ((j : ℤ) : ℝ)) / (SW28 : ℝ) :=
          div_le_div_of_nonneg_right hdiv hS_pos.le
      _ = ((k : ℝ) / (j : ℝ)) * (1 - (errSLo28 : ℝ) / (SW28 : ℝ)) := by
          push_cast; rw [Nat.cast_sub herrSLo_le, M28N_eq_SW28]; field_simp [hjR.ne', hS_pos.ne']; rfl
  exact (hsLo_le_fac.trans hexp_ge).trans hlo_exp

private lemma mid28_sHi_valid (hPsi : PsiSchoenfeldBound19)
    {stepInv j em2u em2Lo errPsi28 : ℕ}
    (hs : 0 < stepInv) (hlo : 19 ≤ binLo stepInv j)
    (hEm2u : Real.exp (-(binLo stepInv j / 2)) ≤ (em2u : ℝ) / (M20 : ℝ))
    (hEm2Lo : (em2Lo : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ)))))
    (herrPsi_bd : (199 / 5000 : ℝ) * ((3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
      (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2))) ≤ (errPsi28 : ℝ) / (SW28 : ℝ))
    (herrSHi_le :
      let k := j - 1
      let em2uSq := em2u * em2u
      let errNp28 := ceilDivN (148 * em2u * (M20 - em2Lo) * 100000000) (1000 * M20) +
        ceilDivN ((30 * stepInv + j) * em2uSq * 100000000) (3 * stepInv * M20)
      let errLoDisc28 := ceilDivN (6 * stepInv * em2uSq * 100000000) (k * M20)
      3 * (errPsi28 + errNp28 + errLoDisc28) ≤ M28N) :
    let k := j - 1
    let em2uSq := em2u * em2u
    let errNp28 := ceilDivN (148 * em2u * (M20 - em2Lo) * 100000000) (1000 * M20) +
      ceilDivN ((30 * stepInv + j) * em2uSq * 100000000) (3 * stepInv * M20)
    let errLoDisc28 := ceilDivN (6 * stepInv * em2uSq * 100000000) (k * M20)
    let errSHi28 := errPsi28 + errNp28 + errLoDisc28
    let x2Hi28 := ceilDivN (2 * errSHi28 * errSHi28) (3 * M28N)
    let sHi28 : ℤ := ceilDiv ((k : ℤ) * ((M28N + errSHi28 + x2Hi28 : ℕ) : ℤ)) (j : ℤ)
    oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) ≤ (sHi28 : ℝ) / (SW28 : ℝ) := by
  intro k em2uSq errNp28 errLoDisc28 errSHi28 x2Hi28 sHi28
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hS_pos := SW28_pos_real
  have hM28_eq : (M28N : ℝ) = (M20 : ℝ) * (100000000 : ℝ) := by unfold M28N M20; norm_num
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
  have hstep1 : binHi stepInv j ≤ binLo stepInv j + 1 := by
    unfold binHi binLo; rw [hj_cast, add_div]
    have : 1 / (stepInv : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs); linarith
  have hexp_le1 : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [show (0 : ℝ) ≤ 1 / (2 * (stepInv : ℝ)) by positivity]
  have hem2Lo_le_M20 : em2Lo ≤ M20 := by
    have h2 : (em2Lo : ℝ) / (M20 : ℝ) ≤ 1 := hEm2Lo.trans hexp_le1
    rw [div_le_one hM20_pos] at h2; exact_mod_cast h2
  have hem2u_sq : Real.exp (-binLo stepInv j) ≤ (em2uSq : ℝ) / ((M20 : ℝ) ^ 2) := by
    have hsq := mul_le_mul hEm2u hEm2u (Real.exp_pos _).le (by positivity)
    rw [← Real.exp_add, show -(binLo stepInv j / 2) + -(binLo stepInv j / 2) = -binLo stepInv j by ring] at hsq
    refine hsq.trans_eq ?_; dsimp [em2uSq]; push_cast; ring
  have hmass_ge := oddPrimeBinMass_ge_of_psi hPsi hlo (binLo_le_binHi stepInv j) hstep1
  have hexp_split : Real.exp (-(binHi stepInv j / 2)) =
      Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
    rw [← Real.exp_add]; congr 1; unfold binLo binHi; rw [hj_cast]; ring
  have ht1 : (148 / 1000 : ℝ) * (Real.exp (-(binLo stepInv j / 2)) - Real.exp (-(binHi stepInv j / 2))) ≤
      (ceilDivN (148 * em2u * (M20 - em2Lo) * 100000000) (1000 * M20) : ℝ) / (SW28 : ℝ) := by
    have h1 : 1 - Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ ((M20 - em2Lo : ℕ) : ℝ) / (M20 : ℝ) := by
      rw [Nat.cast_sub hem2Lo_le_M20, sub_div, div_self hM20_pos.ne']; linarith
    have hmul := mul_le_mul hEm2u h1 (by linarith) (by positivity)
    have hcd := le_ceilDivN_real (148 * em2u * (M20 - em2Lo) * 100000000) (1000 * M20) (by positivity)
    calc _ = (148 / 1000 : ℝ) * (Real.exp (-(binLo stepInv j / 2)) * (1 - Real.exp (-(1 / (2 * (stepInv : ℝ)))))) := by
            rw [hexp_split]; ring
      _ ≤ (148 / 1000 : ℝ) * (((em2u : ℝ) / (M20 : ℝ)) * (((M20 - em2Lo : ℕ) : ℝ) / (M20 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (((148 * em2u * (M20 - em2Lo) * 100000000 : ℕ) : ℝ) / ((1000 * M20 : ℕ) : ℝ)) / (SW28 : ℝ) := by
          rw [← M28N_eq_SW28, hM28_eq]; push_cast; field_simp [hM20_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hcd hS_pos.le
  have ht2 : (10 + binHi stepInv j / 3) * Real.exp (-binLo stepInv j) ≤
      (ceilDivN ((30 * stepInv + j) * em2uSq * 100000000) (3 * stepInv * M20) : ℝ) / (SW28 : ℝ) := by
    have hcd := le_ceilDivN_real ((30 * stepInv + j) * em2uSq * 100000000) (3 * stepInv * M20) (by positivity)
    have hpos30 : (0 : ℝ) ≤ 10 + binHi stepInv j / 3 := by linarith [binLo_le_binHi stepInv j]
    calc (10 + binHi stepInv j / 3) * Real.exp (-binLo stepInv j)
        ≤ (10 + binHi stepInv j / 3) * ((em2uSq : ℝ) / ((M20 : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hem2u_sq hpos30
      _ = ((((30 * stepInv + j) * em2uSq * 100000000 : ℕ) : ℝ) / ((3 * stepInv * M20 : ℕ) : ℝ)) / (SW28 : ℝ) := by
          unfold binHi; rw [← M28N_eq_SW28, hM28_eq]; push_cast; field_simp [hsR.ne', hM20_pos.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcd hS_pos.le
  have hdiscLo : 6 / (binLo stepInv j * Real.exp (binLo stepInv j)) ≤ (errLoDisc28 : ℝ) / (SW28 : ℝ) := by
    have hcd := le_ceilDivN_real (6 * stepInv * em2uSq * 100000000) (k * M20) (by positivity)
    calc 6 / (binLo stepInv j * Real.exp (binLo stepInv j))
        = (6 / binLo stepInv j) * Real.exp (-binLo stepInv j) := by
          rw [Real.exp_neg]; field_simp [(show 0 < binLo stepInv j by linarith).ne', (Real.exp_pos _).ne']
      _ ≤ (6 / binLo stepInv j) * ((em2uSq : ℝ) / ((M20 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hem2u_sq (by positivity)
      _ = (((6 * stepInv * em2uSq * 100000000 : ℕ) : ℝ) / ((k * M20 : ℕ) : ℝ)) / (SW28 : ℝ) := by
          unfold binLo; dsimp only [k] at hkR ⊢; rw [← M28N_eq_SW28, hM28_eq]; push_cast; field_simp [hsR.ne', hkR.ne', hM20_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hcd hS_pos.le
  have hmass_lb : Real.log (binHi stepInv j / binLo stepInv j) - (errSHi28 : ℝ) / (SW28 : ℝ) ≤
      oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) := by
    have hadd : (errSHi28 : ℝ) / (SW28 : ℝ) =
        (errPsi28 : ℝ) / (SW28 : ℝ) +
        ((ceilDivN (148 * em2u * (M20 - em2Lo) * 100000000) (1000 * M20) : ℝ) / (SW28 : ℝ) +
         (ceilDivN ((30 * stepInv + j) * em2uSq * 100000000) (3 * stepInv * M20) : ℝ) / (SW28 : ℝ)) +
        (errLoDisc28 : ℝ) / (SW28 : ℝ) := by
      dsimp [errSHi28, errNp28]; push_cast; ring
    linarith
  have hx1 : (errSHi28 : ℝ) / (SW28 : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hS_pos (by norm_num), ← M28N_eq_SW28]
    have h3 : (3 * errSHi28 : ℕ) ≤ M28N := herrSHi_le
    have h3R : ((3 * errSHi28 : ℕ) : ℝ) ≤ (M28N : ℝ) := by exact_mod_cast h3
    push_cast at h3R; linarith
  have ht := exp_le_one_add_add_two_thirds_sq (by positivity) hx1
  have hcd2 := le_ceilDivN_real (2 * errSHi28 * errSHi28) (3 * M28N) (by unfold M28N; decide)
  have hx2 : (2 / 3 : ℝ) * ((errSHi28 : ℝ) / (SW28 : ℝ)) ^ 2 ≤ (x2Hi28 : ℝ) / (SW28 : ℝ) := by
    calc (2 / 3 : ℝ) * ((errSHi28 : ℝ) / (SW28 : ℝ)) ^ 2
        = (((2 * errSHi28 * errSHi28 : ℕ) : ℝ) / ((3 * M28N : ℕ) : ℝ)) / (SW28 : ℝ) := by
          push_cast; rw [M28N_eq_SW28]; field_simp [hS_pos.ne']
      _ ≤ (x2Hi28 : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right hcd2 hS_pos.le
  have hfac_eq : ((M28N + errSHi28 + x2Hi28 : ℕ) : ℝ) / (SW28 : ℝ) =
      1 + (errSHi28 : ℝ) / (SW28 : ℝ) + (x2Hi28 : ℝ) / (SW28 : ℝ) := by
    push_cast; rw [M28N_eq_SW28]; field_simp [hS_pos.ne']
  have hexp_le : Real.exp ((errSHi28 : ℝ) / (SW28 : ℝ)) ≤ ((M28N + errSHi28 + x2Hi28 : ℕ) : ℝ) / (SW28 : ℝ) := by
    linarith
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / (k : ℝ) := by
    unfold binHi binLo; rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]; dsimp only [k] at hkR ⊢; field_simp [hkR.ne']
  have hlog_inv : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) = (k : ℝ) / (j : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by rw [hlog_eq]; positivity)]
    unfold binHi binLo; dsimp only [k]; rw [div_div_div_cancel_right₀ hsR.ne', inv_div]
  have hcd := le_ceilDiv_real_sw ((k : ℤ) * ((M28N + errSHi28 + x2Hi28 : ℕ) : ℤ)) (j : ℤ) (by lia)
  calc oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)
      ≤ Real.exp (-oddPrimeBinMass (binLo stepInv j) (binHi stepInv j)) := oddPrimeBinSurvival_le_exp_neg_mass _ _
    _ ≤ Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) - (errSHi28 : ℝ) / (SW28 : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ((k : ℝ) / (j : ℝ)) * Real.exp ((errSHi28 : ℝ) / (SW28 : ℝ)) := by
        rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, hlog_inv]
    _ ≤ ((k : ℝ) / (j : ℝ)) * (((M28N + errSHi28 + x2Hi28 : ℕ) : ℝ) / (SW28 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ((((k : ℤ) * ((M28N + errSHi28 + x2Hi28 : ℕ) : ℤ) : ℤ) : ℝ) / ((j : ℤ) : ℝ)) / (SW28 : ℝ) := by
        push_cast; field_simp [hjR.ne', hS_pos.ne']
    _ ≤ (sHi28 : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right hcd hS_pos.le

private lemma checkSwBinMid28Box_valid (hPsi : PsiSchoenfeldBound19)
    {stepInv j mantV em2u em2v omHi em2Hi em2Lo : ℕ} {e10V : ℤ} {b : SwBin18}
    (hs : 0 < stepInv) (hlo : 19 ≤ binLo stepInv j)
    (hExpV : Real.exp (binHi stepInv j) ≤ (mantV : ℝ) * (10 : ℝ) ^ (e10V - 20))
    (hEm2u : Real.exp (-(binLo stepInv j / 2)) ≤ (em2u : ℝ) / (M20 : ℝ))
    (hEm2v : Real.exp (-(binHi stepInv j / 2)) ≤ (em2v : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hEm2Hi : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ (em2Hi : ℝ) / (M20 : ℝ))
    (hEm2Lo : (em2Lo : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ)))))
    (hchk : checkSwBinMid28Box stepInv j mantV em2u em2v omHi em2Hi em2Lo e10V b = true) :
    SwBinFullValid stepInv j b := by
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hS_pos := SW28_pos_real
  have hM28_eq : (M28N : ℝ) = (M20 : ℝ) * (100000000 : ℝ) := by unfold M28N M20; norm_num
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hk_pos : 0 < j - 1 := by lia
  have hkR : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
  have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
  have hstep1 : binHi stepInv j ≤ binLo stepInv j + 1 := by
    unfold binHi binLo; rw [hj_cast, add_div]
    have : 1 / (stepInv : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs); linarith
  have hbin_eq : swBinPrimes stepInv j = oddPrimesInBin (binLo stepInv j) (binHi stepInv j) :=
    swBinPrimes_eq_oddPrimesInBin stepInv j hs (by lia)
  unfold checkSwBinMid28Box at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq, bltInt_eq, bleInt_eq, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨herrSLo_le, herrSHi_le⟩, hsLo_pos⟩, hmHi_nn⟩, hsHi_nn⟩, hb_eq⟩
  have hem2u_sq : Real.exp (-binLo stepInv j) ≤ ((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2) := by
    have hsq := mul_le_mul hEm2u hEm2u (Real.exp_pos _).le (by positivity)
    rw [← Real.exp_add, show -(binLo stepInv j / 2) + -(binLo stepInv j / 2) = -binLo stepInv j by ring] at hsq
    refine hsq.trans_eq ?_; push_cast; ring
  have hcnt_mem := mid28_count_mem hPsi hs hlo hExpV hEm2v hOm hEm2Hi
  have herrPsi_bd := mid28_errPsi_bd hs hlo hEm2u hEm2Lo
  have hdiscHi : 8 / (binLo stepInv j * Real.exp (binLo stepInv j)) ≤
      (ceilDivN (8 * stepInv * (em2u * em2u) * 100000000) ((j - 1) * M20) : ℝ) / (SW28 : ℝ) := by
    have hcd := le_ceilDivN_real (8 * stepInv * (em2u * em2u) * 100000000) ((j - 1) * M20) (by positivity)
    calc 8 / (binLo stepInv j * Real.exp (binLo stepInv j))
        = (8 / binLo stepInv j) * Real.exp (-binLo stepInv j) := by
          rw [Real.exp_neg]; field_simp [(show 0 < binLo stepInv j by linarith).ne', (Real.exp_pos _).ne']
      _ ≤ (8 / binLo stepInv j) * (((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hem2u_sq (by positivity)
      _ = (((8 * stepInv * (em2u * em2u) * 100000000 : ℕ) : ℝ) / (((j - 1) * M20 : ℕ) : ℝ)) / (SW28 : ℝ) := by
          unfold binLo; rw [← M28N_eq_SW28, hM28_eq]; push_cast; field_simp [hsR.ne', hkR.ne', hM20_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hcd hS_pos.le
  set errPsi28 := ceilDivN (199 * em2u * ((3 * (j - 1) + 6 * stepInv) * M20 - (j + 6 * stepInv) * em2Lo) * 100000000) (5000 * stepInv * M20)
  set errHiDisc28 := ceilDivN (8 * stepInv * (em2u * em2u) * 100000000) ((j - 1) * M20)
  have hmass_log_err : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      Real.log (binHi stepInv j / binLo stepInv j) + ((errPsi28 + errHiDisc28 : ℕ) : ℝ) / (SW28 : ℝ) := by
    have hm := oddPrimeBinMass_le_of_psi hPsi hlo (binLo_le_binHi stepInv j) hstep1
    push_cast; rw [add_div]; linarith
  have hlog_ub := log_deg7_m28_ub hs (by lia : 2 ≤ j)
  have hsLo_ok := mid28_sLo_valid hs hlo hem2u_sq hmass_log_err herrSLo_le
  have hsHi_ok := mid28_sHi_valid hPsi hs hlo hEm2u hEm2Lo herrPsi_bd herrSHi_le
  rw [hb_eq]
  refine {
    binValid := {
      survLo_pos := hsLo_pos
      survLo_le := by rw [hbin_eq]; exact hsLo_ok
      survHi_nn := hsHi_nn
      survHi_ge := by rw [hbin_eq]; exact hsHi_ok
      small_nodup := List.nodup_nil
      small_sub := fun _ h => nomatch h
      restMass_nn := hmHi_nn
      restMass_ge := ?_
    }
    exactCount_eq := fun h => by simp at h
    restCount_nn := hcnt_mem.1
    restCount_ge := by simpa using hcnt_mem.2
  }
  simp only [List.toFinset_nil, Finset.sdiff_empty]
  rw [hbin_eq]; change oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ _
  dsimp only at hlog_ub
  rw [Int.cast_add, Int.cast_natCast, add_div]; linarith [hmass_log_err, hlog_ub]

private lemma checkSwBinMid28Chunk_valid (hPsi : PsiSchoenfeldBound19)
    {stepInv jStart eHi omHi em2Hi em2Lo : ℕ} {tab : SwBinTab}
    (hs : 0 < stepInv) (h19 : 19 * stepInv + 1 ≤ jStart)
    (heHi : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hEm2Hi : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ (em2Hi : ℝ) / (M20 : ℝ))
    (hEm2Lo : (em2Lo : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ))))) :
    ∀ (fuel j mant : ℕ) (e10 : ℤ) (em2u : ℕ) (res : ℕ × ℤ × ℕ),
      1 ≤ j →
      Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ≤ (mant : ℝ) * (10 : ℝ) ^ (e10 - 20) →
      Real.exp (-(((j - 1 : ℕ) : ℝ) / (2 * (stepInv : ℝ)))) ≤ (em2u : ℝ) / (M20 : ℝ) →
      checkSwBinMid28Chunk stepInv jStart eHi omHi em2Hi em2Lo tab fuel j mant e10 em2u = some res →
      ∀ k, jStart ≤ k → j ≤ k → k < j + fuel → SwBinFullValid stepInv k (tab.get k) := by
  intro fuel
  induction fuel with
  | zero => intro j _ _ _ _ _ _ _ _ k _ hjk hlt; lia
  | succ fuel ih =>
    intro j mant e10 em2u res hj1 hExp hEm2 hchk k hkStart hjk hlt
    simp only [checkSwBinMid28Chunk, iterTailStep] at hchk
    cases hst : checkSwBinMid28Step stepInv jStart eHi omHi em2Hi em2Lo tab j mant e10 em2u with
    | none => rw [hst] at hchk; simp at hchk
    | some mid =>
      rw [hst] at hchk
      rcases mid with ⟨m', e', em2v⟩
      unfold checkSwBinMid28Step at hst
      set rawM := ceilDivN (mant * eHi) M20
      have hM20_nat : 0 < M20 := by unfold M20; decide
      have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
      have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
      have hns_eq : normSci20 rawM e10 = (m', e') ∧ ceilDivN (em2u * em2Hi) M20 = em2v ∧
          (jStart ≤ j → checkSwBinMid28Box stepInv j m' em2u em2v omHi em2Hi em2Lo e' (tab.get j) = true) := by
        by_cases hlt_s : Nat.blt j jStart = true
        · simp only [hlt_s, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
          rw [Nat.blt_eq] at hlt_s
          exact ⟨by ext <;> [exact hst.1; exact hst.2.1], hst.2.2, fun h => by lia⟩
        · simp only [hlt_s, Bool.false_eq_true, ↓reduceIte] at hst
          by_cases hbox : checkSwBinMid28Box stepInv j (normSci20 rawM e10).1 em2u
              (ceilDivN (em2u * em2Hi) M20) omHi em2Hi em2Lo (normSci20 rawM e10).2 (tab.get j) = true
          · simp only [hbox, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            have h1 : (normSci20 rawM e10).1 = m' := hst.1
            have h2 : (normSci20 rawM e10).2 = e' := hst.2.1
            have h3 : ceilDivN (em2u * em2Hi) M20 = em2v := hst.2.2
            exact ⟨by ext <;> [exact h1; exact h2], h3, fun _ => by rwa [← h1, ← h2, ← h3]⟩
          · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hst; exact absurd hst (by simp)
      rcases hns_eq with ⟨hns, hem2v_eq, hbox_ge⟩
      have hExp' : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ (m' : ℝ) * (10 : ℝ) ^ (e' - 20) := by
        have h1 : Real.exp ((j : ℝ) / (stepInv : ℝ)) =
            Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) * Real.exp (1 / (stepInv : ℝ)) := by
          rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
        have h2 : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤
            ((mant : ℝ) * (10 : ℝ) ^ (e10 - 20)) * ((eHi : ℝ) / (M20 : ℝ)) := by
          rw [h1]; exact mul_le_mul hExp heHi (Real.exp_pos _).le (by positivity)
        have h3 := le_ceilDivN_real (mant * eHi) M20 hM20_nat
        push_cast at h3
        have h4 : ((mant : ℝ) * (10 : ℝ) ^ (e10 - 20)) * ((eHi : ℝ) / (M20 : ℝ)) =
            (((mant : ℝ) * (eHi : ℝ)) / (M20 : ℝ)) * (10 : ℝ) ^ (e10 - 20) := by ring
        rw [h4] at h2
        have h5 : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ (rawM : ℝ) * (10 : ℝ) ^ (e10 - 20) :=
          h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
        have h6 := normSci20_ge_sw rawM e10
        rw [hns] at h6; exact h5.trans h6
      have hEm2' : Real.exp (-((j : ℝ) / (2 * (stepInv : ℝ)))) ≤ (em2v : ℝ) / (M20 : ℝ) := by
        rw [← hem2v_eq]
        have h1 : Real.exp (-((j : ℝ) / (2 * (stepInv : ℝ)))) =
            Real.exp (-(((j - 1 : ℕ) : ℝ) / (2 * (stepInv : ℝ)))) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
          rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
        have h2 := mul_le_mul hEm2 hEm2Hi (Real.exp_pos _).le (by positivity)
        have h3 := le_ceilDivN_real (em2u * em2Hi) M20 hM20_nat
        push_cast at h3
        have h4 : ((em2u : ℝ) / (M20 : ℝ)) * ((em2Hi : ℝ) / (M20 : ℝ)) =
            (((em2u : ℝ) * (em2Hi : ℝ)) / (M20 : ℝ)) / (M20 : ℝ) := by ring
        rw [← h1, h4] at h2
        exact h2.trans (div_le_div_of_nonneg_right h3 hM20_pos.le)
      rcases eq_or_lt_of_le hjk with rfl | hlt_jk
      · have hlo_j : 19 ≤ binLo stepInv j := by
          unfold binLo; rw [le_div_iff₀ hsR]; exact_mod_cast (show 19 * stepInv ≤ j - 1 by lia)
        exact checkSwBinMid28Box_valid hPsi hs hlo_j hExp'
          (by refine Eq.trans_le ?_ hEm2; unfold binLo; congr 2; ring)
          (by refine Eq.trans_le ?_ hEm2'; unfold binHi; congr 2; ring)
          hOm hEm2Hi hEm2Lo (hbox_ge hkStart)
      · exact ih (j + 1) m' e' em2v res (by lia) (by rwa [Nat.add_sub_cancel])
          (by rwa [Nat.add_sub_cancel]) hchk k hkStart (by lia) (by lia)

/-! ## Part 3: Tail-Range 28-Digit Pure-GRH Soundness (`u > 110`, Modular Lemmas!) -/

private lemma tail28_count_mem (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j mant qNext omHi : ℕ} {e10 : ℤ}
    (hs : 0 < stepInv) (hlo : 110 ≤ binLo stepInv j)
    (hExp : Real.exp (binHi stepInv j) ≤ (mant : ℝ) * (10 : ℝ) ^ (e10 - 20))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hQv : (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4)) ≤ (qNext : ℝ) / (M20 : ℝ)) :
    let k := j - 1
    let cMant := ceilDivN (mant * (omHi + qNext) * stepInv) (M20 * k)
    SwSci18.MemUpper ((swBinPrimes stepInv j).card : ℝ) (SwSci18.normPos (cMant : ℤ) (e10 - 20)) := by
  intro k cMant
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hj_ge : 110 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 110 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
  have hdiff : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binHi binLo; rw [hj_cast]; field_simp [hsR.ne']; ring
  rw [swBinPrimes_eq_oddPrimesInBin stepInv j hs (by lia)]
  have hcnt := oddPrimeBinCount_le_sharp_110_of_grh hGRH hlo (binLo_le_binHi stepInv j)
  have hexp_34 : Real.exp ((3 / 4 : ℝ) * binLo stepInv j) ≤ Real.exp ((3 / 4 : ℝ) * binHi stepInv j) :=
    Real.exp_le_exp.mpr (by linarith [binLo_le_binHi stepInv j])
  have hnum_le : Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
      (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
      (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binLo stepInv j) ≤
      Real.exp (binHi stepInv j) * ((1 - Real.exp (-(1 / (stepInv : ℝ)))) +
        (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4))) := by
    have h1 : Real.exp (binHi stepInv j) * (1 - Real.exp (-(1 / (stepInv : ℝ)))) =
        Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; linarith [hdiff]
    have h2 : Real.exp (binHi stepInv j) * Real.exp (-(binHi stepInv j / 4)) =
        Real.exp ((3 / 4 : ℝ) * binHi stepInv j) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  have hfac : (1 - Real.exp (-(1 / (stepInv : ℝ)))) + (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4)) ≤
      ((omHi + qNext : ℕ) : ℝ) / (M20 : ℝ) := by
    push_cast; rw [add_div]; linarith
  have hcd := le_ceilDivN_real (mant * (omHi + qNext) * stepInv) (M20 * k) (by positivity)
  have hbound : (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) ≤ (cMant : ℝ) * (10 : ℝ) ^ (e10 - 20) := by
    calc (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ)
        ≤ (Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
            (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
            (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binLo stepInv j)) / binLo stepInv j := hcnt
      _ ≤ (Real.exp (binHi stepInv j) * (((omHi + qNext : ℕ) : ℝ) / (M20 : ℝ))) / binLo stepInv j :=
          div_le_div_of_nonneg_right (hnum_le.trans (mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le)) (by linarith)
      _ ≤ (((mant : ℝ) * (10 : ℝ) ^ (e10 - 20)) * (((omHi + qNext : ℕ) : ℝ) / (M20 : ℝ))) / binLo stepInv j :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (by positivity)) (by linarith)
      _ = (((mant * (omHi + qNext) * stepInv : ℕ) : ℝ) / ((M20 * k : ℕ) : ℝ)) * (10 : ℝ) ^ (e10 - 20) := by
          unfold binLo; dsimp only [k] at hkR ⊢; push_cast; field_simp [hsR.ne', hM20_pos.ne', hkR.ne']
      _ ≤ (cMant : ℝ) * (10 : ℝ) ^ (e10 - 20) :=
          mul_le_mul_of_nonneg_right hcd (zpow_pos (by norm_num : (0 : ℝ) < 10) _).le
  exact SwSci18.normPos_mem (cMant : ℤ) (e10 - 20) (by simpa [oddPrimeBinCount] using hbound)

private lemma tail28_sLo_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j errHi28 : ℕ}
    (hs : 0 < stepInv) (hlo : 110 ≤ binLo stepInv j)
    (herrHi_bd : (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (errHi28 : ℝ) / (SW28 : ℝ))
    (herrHi_le : errHi28 + 2 ≤ M28N) :
    let k := j - 1
    let sLo28 : ℤ := ((k : ℤ) * ((M28N - errHi28 - 2 : ℕ) : ℤ)) / (j : ℤ)
    (sLo28 : ℝ) / (SW28 : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
  intro k sLo28
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hS_pos := SW28_pos_real
  have hj_ge : 110 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 110 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / (k : ℝ) := by
    unfold binHi binLo; rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]; dsimp only [k] at hkR ⊢; field_simp [hkR.ne']
  have hlog_inv : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) = (k : ℝ) / (j : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by rw [hlog_eq]; positivity)]
    unfold binHi binLo; dsimp only [k]; rw [div_div_div_cancel_right₀ hsR.ne', inv_div]
  have hexp110 : (SW28 : ℝ) * 100 < Real.exp (binLo stepInv j) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h10 : (1000 : ℝ) ≤ Real.exp 10 := by
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (1000 : ℝ) ^ (11 : ℕ) ≤ Real.exp 110 := by
      calc (1000 : ℝ) ^ (11 : ℕ) ≤ (Real.exp 10) ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) h10 11
        _ = Real.exp 110 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (SW28 : ℝ) * 100 < (1000 : ℝ) ^ (11 : ℕ) := by unfold SW28; norm_num
    exact h3.trans_le (h2.trans (Real.exp_le_exp.mpr hlo))
  have hSW28_ge1 : (1 : ℝ) ≤ (SW28 : ℝ) := by unfold SW28; norm_num
  have hsurv_sh := (oddPrimeBinSurvival_bounds_sharp_of_grh hGRH (by linarith : 19 ≤ binLo stepInv j) (binLo_le_binHi stepInv j)).1
  set m : ℝ := 1 / (Real.exp (binLo stepInv j) - 1)
  set errH : ℝ := (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))
  have h1m_pos : 0 < 1 - m := by
    dsimp [m]; have : 1 / (Real.exp (binLo stepInv j) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  have harg_le : (Real.log (binHi stepInv j / binLo stepInv j) + errH) / (1 - m) ≤
      Real.log (binHi stepInv j / binLo stepInv j) + ((errHi28 + 2 : ℕ) : ℝ) / (SW28 : ℝ) := by
    have h1 : (Real.log (binHi stepInv j / binLo stepInv j) + errH) / (1 - m) =
        (Real.log (binHi stepInv j / binLo stepInv j) + errH) +
          (Real.log (binHi stepInv j / binLo stepInv j) + errH) * (m / (1 - m)) := by
      field_simp [h1m_pos.ne']; ring
    have hlog1 : Real.log (binHi stepInv j / binLo stepInv j) ≤ 1 := by
      rw [hlog_eq]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by
        have : 1 / (k : ℝ) ≤ 1 := (div_le_one hkR).mpr (by exact_mod_cast hk_pos); linarith)
    have herr1 : errH ≤ 1 := herrHi_bd.trans (by
      rw [div_le_one hS_pos, ← M28N_eq_SW28]; exact_mod_cast (show errHi28 ≤ M28N by lia))
    have hm_tiny : m / (1 - m) ≤ 1 / (SW28 : ℝ) := by
      dsimp [m]
      have hne : Real.exp (binLo stepInv j) - 1 ≠ 0 := by linarith
      have hsub : 1 - 1 / (Real.exp (binLo stepInv j) - 1) = (Real.exp (binLo stepInv j) - 2) / (Real.exp (binLo stepInv j) - 1) := by
        field_simp [hne]; ring
      rw [hsub, div_div_div_cancel_right₀ hne, div_le_div_iff₀ (by linarith) hS_pos]
      linarith
    have hlog_nn : 0 ≤ Real.log (binHi stepInv j / binLo stepInv j) :=
      Real.log_nonneg (by rw [hlog_eq]; linarith [show (0 : ℝ) < 1 / (k : ℝ) by positivity])
    have herr_nn : 0 ≤ errH := by dsimp [errH]; positivity
    have hm_div_nn : 0 ≤ m / (1 - m) := div_nonneg (by dsimp [m]; exact div_nonneg zero_le_one (by linarith)) h1m_pos.le
    have hprod_tiny : (Real.log (binHi stepInv j / binLo stepInv j) + errH) * (m / (1 - m)) ≤ 2 / (SW28 : ℝ) := by
      calc _ ≤ 2 * (1 / (SW28 : ℝ)) := mul_le_mul (by linarith) hm_tiny hm_div_nn (by norm_num)
        _ = 2 / (SW28 : ℝ) := by ring
    have he_le : errH + 2 / (SW28 : ℝ) ≤ ((errHi28 + 2 : ℕ) : ℝ) / (SW28 : ℝ) := by
      push_cast; rw [add_div]; linarith [herrHi_bd]
    linarith
  have hdiv := int_ediv_real_le ((k : ℤ) * ((M28N - errHi28 - 2 : ℕ) : ℤ)) (j : ℤ) (by lia)
  have hsLo_fac : (sLo28 : ℝ) / (SW28 : ℝ) ≤ ((k : ℝ) / (j : ℝ)) * (1 - ((errHi28 + 2 : ℕ) : ℝ) / (SW28 : ℝ)) := by
    calc (sLo28 : ℝ) / (SW28 : ℝ)
        ≤ ((((k : ℤ) * ((M28N - errHi28 - 2 : ℕ) : ℤ) : ℤ) : ℝ) / ((j : ℤ) : ℝ)) / (SW28 : ℝ) :=
          div_le_div_of_nonneg_right hdiv hS_pos.le
      _ = ((k : ℝ) / (j : ℝ)) * (1 - ((errHi28 + 2 : ℕ) : ℝ) / (SW28 : ℝ)) := by
          have hsub_eq : M28N - errHi28 - 2 = M28N - (errHi28 + 2) := by lia
          rw [hsub_eq]; push_cast; rw [Nat.cast_sub herrHi_le, M28N_eq_SW28]; field_simp [hjR.ne', hS_pos.ne']; push_cast; ring
  have hexp_ge : ((k : ℝ) / (j : ℝ)) * (1 - ((errHi28 + 2 : ℕ) : ℝ) / (SW28 : ℝ)) ≤
      Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) + errH) / (1 - m))) := by
    have h1sub := Real.add_one_le_exp (-(((errHi28 + 2 : ℕ) : ℝ) / (SW28 : ℝ)))
    calc ((k : ℝ) / (j : ℝ)) * (1 - ((errHi28 + 2 : ℕ) : ℝ) / (SW28 : ℝ))
        ≤ Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) * Real.exp (-(((errHi28 + 2 : ℕ) : ℝ) / (SW28 : ℝ))) := by
          rw [hlog_inv]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) + ((errHi28 + 2 : ℕ) : ℝ) / (SW28 : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg harg_le)
  exact (hsLo_fac.trans hexp_ge).trans hsurv_sh

private lemma tail28_sHi_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j errLo28 : ℕ}
    (hs : 0 < stepInv) (hlo : 110 ≤ binLo stepInv j)
    (herrLo_bd : (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (errLo28 : ℝ) / (SW28 : ℝ))
    (herrLo_le : 3 * errLo28 ≤ M28N) :
    let k := j - 1
    let x2Hi28 := ceilDivN (2 * errLo28 * errLo28) (3 * M28N)
    let sHi28 : ℤ := ceilDiv ((k : ℤ) * ((M28N + errLo28 + x2Hi28 : ℕ) : ℤ)) (j : ℤ)
    oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) ≤ (sHi28 : ℝ) / (SW28 : ℝ) := by
  intro k x2Hi28 sHi28
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hS_pos := SW28_pos_real
  have hj_ge : 110 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 110 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / (k : ℝ) := by
    unfold binHi binLo; rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]; dsimp only [k] at hkR ⊢; field_simp [hkR.ne']
  have hlog_inv : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) = (k : ℝ) / (j : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by rw [hlog_eq]; positivity)]
    unfold binHi binLo; dsimp only [k]; rw [div_div_div_cancel_right₀ hsR.ne', inv_div]
  have hsurv_sh := (oddPrimeBinSurvival_bounds_sharp_of_grh hGRH (by linarith : 19 ≤ binLo stepInv j) (binLo_le_binHi stepInv j)).2
  set errL : ℝ := (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))
  have hx1 : (errLo28 : ℝ) / (SW28 : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hS_pos (by norm_num), ← M28N_eq_SW28]
    have h3R : ((3 * errLo28 : ℕ) : ℝ) ≤ (M28N : ℝ) := by exact_mod_cast herrLo_le
    push_cast at h3R; linarith
  have ht := exp_le_one_add_add_two_thirds_sq (by positivity) hx1
  have hcd2 := le_ceilDivN_real (2 * errLo28 * errLo28) (3 * M28N) (by unfold M28N; decide)
  have hx2 : (2 / 3 : ℝ) * ((errLo28 : ℝ) / (SW28 : ℝ)) ^ 2 ≤ (x2Hi28 : ℝ) / (SW28 : ℝ) := by
    calc (2 / 3 : ℝ) * ((errLo28 : ℝ) / (SW28 : ℝ)) ^ 2
        = (((2 * errLo28 * errLo28 : ℕ) : ℝ) / ((3 * M28N : ℕ) : ℝ)) / (SW28 : ℝ) := by
          push_cast; rw [M28N_eq_SW28]; field_simp [hS_pos.ne']
      _ ≤ (x2Hi28 : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right hcd2 hS_pos.le
  have hfac_eq : ((M28N + errLo28 + x2Hi28 : ℕ) : ℝ) / (SW28 : ℝ) =
      1 + (errLo28 : ℝ) / (SW28 : ℝ) + (x2Hi28 : ℝ) / (SW28 : ℝ) := by
    push_cast; rw [M28N_eq_SW28]; field_simp [hS_pos.ne']
  have hexp_le : Real.exp errL ≤ ((M28N + errLo28 + x2Hi28 : ℕ) : ℝ) / (SW28 : ℝ) :=
    (Real.exp_le_exp.mpr herrLo_bd).trans (by linarith)
  have hcd := le_ceilDiv_real_sw ((k : ℤ) * ((M28N + errLo28 + x2Hi28 : ℕ) : ℤ)) (j : ℤ) (by lia)
  calc oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)
      ≤ Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) - errL)) := hsurv_sh
    _ = ((k : ℝ) / (j : ℝ)) * Real.exp errL := by
        rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, hlog_inv]
    _ ≤ ((k : ℝ) / (j : ℝ)) * (((M28N + errLo28 + x2Hi28 : ℕ) : ℝ) / (SW28 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ((((k : ℤ) * ((M28N + errLo28 + x2Hi28 : ℕ) : ℤ) : ℤ) : ℝ) / ((j : ℤ) : ℝ)) / (SW28 : ℝ) := by
        push_cast; field_simp [hjR.ne', hS_pos.ne']
    _ ≤ (sHi28 : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right hcd hS_pos.le

private lemma checkSwBinTail28Box_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j mant qErr qNext omHi : ℕ} {e10 : ℤ} {b : SwBin18}
    (hs : 0 < stepInv) (hlo : 110 ≤ binLo stepInv j)
    (hExp : Real.exp (binHi stepInv j) ≤ (mant : ℝ) * (10 : ℝ) ^ (e10 - 20))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hQu : (12 / 5 : ℝ) * Real.exp (-(binLo stepInv j / 4)) ≤ (qErr : ℝ) / (M20 : ℝ))
    (hQv : (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4)) ≤ (qNext : ℝ) / (M20 : ℝ))
    (hchk : checkSwBinTail28Box stepInv j mant qErr qNext omHi e10 b = true) :
    SwBinFullValid stepInv j b := by
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hS_pos := SW28_pos_real
  have hM28_eq : (M28N : ℝ) = (M20 : ℝ) * (100000000 : ℝ) := by unfold M28N M20; norm_num
  have hj_ge : 110 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 110 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hk_pos : 0 < j - 1 := by lia
  have hkR : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
  have hbin_eq : swBinPrimes stepInv j = oddPrimesInBin (binLo stepInv j) (binHi stepInv j) :=
    swBinPrimes_eq_oddPrimesInBin stepInv j hs (by lia)
  unfold checkSwBinTail28Box at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq, bltInt_eq, bleInt_eq, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨herrHi_le, herrLo_le⟩, hsLo_pos⟩, hmHi_nn⟩, hsHi_nn⟩, hb_eq⟩
  have hcnt_mem := tail28_count_mem hGRH hs hlo hExp hOm hQv
  set errHi28 := ceilDivN (25 * qErr * stepInv * 100000000) (24 * (j - 1)) + 1
  set errLo28 := ceilDivN (15 * qErr * stepInv * 100000000) (8 * (j - 1)) + 1
  have herrHi_bd : (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (errHi28 : ℝ) / (SW28 : ℝ) := by
    have hcd := le_ceilDivN_real (25 * qErr * stepInv * 100000000) (24 * (j - 1)) (by positivity)
    have hle1 : (ceilDivN (25 * qErr * stepInv * 100000000) (24 * (j - 1)) : ℝ) ≤ (errHi28 : ℝ) := by
      dsimp [errHi28]; push_cast; linarith
    calc (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))
        = (25 / 24 : ℝ) * ((12 / 5 : ℝ) * Real.exp (-(binLo stepInv j / 4))) / binLo stepInv j := by
          rw [Real.exp_neg]; field_simp [(show 0 < binLo stepInv j by linarith).ne', (Real.exp_pos _).ne']; ring
      _ ≤ (25 / 24 : ℝ) * ((qErr : ℝ) / (M20 : ℝ)) / binLo stepInv j :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQu (by norm_num)) (by linarith)
      _ = (((25 * qErr * stepInv * 100000000 : ℕ) : ℝ) / ((24 * (j - 1) : ℕ) : ℝ)) / (SW28 : ℝ) := by
          unfold binLo; rw [← M28N_eq_SW28, hM28_eq]; push_cast; field_simp [hsR.ne', hkR.ne', hM20_pos.ne']
      _ ≤ (errHi28 : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right (hcd.trans hle1) hS_pos.le
  have herrLo_bd : (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (errLo28 : ℝ) / (SW28 : ℝ) := by
    have hcd := le_ceilDivN_real (15 * qErr * stepInv * 100000000) (8 * (j - 1)) (by positivity)
    have hle1 : (ceilDivN (15 * qErr * stepInv * 100000000) (8 * (j - 1)) : ℝ) ≤ (errLo28 : ℝ) := by
      dsimp [errLo28]; push_cast; linarith
    calc (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))
        = (15 / 8 : ℝ) * ((12 / 5 : ℝ) * Real.exp (-(binLo stepInv j / 4))) / binLo stepInv j := by
          rw [Real.exp_neg]; field_simp [(show 0 < binLo stepInv j by linarith).ne', (Real.exp_pos _).ne']; ring
      _ ≤ (15 / 8 : ℝ) * ((qErr : ℝ) / (M20 : ℝ)) / binLo stepInv j :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQu (by norm_num)) (by linarith)
      _ = (((15 * qErr * stepInv * 100000000 : ℕ) : ℝ) / ((8 * (j - 1) : ℕ) : ℝ)) / (SW28 : ℝ) := by
          unfold binLo; rw [← M28N_eq_SW28, hM28_eq]; push_cast; field_simp [hsR.ne', hkR.ne', hM20_pos.ne']
      _ ≤ (errLo28 : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right (hcd.trans hle1) hS_pos.le
  have hsLo_ok := tail28_sLo_valid hGRH hs hlo herrHi_bd herrHi_le
  have hsHi_ok := tail28_sHi_valid hGRH hs hlo herrLo_bd herrLo_le
  have hlog_ub := log_deg7_m28_ub hs (by lia : 2 ≤ j)
  have hmass_sh := (oddPrimeBinMass_bounds_sharp_of_grh hGRH (by linarith : 19 ≤ binLo stepInv j) (binLo_le_binHi stepInv j)).2.2
  rw [hb_eq]
  refine {
    binValid := {
      survLo_pos := hsLo_pos
      survLo_le := by rw [hbin_eq]; exact hsLo_ok
      survHi_nn := hsHi_nn
      survHi_ge := by rw [hbin_eq]; exact hsHi_ok
      small_nodup := List.nodup_nil
      small_sub := fun _ h => nomatch h
      restMass_nn := hmHi_nn
      restMass_ge := ?_
    }
    exactCount_eq := fun h => by simp at h
    restCount_nn := hcnt_mem.1
    restCount_ge := by simpa using hcnt_mem.2
  }
  simp only [List.toFinset_nil, Finset.sdiff_empty]
  rw [hbin_eq]; change oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ _
  dsimp only at hlog_ub
  rw [Int.cast_add, Int.cast_natCast, add_div]; linarith [hmass_sh, hlog_ub, herrHi_bd]

private lemma checkSwBinTail28Chunk_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv jStart eHi omHi em4Hi : ℕ} {tab : SwBinTab}
    (hs : 0 < stepInv) (h110 : 110 * stepInv + 1 ≤ jStart)
    (heHi : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hEm4 : Real.exp (-(1 / (4 * (stepInv : ℝ)))) ≤ (em4Hi : ℝ) / (M20 : ℝ)) :
    ∀ (fuel j mant : ℕ) (e10 : ℤ) (qErr : ℕ) (res : ℕ × ℤ × ℕ),
      1 ≤ j →
      Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ≤ (mant : ℝ) * (10 : ℝ) ^ (e10 - 20) →
      (12 / 5 : ℝ) * Real.exp (-(((j - 1 : ℕ) : ℝ) / (4 * (stepInv : ℝ)))) ≤ (qErr : ℝ) / (M20 : ℝ) →
      checkSwBinTail28Chunk stepInv jStart eHi omHi em4Hi tab fuel j mant e10 qErr = some res →
      ∀ k, jStart ≤ k → j ≤ k → k < j + fuel → SwBinFullValid stepInv k (tab.get k) := by
  intro fuel
  induction fuel with
  | zero => intro j _ _ _ _ _ _ _ _ k _ hjk hlt; lia
  | succ fuel ih =>
    intro j mant e10 qErr res hj1 hExp hQ hchk k hkStart hjk hlt
    simp only [checkSwBinTail28Chunk, iterTailStep] at hchk
    cases hst : checkSwBinTail28Step stepInv jStart eHi omHi em4Hi tab j mant e10 qErr with
    | none => rw [hst] at hchk; simp at hchk
    | some mid =>
      rw [hst] at hchk
      rcases mid with ⟨m', e', q'⟩
      unfold checkSwBinTail28Step at hst
      set rawM := ceilDivN (mant * eHi) M20
      have hM20_nat : 0 < M20 := by unfold M20; decide
      have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
      have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
      have hns_eq : normSci20 rawM e10 = (m', e') ∧ ceilDivN (qErr * em4Hi) M20 = q' ∧
          (jStart ≤ j → checkSwBinTail28Box stepInv j m' qErr q' omHi e' (tab.get j) = true) := by
        by_cases hlt_s : Nat.blt j jStart = true
        · simp only [hlt_s, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
          rw [Nat.blt_eq] at hlt_s
          exact ⟨by ext <;> [exact hst.1; exact hst.2.1], hst.2.2, fun h => by lia⟩
        · simp only [hlt_s, Bool.false_eq_true, ↓reduceIte] at hst
          by_cases hbox : checkSwBinTail28Box stepInv j (normSci20 rawM e10).1 qErr
              (ceilDivN (qErr * em4Hi) M20) omHi (normSci20 rawM e10).2 (tab.get j) = true
          · simp only [hbox, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            have h1 : (normSci20 rawM e10).1 = m' := hst.1
            have h2 : (normSci20 rawM e10).2 = e' := hst.2.1
            have h3 : ceilDivN (qErr * em4Hi) M20 = q' := hst.2.2
            exact ⟨by ext <;> [exact h1; exact h2], h3, fun _ => by rwa [← h1, ← h2, ← h3]⟩
          · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hst; exact absurd hst (by simp)
      rcases hns_eq with ⟨hns, hq_eq, hbox_ge⟩
      have hExp' : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ (m' : ℝ) * (10 : ℝ) ^ (e' - 20) := by
        have h1 : Real.exp ((j : ℝ) / (stepInv : ℝ)) =
            Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) * Real.exp (1 / (stepInv : ℝ)) := by
          rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
        have h2 : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤
            ((mant : ℝ) * (10 : ℝ) ^ (e10 - 20)) * ((eHi : ℝ) / (M20 : ℝ)) := by
          rw [h1]; exact mul_le_mul hExp heHi (Real.exp_pos _).le (by positivity)
        have h3 := le_ceilDivN_real (mant * eHi) M20 hM20_nat
        push_cast at h3
        have h4 : ((mant : ℝ) * (10 : ℝ) ^ (e10 - 20)) * ((eHi : ℝ) / (M20 : ℝ)) =
            (((mant : ℝ) * (eHi : ℝ)) / (M20 : ℝ)) * (10 : ℝ) ^ (e10 - 20) := by ring
        rw [h4] at h2
        have h5 : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ (rawM : ℝ) * (10 : ℝ) ^ (e10 - 20) :=
          h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
        have h6 := normSci20_ge_sw rawM e10
        rw [hns] at h6; exact h5.trans h6
      have hQ' : (12 / 5 : ℝ) * Real.exp (-((j : ℝ) / (4 * (stepInv : ℝ)))) ≤ (q' : ℝ) / (M20 : ℝ) := by
        rw [← hq_eq]
        have h1 : (12 / 5 : ℝ) * Real.exp (-((j : ℝ) / (4 * (stepInv : ℝ)))) =
            ((12 / 5 : ℝ) * Real.exp (-(((j - 1 : ℕ) : ℝ) / (4 * (stepInv : ℝ))))) *
              Real.exp (-(1 / (4 * (stepInv : ℝ)))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
        have h2 := mul_le_mul hQ hEm4 (Real.exp_pos _).le (by positivity)
        have h3 := le_ceilDivN_real (qErr * em4Hi) M20 hM20_nat
        push_cast at h3
        have h4 : ((qErr : ℝ) / (M20 : ℝ)) * ((em4Hi : ℝ) / (M20 : ℝ)) =
            (((qErr : ℝ) * (em4Hi : ℝ)) / (M20 : ℝ)) / (M20 : ℝ) := by ring
        rw [← h1, h4] at h2
        exact h2.trans (div_le_div_of_nonneg_right h3 hM20_pos.le)
      rcases eq_or_lt_of_le hjk with rfl | hlt_jk
      · have hlo_j : 110 ≤ binLo stepInv j := by
          unfold binLo; rw [le_div_iff₀ hsR]; exact_mod_cast (show 110 * stepInv ≤ j - 1 by lia)
        exact checkSwBinTail28Box_valid hGRH hs hlo_j hExp' hOm
          (by refine Eq.trans_le ?_ hQ; unfold binLo; congr 2; ring)
          (by refine Eq.trans_le ?_ hQ'; unfold binHi; congr 2; ring)
          (hbox_ge hkStart)
      · exact ih (j + 1) m' e' q' res (by lia) (by rwa [Nat.add_sub_cancel])
          (by rwa [Nat.add_sub_cancel]) hchk k hkStart (by lia) (by lia)

/-! ## Part 4: Master Validity Theorems for All 5 Switched Braun Prime Grids -/

private lemma init_exp0 (stepInv : ℕ) :
    Real.exp (((1 - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ≤ (M20 : ℝ) * (10 : ℝ) ^ ((0 : ℤ) - 20) := by
  simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.exp_zero, zero_sub]
  unfold M20; norm_num

private lemma init_em20 (stepInv : ℕ) :
    Real.exp (-(((1 - 1 : ℕ) : ℝ) / (2 * (stepInv : ℝ)))) ≤ (M20 : ℝ) / (M20 : ℝ) := by
  simp only [Nat.sub_self, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero]
  unfold M20; norm_num

private lemma init_q0 (stepInv : ℕ) :
    (12 / 5 : ℝ) * Real.exp (-(((1 - 1 : ℕ) : ℝ) / (4 * (stepInv : ℝ)))) ≤
      ((24 * 10000000000000000000 : ℕ) : ℝ) / (M20 : ℝ) := by
  simp only [Nat.sub_self, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  unfold M20; norm_num

theorem swBinTab16_valid {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 282) :
    SwBinFullValid 16 j (swBinTab16.get j) :=
  checkSwBinExactQuad_valid (Or.inl rfl) hj1 (by lia)
    (checkSwBinExactQuadRange_mem 282 1 j swBinTab16_exact_ok hj1 (by lia))

theorem swBinTab8_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 600) :
    SwBinFullValid 8 j (swBinTab8.get j) := by
  by_cases h152 : j ≤ 152
  · exact checkSwBinExactQuad_valid (Or.inr (Or.inl rfl)) hj1 (by lia)
      (checkSwBinExactQuadRange_mem 152 1 j swBinTab8_exact_ok hj1 (by lia))
  · have hPsi := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
    exact checkSwBinMid28Chunk_valid hPsi (by decide) (by decide)
      (by simpa using exp_eighth_le_E8_HI)
      (by simpa using one_sub_exp_neg_eighth_le)
      (by simpa [show (2 : ℝ) * 8 = 16 by norm_num] using exp_neg_sixteenth_bounds.2)
      (by simpa [show (2 : ℝ) * 8 = 16 by norm_num] using exp_neg_sixteenth_bounds.1)
      600 1 M20 0 M20 _ le_rfl (init_exp0 8) (init_em20 8) swBinTab8_mid_ok j (by lia) hj1 (by lia)

theorem swBinTab4_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 455) :
    SwBinFullValid 4 j (swBinTab4.get j) := by
  by_cases h76 : j ≤ 76
  · exact checkSwBinExactQuad_valid (Or.inr (Or.inr (Or.inl rfl))) hj1 (by lia)
      (checkSwBinExactQuadRange_mem 76 1 j swBinTab4_exact_ok hj1 (by lia))
  · have hPsi := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
    exact checkSwBinMid28Chunk_valid hPsi (by decide) (by decide)
      (by simpa using exp_quarter_le_E4_HI)
      (by simpa using one_sub_exp_neg_quarter_le)
      (by simpa [show (2 : ℝ) * 4 = 8 by norm_num] using exp_neg_eighth_le)
      (by simpa [show (2 : ℝ) * 4 = 8 by norm_num] using exp_neg_eighth_lo)
      455 1 M20 0 M20 _ le_rfl (init_exp0 4) (init_em20 4) swBinTab4_mid_ok j (by lia) hj1 (by lia)

theorem swBinTab2_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 587) :
    SwBinFullValid 2 j (swBinTab2.get j) := by
  by_cases h38 : j ≤ 38
  · exact checkSwBinExactQuad_valid (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hj1 (by lia)
      (checkSwBinExactQuadRange_mem 38 1 j swBinTab2_exact_ok hj1 (by lia))
  · by_cases h220 : j ≤ 220
    · have hPsi := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
      exact checkSwBinMid28Chunk_valid hPsi (by decide) (by decide)
        (by simpa using exp_half_le_E2_HI)
        (by simpa using one_sub_exp_neg_half_le)
        (by simpa [show (2 : ℝ) * 2 = 4 by norm_num] using exp_neg_quarter_le)
        (by simpa [show (2 : ℝ) * 2 = 4 by norm_num] using exp_neg_quarter_lo)
        220 1 M20 0 M20 _ le_rfl (init_exp0 2) (init_em20 2) swBinTab2_mid_ok j (by lia) hj1 (by lia)
    · exact checkSwBinTail28Chunk_valid hGRH (by decide) (by decide)
        (by simpa using exp_half_le_E2_HI)
        (by simpa using one_sub_exp_neg_half_le)
        (by simpa [show (4 : ℝ) * 2 = 8 by norm_num] using exp_neg_eighth_le)
        587 1 M20 0 (24 * 10000000000000000000) _ le_rfl (init_exp0 2) (init_q0 2)
        swBinTab2_tail_ok j (by lia) hj1 (by lia)

theorem swBinTab1_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 1199) :
    SwBinFullValid 1 j (swBinTab1.get j) := by
  by_cases h19 : j ≤ 19
  · exact checkSwBinExactQuad_valid (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hj1 (by lia)
      (checkSwBinExactQuadRange_mem 19 1 j swBinTab1_exact_ok hj1 (by lia))
  · by_cases h110 : j ≤ 110
    · have hPsi := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
      exact checkSwBinMid28Chunk_valid hPsi (by decide) (by decide)
        (by simpa using exp_one_le_E1_HI)
        (by simpa using one_sub_exp_neg_one_le)
        (by simpa [show (2 : ℝ) * 1 = 2 by norm_num] using exp_neg_half_mid_bounds.2)
        (by simpa [show (2 : ℝ) * 1 = 2 by norm_num] using exp_neg_half_mid_bounds.1)
        110 1 M20 0 M20 _ le_rfl (init_exp0 1) (init_em20 1) swBinTab1_mid_ok j (by lia) hj1 (by lia)
    · exact checkSwBinTail28Chunk_valid hGRH (by decide) (by decide)
        (by simpa using exp_one_le_E1_HI)
        (by simpa using one_sub_exp_neg_one_le)
        (by simpa [show (4 : ℝ) * 1 = 4 by norm_num] using exp_neg_quarter_le)
        1199 1 M20 0 (24 * 10000000000000000000) _ le_rfl (init_exp0 1) (init_q0 1)
        swBinTab1_tail_ok j (by lia) hj1 (by lia)

/-- Master dispatcher returning `SwBinFullValid si j (swBinOf si j)` across all 5 switched grids. -/
theorem swBinOf_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {si j : ℕ} (hj1 : 1 ≤ j)
    (hdom : (si = 16 ∧ j ≤ 282) ∨ (si = 8 ∧ j ≤ 600) ∨ (si = 4 ∧ j ≤ 455) ∨
            (si = 2 ∧ j ≤ 587) ∨ (si = 1 ∧ j ≤ 1199)) :
    SwBinFullValid si j (swBinOf si j) := by
  rcases hdom with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simpa [swBinOf] using swBinTab16_valid hj1 h
  · simpa [swBinOf] using swBinTab8_valid hGRH hj1 h
  · simpa [swBinOf] using swBinTab4_valid hGRH hj1 h
  · simpa [swBinOf] using swBinTab2_valid hGRH hj1 h
  · simpa [swBinOf] using swBinTab1_valid hGRH hj1 h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
