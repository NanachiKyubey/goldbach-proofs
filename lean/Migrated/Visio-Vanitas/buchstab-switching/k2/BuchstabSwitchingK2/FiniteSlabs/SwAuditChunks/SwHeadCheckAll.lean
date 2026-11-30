import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_19_F
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_16_47_T_S0_0
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_16_47_T_S0_1
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_16_47_T_S0_2
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_16_47_T_S1_0
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_16_47_T_S1_1
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_16_47_T_S1_2
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S0_0
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S0_1
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S0_2
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S0_3
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S0_4
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S1_0
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S1_1
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S1_2
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S1_3
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S1_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Aggregated Pure-Init Folded Head-Seed Certificates (`SwHeadCheckAll.lean`)

Stitches all 17 `decide +kernel` shards (`8_19_F`, `16_47_T` S0/S1, `8_47_{T,F}` S0/S1),
verifies `SwAuditData` array lengths and `princLo` array equalities across `sn ∈ 0..4`,
and exports clean per-capacity `checkCap5` / `checkPrincLo` theorems for `SwHeadSound.lean`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

/-- Clamped list lookup definitionally matching `SwHeadInterface.headRowAt`. -/
def headRowAtCore (rows : List (SwSci18 × SwSci18)) (k : Nat) : SwSci18 × SwSci18 :=
  rows.getD k (rows.getLastD (SwSci18.one, SwSci18.zero))

/-! ## 1. `SwAuditData` Lengths & `princLo` Equality Certificates -/

private theorem array_eq_of_toList {α : Type} {a b : Array α} (h : a.toList = b.toList) : a = b := by
  cases a; cases b; cases h; rfl

theorem hd_16_47_T_pr_eq :
    hd_16_47_T_1_pr = hd_16_47_T_0_pr ∧
    hd_16_47_T_2_pr = hd_16_47_T_0_pr ∧
    hd_16_47_T_3_pr = hd_16_47_T_0_pr ∧
    hd_16_47_T_4_pr = hd_16_47_T_0_pr :=
  ⟨array_eq_of_toList (by decide +kernel), array_eq_of_toList (by decide +kernel),
   array_eq_of_toList (by decide +kernel), array_eq_of_toList (by decide +kernel)⟩

theorem hd_8_47_pr_eq :
    hd_8_47_T_1_pr = hd_8_47_T_0_pr ∧
    hd_8_47_T_2_pr = hd_8_47_T_0_pr ∧
    hd_8_47_T_3_pr = hd_8_47_T_0_pr ∧
    hd_8_47_T_4_pr = hd_8_47_T_0_pr ∧
    hd_8_47_F_0_pr = hd_8_47_T_0_pr ∧
    hd_8_47_F_1_pr = hd_8_47_T_0_pr ∧
    hd_8_47_F_2_pr = hd_8_47_T_0_pr ∧
    hd_8_47_F_3_pr = hd_8_47_T_0_pr ∧
    hd_8_47_F_4_pr = hd_8_47_T_0_pr :=
  ⟨array_eq_of_toList (by decide +kernel), array_eq_of_toList (by decide +kernel),
   array_eq_of_toList (by decide +kernel), array_eq_of_toList (by decide +kernel),
   array_eq_of_toList (by decide +kernel), array_eq_of_toList (by decide +kernel),
   array_eq_of_toList (by decide +kernel), array_eq_of_toList (by decide +kernel),
   array_eq_of_toList (by decide +kernel)⟩

theorem hd_8_19_F_pr_eq :
    hd_8_19_F_1_pr = hd_8_19_F_0_pr ∧
    hd_8_19_F_2_pr = hd_8_19_F_0_pr ∧
    hd_8_19_F_3_pr = hd_8_19_F_0_pr ∧
    hd_8_19_F_4_pr = hd_8_19_F_0_pr :=
  ⟨array_eq_of_toList (by decide +kernel), array_eq_of_toList (by decide +kernel),
   array_eq_of_toList (by decide +kernel), array_eq_of_toList (by decide +kernel)⟩

theorem hd_16_47_T_lengths :
    hd_16_47_T_0_r0.toList.length = 688 ∧ hd_16_47_T_1_r0.toList.length = 688 ∧
    hd_16_47_T_2_r0.toList.length = 688 ∧ hd_16_47_T_3_r0.toList.length = 688 ∧
    hd_16_47_T_4_r0.toList.length = 688 ∧
    hd_16_47_T_0_r1.toList.length = 690 ∧ hd_16_47_T_1_r1.toList.length = 690 ∧
    hd_16_47_T_2_r1.toList.length = 690 ∧ hd_16_47_T_3_r1.toList.length = 690 ∧
    hd_16_47_T_4_r1.toList.length = 690 ∧
    hd_16_47_T_0_pr.toList.length = 688 := by
  decide +kernel

theorem hd_8_47_T_lengths :
    hd_8_47_T_0_r0.toList.length = 347 ∧ hd_8_47_T_1_r0.toList.length = 347 ∧
    hd_8_47_T_2_r0.toList.length = 347 ∧ hd_8_47_T_3_r0.toList.length = 347 ∧
    hd_8_47_T_4_r0.toList.length = 347 ∧
    hd_8_47_T_0_r1.toList.length = 348 ∧ hd_8_47_T_1_r1.toList.length = 348 ∧
    hd_8_47_T_2_r1.toList.length = 348 ∧ hd_8_47_T_3_r1.toList.length = 348 ∧
    hd_8_47_T_4_r1.toList.length = 348 ∧
    hd_8_47_T_0_pr.toList.length = 347 := by
  decide +kernel

theorem hd_8_47_F_lengths :
    hd_8_47_F_0_r0.toList.length = 347 ∧ hd_8_47_F_1_r0.toList.length = 347 ∧
    hd_8_47_F_2_r0.toList.length = 347 ∧ hd_8_47_F_3_r0.toList.length = 347 ∧
    hd_8_47_F_4_r0.toList.length = 347 ∧
    hd_8_47_F_0_r1.toList.length = 348 ∧ hd_8_47_F_1_r1.toList.length = 348 ∧
    hd_8_47_F_2_r1.toList.length = 348 ∧ hd_8_47_F_3_r1.toList.length = 348 ∧
    hd_8_47_F_4_r1.toList.length = 348 ∧
    hd_8_47_F_0_pr.toList.length = 347 := by
  decide +kernel

theorem hd_8_19_F_lengths :
    hd_8_19_F_0_r0.toList.length = 146 ∧ hd_8_19_F_1_r0.toList.length = 146 ∧
    hd_8_19_F_2_r0.toList.length = 146 ∧ hd_8_19_F_3_r0.toList.length = 146 ∧
    hd_8_19_F_4_r0.toList.length = 146 ∧
    hd_8_19_F_0_r1.toList.length = 145 ∧ hd_8_19_F_1_r1.toList.length = 145 ∧
    hd_8_19_F_2_r1.toList.length = 145 ∧ hd_8_19_F_3_r1.toList.length = 145 ∧
    hd_8_19_F_4_r1.toList.length = 145 ∧
    hd_8_19_F_0_pr.toList.length = 146 := by
  decide +kernel

/-! ## 2. Stitched Per-Capacity Certificates (`16_47_T`, `8_47_T`, `8_47_F`, `8_19_F`) -/

theorem check_16_47_T_s0_all (k : Nat) (hk : k ≤ 290) :
    step16T false true k
      (headRowAtCore hd_16_47_T_0_r0.toList k) (headRowAtCore hd_16_47_T_1_r0.toList k)
      (headRowAtCore hd_16_47_T_2_r0.toList k) (headRowAtCore hd_16_47_T_3_r0.toList k)
      (headRowAtCore hd_16_47_T_4_r0.toList k) (hd_16_47_T_0_pr.toList.getD k 0) = true := by
  unfold headRowAtCore
  by_cases h0 : k < 50
  · exact checkWin5_spec _ _ _ _ _ _ 0 50 _ _ _ _ _ _ check_16_47_T_s0_0 k (by lia) h0
  by_cases h1 : k < 75
  · exact checkWin5_spec _ _ _ _ _ _ 50 25 _ _ _ _ _ _ check_16_47_T_s0_50 k (by lia) h1
  by_cases h2 : k < 100
  · exact checkWin5_spec _ _ _ _ _ _ 75 25 _ _ _ _ _ _ check_16_47_T_s0_75 k (by lia) h2
  by_cases h3 : k < 125
  · exact checkWin5_spec _ _ _ _ _ _ 100 25 _ _ _ _ _ _ check_16_47_T_s0_100 k (by lia) h3
  by_cases h4 : k < 150
  · exact checkWin5_spec _ _ _ _ _ _ 125 25 _ _ _ _ _ _ check_16_47_T_s0_125 k (by lia) h4
  by_cases h5 : k < 166
  · exact checkWin5_spec _ _ _ _ _ _ 150 16 _ _ _ _ _ _ check_16_47_T_s0_150 k (by lia) h5
  by_cases h6 : k < 182
  · exact checkWin5_spec _ _ _ _ _ _ 166 16 _ _ _ _ _ _ check_16_47_T_s0_166 k (by lia) h6
  by_cases h7 : k < 198
  · exact checkWin5_spec _ _ _ _ _ _ 182 16 _ _ _ _ _ _ check_16_47_T_s0_182 k (by lia) h7
  by_cases h8 : k < 214
  · exact checkWin5_spec _ _ _ _ _ _ 198 16 _ _ _ _ _ _ check_16_47_T_s0_198 k (by lia) h8
  by_cases h9 : k < 230
  · exact checkWin5_spec _ _ _ _ _ _ 214 16 _ _ _ _ _ _ check_16_47_T_s0_214 k (by lia) h9
  by_cases h10 : k < 245
  · exact checkWin5_spec _ _ _ _ _ _ 230 15 _ _ _ _ _ _ check_16_47_T_s0_230 k (by lia) h10
  by_cases h11 : k < 260
  · exact checkWin5_spec _ _ _ _ _ _ 245 15 _ _ _ _ _ _ check_16_47_T_s0_245 k (by lia) h11
  by_cases h12 : k < 275
  · exact checkWin5_spec _ _ _ _ _ _ 260 15 _ _ _ _ _ _ check_16_47_T_s0_260 k (by lia) h12
  exact checkWin5_spec _ _ _ _ _ _ 275 16 _ _ _ _ _ _ check_16_47_T_s0_275 k (by lia) (by lia)

theorem check_16_47_T_s1_all (k : Nat) (hk : k ≤ 290) :
    step16T true false k
      (headRowAtCore hd_16_47_T_0_r1.toList k) (headRowAtCore hd_16_47_T_1_r1.toList k)
      (headRowAtCore hd_16_47_T_2_r1.toList k) (headRowAtCore hd_16_47_T_3_r1.toList k)
      (headRowAtCore hd_16_47_T_4_r1.toList k) (hd_16_47_T_0_pr.toList.getD k 0) = true := by
  unfold headRowAtCore
  by_cases h0 : k < 50
  · exact checkWin5_spec _ _ _ _ _ _ 0 50 _ _ _ _ _ _ check_16_47_T_s1_0 k (by lia) h0
  by_cases h1 : k < 75
  · exact checkWin5_spec _ _ _ _ _ _ 50 25 _ _ _ _ _ _ check_16_47_T_s1_50 k (by lia) h1
  by_cases h2 : k < 100
  · exact checkWin5_spec _ _ _ _ _ _ 75 25 _ _ _ _ _ _ check_16_47_T_s1_75 k (by lia) h2
  by_cases h3 : k < 125
  · exact checkWin5_spec _ _ _ _ _ _ 100 25 _ _ _ _ _ _ check_16_47_T_s1_100 k (by lia) h3
  by_cases h4 : k < 150
  · exact checkWin5_spec _ _ _ _ _ _ 125 25 _ _ _ _ _ _ check_16_47_T_s1_125 k (by lia) h4
  by_cases h5 : k < 166
  · exact checkWin5_spec _ _ _ _ _ _ 150 16 _ _ _ _ _ _ check_16_47_T_s1_150 k (by lia) h5
  by_cases h6 : k < 182
  · exact checkWin5_spec _ _ _ _ _ _ 166 16 _ _ _ _ _ _ check_16_47_T_s1_166 k (by lia) h6
  by_cases h7 : k < 198
  · exact checkWin5_spec _ _ _ _ _ _ 182 16 _ _ _ _ _ _ check_16_47_T_s1_182 k (by lia) h7
  by_cases h8 : k < 214
  · exact checkWin5_spec _ _ _ _ _ _ 198 16 _ _ _ _ _ _ check_16_47_T_s1_198 k (by lia) h8
  by_cases h9 : k < 230
  · exact checkWin5_spec _ _ _ _ _ _ 214 16 _ _ _ _ _ _ check_16_47_T_s1_214 k (by lia) h9
  by_cases h10 : k < 245
  · exact checkWin5_spec _ _ _ _ _ _ 230 15 _ _ _ _ _ _ check_16_47_T_s1_230 k (by lia) h10
  by_cases h11 : k < 260
  · exact checkWin5_spec _ _ _ _ _ _ 245 15 _ _ _ _ _ _ check_16_47_T_s1_245 k (by lia) h11
  by_cases h12 : k < 275
  · exact checkWin5_spec _ _ _ _ _ _ 260 15 _ _ _ _ _ _ check_16_47_T_s1_260 k (by lia) h12
  exact checkWin5_spec _ _ _ _ _ _ 275 16 _ _ _ _ _ _ check_16_47_T_s1_275 k (by lia) (by lia)

theorem check_8_47_dual_s0_all (k : Nat) (hk : k ≤ 270) :
    step8Dual false true k
      (headRowAtCore hd_8_47_T_0_r0.toList k) (headRowAtCore hd_8_47_T_1_r0.toList k)
      (headRowAtCore hd_8_47_T_2_r0.toList k) (headRowAtCore hd_8_47_T_3_r0.toList k)
      (headRowAtCore hd_8_47_T_4_r0.toList k)
      (headRowAtCore hd_8_47_F_0_r0.toList k) (headRowAtCore hd_8_47_F_1_r0.toList k)
      (headRowAtCore hd_8_47_F_2_r0.toList k) (headRowAtCore hd_8_47_F_3_r0.toList k)
      (headRowAtCore hd_8_47_F_4_r0.toList k) (hd_8_47_T_0_pr.toList.getD k 0) = true := by
  unfold headRowAtCore
  by_cases h0 : k < 25
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 0 25 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_0 k (by lia) h0
  by_cases h1 : k < 50
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 25 25 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_25 k (by lia) h1
  by_cases h2 : k < 67
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 50 17 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_50 k (by lia) h2
  by_cases h3 : k < 84
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 67 17 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_67 k (by lia) h3
  by_cases h4 : k < 100
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 84 16 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_84 k (by lia) h4
  by_cases h5 : k < 112
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 100 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_100 k (by lia) h5
  by_cases h6 : k < 124
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 112 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_112 k (by lia) h6
  by_cases h7 : k < 136
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 124 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_124 k (by lia) h7
  by_cases h8 : k < 148
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 136 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_136 k (by lia) h8
  by_cases h9 : k < 160
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 148 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_148 k (by lia) h9
  by_cases h10 : k < 170
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 160 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_160 k (by lia) h10
  by_cases h11 : k < 180
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 170 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_170 k (by lia) h11
  by_cases h12 : k < 190
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 180 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_180 k (by lia) h12
  by_cases h13 : k < 200
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 190 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_190 k (by lia) h13
  by_cases h14 : k < 210
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 200 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_200 k (by lia) h14
  by_cases h15 : k < 218
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 210 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_210 k (by lia) h15
  by_cases h16 : k < 226
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 218 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_218 k (by lia) h16
  by_cases h17 : k < 234
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 226 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_226 k (by lia) h17
  by_cases h18 : k < 242
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 234 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_234 k (by lia) h18
  by_cases h19 : k < 250
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 242 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_242 k (by lia) h19
  by_cases h20 : k < 257
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 250 7 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_250 k (by lia) h20
  by_cases h21 : k < 264
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 257 7 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_257 k (by lia) h21
  exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 264 7 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s0_264 k (by lia) (by lia)

theorem check_8_47_dual_s1_all (k : Nat) (hk : k ≤ 270) :
    step8Dual true false k
      (headRowAtCore hd_8_47_T_0_r1.toList k) (headRowAtCore hd_8_47_T_1_r1.toList k)
      (headRowAtCore hd_8_47_T_2_r1.toList k) (headRowAtCore hd_8_47_T_3_r1.toList k)
      (headRowAtCore hd_8_47_T_4_r1.toList k)
      (headRowAtCore hd_8_47_F_0_r1.toList k) (headRowAtCore hd_8_47_F_1_r1.toList k)
      (headRowAtCore hd_8_47_F_2_r1.toList k) (headRowAtCore hd_8_47_F_3_r1.toList k)
      (headRowAtCore hd_8_47_F_4_r1.toList k) (hd_8_47_T_0_pr.toList.getD k 0) = true := by
  unfold headRowAtCore
  by_cases h0 : k < 25
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 0 25 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_0 k (by lia) h0
  by_cases h1 : k < 50
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 25 25 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_25 k (by lia) h1
  by_cases h2 : k < 67
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 50 17 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_50 k (by lia) h2
  by_cases h3 : k < 84
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 67 17 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_67 k (by lia) h3
  by_cases h4 : k < 100
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 84 16 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_84 k (by lia) h4
  by_cases h5 : k < 112
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 100 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_100 k (by lia) h5
  by_cases h6 : k < 124
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 112 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_112 k (by lia) h6
  by_cases h7 : k < 136
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 124 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_124 k (by lia) h7
  by_cases h8 : k < 148
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 136 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_136 k (by lia) h8
  by_cases h9 : k < 160
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 148 12 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_148 k (by lia) h9
  by_cases h10 : k < 170
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 160 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_160 k (by lia) h10
  by_cases h11 : k < 180
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 170 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_170 k (by lia) h11
  by_cases h12 : k < 190
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 180 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_180 k (by lia) h12
  by_cases h13 : k < 200
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 190 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_190 k (by lia) h13
  by_cases h14 : k < 210
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 200 10 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_200 k (by lia) h14
  by_cases h15 : k < 218
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 210 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_210 k (by lia) h15
  by_cases h16 : k < 226
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 218 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_218 k (by lia) h16
  by_cases h17 : k < 234
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 226 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_226 k (by lia) h17
  by_cases h18 : k < 242
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 234 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_234 k (by lia) h18
  by_cases h19 : k < 250
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 242 8 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_242 k (by lia) h19
  by_cases h20 : k < 257
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 250 7 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_250 k (by lia) h20
  by_cases h21 : k < 264
  · exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 257 7 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_257 k (by lia) h21
  exact checkWinDual_spec _ _ _ _ _ _ _ _ _ _ _ 264 7 _ _ _ _ _ _ _ _ _ _ _ check_8_47_s1_264 k (by lia) (by lia)

theorem check_8_47_F_s0_all (k : Nat) (hk : k ≤ 286) :
    step8F false true k
      (headRowAtCore hd_8_47_F_0_r0.toList k) (headRowAtCore hd_8_47_F_1_r0.toList k)
      (headRowAtCore hd_8_47_F_2_r0.toList k) (headRowAtCore hd_8_47_F_3_r0.toList k)
      (headRowAtCore hd_8_47_F_4_r0.toList k) (hd_8_47_F_0_pr.toList.getD k 0) = true := by
  by_cases hle : k ≤ 270
  · have hd := check_8_47_dual_s0_all k hle
    rw [hd_8_47_pr_eq.2.2.2.2.1]
    simp only [step8Dual, checkOne14Dual, step8F, checkOne14, Bool.and_eq_true] at hd ⊢
    exact ⟨hd.1.1, hd.2⟩
  · unfold headRowAtCore
    by_cases h1 : k < 279
    · exact checkWin5_spec _ _ _ _ _ _ 271 8 _ _ _ _ _ _ check_8_47_s0_271 k (by lia) h1
    · exact checkWin5_spec _ _ _ _ _ _ 279 8 _ _ _ _ _ _ check_8_47_s0_279 k (by lia) (by lia)

theorem check_8_47_F_s1_all (k : Nat) (hk : k ≤ 286) :
    step8F true false k
      (headRowAtCore hd_8_47_F_0_r1.toList k) (headRowAtCore hd_8_47_F_1_r1.toList k)
      (headRowAtCore hd_8_47_F_2_r1.toList k) (headRowAtCore hd_8_47_F_3_r1.toList k)
      (headRowAtCore hd_8_47_F_4_r1.toList k) (hd_8_47_F_0_pr.toList.getD k 0) = true := by
  by_cases hle : k ≤ 270
  · have hd := check_8_47_dual_s1_all k hle
    simp only [step8Dual, checkOne14Dual, step8F, checkOne14, Bool.and_eq_true] at hd ⊢
    exact ⟨rfl, hd.2⟩
  · unfold headRowAtCore
    by_cases h1 : k < 279
    · exact checkWin5_spec _ _ _ _ _ _ 271 8 _ _ _ _ _ _ check_8_47_s1_271 k (by lia) h1
    · exact checkWin5_spec _ _ _ _ _ _ 279 8 _ _ _ _ _ _ check_8_47_s1_279 k (by lia) (by lia)

theorem check_8_47_T_s0_all (k : Nat) (hk : k ≤ 270) :
    checkOne14 denom8 denom8Hi denomS8 getMobLo8 blk8HiRev pw8T false true k
      (headRowAtCore hd_8_47_T_0_r0.toList k) (headRowAtCore hd_8_47_T_1_r0.toList k)
      (headRowAtCore hd_8_47_T_2_r0.toList k) (headRowAtCore hd_8_47_T_3_r0.toList k)
      (headRowAtCore hd_8_47_T_4_r0.toList k) (hd_8_47_T_0_pr.toList.getD k 0) = true := by
  have hd := check_8_47_dual_s0_all k hk
  simp only [step8Dual, checkOne14Dual, checkOne14, Bool.and_eq_true] at hd ⊢
  exact hd.1

theorem check_8_47_T_s1_all (k : Nat) (hk : k ≤ 270) :
    checkOne14 denom8 denom8Hi denomS8 getMobLo8 blk8HiRev pw8T true false k
      (headRowAtCore hd_8_47_T_0_r1.toList k) (headRowAtCore hd_8_47_T_1_r1.toList k)
      (headRowAtCore hd_8_47_T_2_r1.toList k) (headRowAtCore hd_8_47_T_3_r1.toList k)
      (headRowAtCore hd_8_47_T_4_r1.toList k) (hd_8_47_T_0_pr.toList.getD k 0) = true := by
  have hd := check_8_47_dual_s1_all k hk
  simp only [step8Dual, checkOne14Dual, checkOne14, Bool.and_eq_true] at hd ⊢
  exact hd.1

theorem check_8_19_F_s0_all (k : Nat) (hk : k ≤ 145) :
    step19F false true k
      (headRowAtCore hd_8_19_F_0_r0.toList k) (headRowAtCore hd_8_19_F_1_r0.toList k)
      (headRowAtCore hd_8_19_F_2_r0.toList k) (headRowAtCore hd_8_19_F_3_r0.toList k)
      (headRowAtCore hd_8_19_F_4_r0.toList k) (hd_8_19_F_0_pr.toList.getD k 0) = true := by
  unfold headRowAtCore
  by_cases h0 : k < 73
  · exact checkWin5_spec _ _ _ _ _ _ 0 73 _ _ _ _ _ _ check_8_19_F_s0_a k (by lia) h0
  · exact checkWin5_spec _ _ _ _ _ _ 73 73 _ _ _ _ _ _ check_8_19_F_s0_b k (by lia) (by lia)

theorem check_8_19_F_s1_all (k : Nat) (hk : k ≤ 144) :
    step19F true false k
      (headRowAtCore hd_8_19_F_0_r1.toList k) (headRowAtCore hd_8_19_F_1_r1.toList k)
      (headRowAtCore hd_8_19_F_2_r1.toList k) (headRowAtCore hd_8_19_F_3_r1.toList k)
      (headRowAtCore hd_8_19_F_4_r1.toList k) (hd_8_19_F_0_pr.toList.getD k 0) = true := by
  unfold headRowAtCore
  by_cases h0 : k < 73
  · exact checkWin5_spec _ _ _ _ _ _ 0 73 _ _ _ _ _ _ check_8_19_F_s1_a k (by lia) h0
  · exact checkWin5_spec _ _ _ _ _ _ 73 72 _ _ _ _ _ _ check_8_19_F_s1_b k (by lia) (by lia)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
