import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Fast Table Evaluation & Chunk-Check Core for Certified Tilted-SWAR Moments (pure `Init`)

Pre-evaluates each of the 30 trajectories into a `MapTree (SwSci18 × SwSci18)` using
multiplicative `mEPosPow` untilt (`O(cap)` multiplications, calling `expPosHiSci18` once per
trajectory instead of per cell) and direct `hd_*_pr` principal-mass tables (avoiding
`Array.toList` on `rows0/rows1` inside `getSwHeadSeed`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. `O(1)` Packed-Chunk Lane Extraction -/

private theorem one_shl_eq_pow_e (n : Nat) : 1 <<< n = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem testBit_mUnpack160 (x : Nat) :
    ∀ n i, (mUnpack160 x n).testBit i =
      (decide (i / MW < n) && decide (i % MW < MH) && x.testBit (MH * (i / MW) + i % MW))
  | 0, i => by simp [mUnpack160]
  | n + 1, i => by
    unfold mUnpack160
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
      one_shl_eq_pow_e, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < MW
    · have hdiv : i / MW = 0 := Nat.div_eq_of_lt hi
      have hmod : i % MW = i := Nat.mod_eq_of_lt hi
      have hge : ¬ MW ≤ i := by lia
      simp only [hge, decide_false, Bool.false_and, Bool.false_or, hdiv, hmod,
        Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add, Bool.and_comm]
    · have hge : MW ≤ i := by lia
      have hlt_mh : ¬ i < MH := by unfold MH MW at *; lia
      have hdiv : i / MW = (i - MW) / MW + 1 := by
        rw [← Nat.add_div_right (i - MW) (by decide : 0 < MW), Nat.sub_add_cancel hge]
      have hmod : i % MW = (i - MW) % MW := by
        rw [← Nat.add_mod_right (i - MW) MW, Nat.sub_add_cancel hge]
      rw [testBit_mUnpack160 (x >>> MH) n (i - MW), Nat.testBit_shiftRight]
      have hidx : MH + (MH * ((i - MW) / MW) + (i - MW) % MW) =
          MH * ((i - MW) / MW + 1) + (i - MW) % MW := by
        rw [Nat.mul_add, Nat.mul_one]; lia
      have hlt_iff : (i - MW) / MW + 1 < n + 1 ↔ (i - MW) / MW < n := Nat.add_lt_add_iff_right
      simp only [hge, decide_true, Bool.true_and, hlt_mh, decide_false, Bool.and_false,
        Bool.or_false, hdiv, hmod, hidx, hlt_iff]

private theorem mUnpackL_cons (c : Nat) (rest : List Nat) :
    mUnpackL (c :: rest) = (mUnpackL rest <<< (MW * 32)) ||| mUnpack160 c 32 := rfl

private theorem testBit_or_comb (W H K : Nat) (hW : 0 < W) (hK : 0 < K)
    (a b c : Nat) (rest : List Nat) (i : Nat)
    (ha : a.testBit (i - W * K) =
      (decide ((i - W * K) % W < H) &&
        (rest.getD ((i - W * K) / W / K) 0).testBit
          (H * ((i - W * K) / W % K) + (i - W * K) % W)))
    (hb : b.testBit i =
      (decide (i / W < K) && decide (i % W < H) && c.testBit (H * (i / W) + i % W))) :
    ((a <<< (W * K)) ||| b).testBit i =
      (decide (i % W < H) && ((c :: rest).getD (i / W / K) 0).testBit (H * (i / W % K) + i % W)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, hb]
  by_cases hi : i < W * K
  · have hge : ¬ W * K ≤ i := Nat.not_le.mpr hi
    have hq : i / W < K := Nat.div_lt_of_lt_mul hi
    have hqK : i / W / K = 0 := Nat.div_eq_of_lt hq
    have hrK : i / W % K = i / W := Nat.mod_eq_of_lt hq
    simp only [hge, decide_false, Bool.false_and, Bool.false_or, hq, decide_true,
      Bool.true_and, hqK, hrK, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
  · have hge : W * K ≤ i := Nat.le_of_not_lt hi
    have hdiv : i / W = (i - W * K) / W + K := by
      rw [← Nat.add_mul_div_right (i - W * K) K hW, Nat.mul_comm K W, Nat.sub_add_cancel hge]
    have hmod : i % W = (i - W * K) % W := by
      rw [← Nat.add_mul_mod_self_right (i - W * K) K W, Nat.mul_comm K W, Nat.sub_add_cancel hge]
    have hnotK : ¬ i / W < K := by
      rw [hdiv]; exact Nat.not_lt.mpr (Nat.le_add_left K _)
    have hqK : i / W / K = (i - W * K) / W / K + 1 := by
      rw [hdiv, Nat.add_div_right _ hK]
    have hrK : i / W % K = (i - W * K) / W % K := by
      rw [hdiv, Nat.add_mod_right]
    rw [ha]
    simp only [hge, decide_true, Bool.true_and, hnotK, decide_false, Bool.false_and,
      Bool.or_false, hqK, hrK, hmod, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

private theorem testBit_mUnpackL (l : List Nat) :
    ∀ i, (mUnpackL l).testBit i =
      (decide (i % MW < MH) && (l.getD (i / MW / 32) 0).testBit (MH * (i / MW % 32) + i % MW)) := by
  induction l with
  | nil => intro i; simp [mUnpackL]
  | cons c rest ih =>
    intro i
    rw [mUnpackL_cons]
    exact testBit_or_comb MW MH 32 (by decide) (by decide)
      (mUnpackL rest) (mUnpack160 c 32) c rest i (ih _) (testBit_mUnpack160 c 32 i)

/-- Direct `O(1)` lane extraction from a 32-lane chunked checkpoint list. -/
def mLaneRawL (l : List Nat) (k : Nat) : Nat :=
  ((l.getD (k / 32) 0) >>> (MH * (k % 32))) &&& ((1 <<< MH) - 1)

theorem mLaneRaw_mUnpackL (l : List Nat) (k : Nat) : mLaneRaw (mUnpackL l) k = mLaneRawL l k := by
  apply Nat.eq_of_testBit_eq
  intro b
  unfold mLaneRaw mLaneRawL
  rw [one_shl_eq_pow_e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_mUnpackL,
      Nat.testBit_and, Nat.testBit_shiftRight, one_shl_eq_pow_e, Nat.testBit_two_pow_sub_one]
  by_cases hbm : b < MH
  · have hbw : b < MW := Nat.lt_trans hbm (by decide : MH < MW)
    have hdiv : (MW * k + b) / MW = k := by
      rw [Nat.mul_add_div (by decide : 0 < MW), Nat.div_eq_of_lt hbw, Nat.add_zero]
    have hmod : (MW * k + b) % MW = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
    simp only [hbw, hbm, decide_true, Bool.true_and, Bool.and_true, hdiv, hmod]
  · by_cases hbw : b < MW
    · have hmod : (MW * k + b) % MW = b := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
      simp only [hbw, hbm, decide_true, decide_false, Bool.false_and, Bool.and_false, hmod]
    · simp only [hbw, hbm, decide_false, Bool.false_and, Bool.and_false]

/-! ## 2. Fast Principal-Mass Table Lookup Matching `momPrincLo` -/

/-- Direct `princLo` list for each folded head config (avoids `rows0.toList` in `getSwHeadSeed`). -/
def momPrincArr (si fp : Nat) (prim : Bool) (sn : Nat) : List Int :=
  if fp == 0 then [SW18]
  else match si, fp, prim, sn with
  | 16, 47, true, 0 => SwAuditData.hd_16_47_T_0_pr.toList
  | 16, 47, true, 1 => SwAuditData.hd_16_47_T_1_pr.toList
  | 16, 47, true, 2 => SwAuditData.hd_16_47_T_2_pr.toList
  | 16, 47, true, 3 => SwAuditData.hd_16_47_T_3_pr.toList
  | 16, 47, true, 4 => SwAuditData.hd_16_47_T_4_pr.toList
  | 8, 47, true, 0 => SwAuditData.hd_8_47_T_0_pr.toList
  | 8, 47, true, 1 => SwAuditData.hd_8_47_T_1_pr.toList
  | 8, 47, true, 2 => SwAuditData.hd_8_47_T_2_pr.toList
  | 8, 47, true, 3 => SwAuditData.hd_8_47_T_3_pr.toList
  | 8, 47, true, 4 => SwAuditData.hd_8_47_T_4_pr.toList
  | 8, 47, false, 0 => SwAuditData.hd_8_47_F_0_pr.toList
  | 8, 47, false, 1 => SwAuditData.hd_8_47_F_1_pr.toList
  | 8, 47, false, 2 => SwAuditData.hd_8_47_F_2_pr.toList
  | 8, 47, false, 3 => SwAuditData.hd_8_47_F_3_pr.toList
  | 8, 47, false, 4 => SwAuditData.hd_8_47_F_4_pr.toList
  | 8, 19, false, 0 => SwAuditData.hd_8_19_F_0_pr.toList
  | 8, 19, false, 1 => SwAuditData.hd_8_19_F_1_pr.toList
  | 8, 19, false, 2 => SwAuditData.hd_8_19_F_2_pr.toList
  | 8, 19, false, 3 => SwAuditData.hd_8_19_F_3_pr.toList
  | 8, 19, false, 4 => SwAuditData.hd_8_19_F_4_pr.toList
  | _, _, _, _ => [SW18]

def momPrincAt (pr : List Int) (k : Nat) : Int :=
  pr.getD (min k (pr.length - 1)) 0

private theorem array_getD_eq_toList_getD (a : Array Int) (k : Nat) :
    a.toList.getD (min k (a.toList.length - 1)) 0 = a.getD (min k (a.size - 1)) 0 := by
  have hlen : a.toList.length = a.size := Array.length_toList
  rw [hlen]
  unfold Array.getD
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact h), Option.getD_some]
    rfl
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; lia), Option.getD_none]

private theorem momPrincLo_eq_of_seed {si fp sn k : Nat} {prim : Bool} {sd : SwHeadSeed}
    (h : SwAuditData.getSwHeadSeed si fp prim sn k = some sd) :
    momPrincLo si fp prim sn k = sd.princLo := by
  unfold momPrincLo; rw [h]

theorem momPrincAt_eq_momPrincLo (si fp : Nat) (prim : Bool) (sn k : Nat) :
    momPrincAt (momPrincArr si fp prim sn) k = momPrincLo si fp prim sn k := by
  unfold momPrincAt momPrincArr
  by_cases hfp : fp = 0
  · subst hfp; unfold momPrincLo SwAuditData.getSwHeadSeed; simp
  · have hbf : (fp == 0) = false := beq_false_of_ne hfp
    rw [hbf, ite_eq_right Bool.false_ne_true]
    split
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 16 47 true 0 k = some (SwAuditData.seed_16_47_T_0 k))]; unfold SwAuditData.seed_16_47_T_0; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 16 47 true 1 k = some (SwAuditData.seed_16_47_T_1 k))]; unfold SwAuditData.seed_16_47_T_1; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 16 47 true 2 k = some (SwAuditData.seed_16_47_T_2 k))]; unfold SwAuditData.seed_16_47_T_2; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 16 47 true 3 k = some (SwAuditData.seed_16_47_T_3 k))]; unfold SwAuditData.seed_16_47_T_3; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 16 47 true 4 k = some (SwAuditData.seed_16_47_T_4 k))]; unfold SwAuditData.seed_16_47_T_4; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 true 0 k = some (SwAuditData.seed_8_47_T_0 k))]; unfold SwAuditData.seed_8_47_T_0; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 true 1 k = some (SwAuditData.seed_8_47_T_1 k))]; unfold SwAuditData.seed_8_47_T_1; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 true 2 k = some (SwAuditData.seed_8_47_T_2 k))]; unfold SwAuditData.seed_8_47_T_2; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 true 3 k = some (SwAuditData.seed_8_47_T_3 k))]; unfold SwAuditData.seed_8_47_T_3; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 true 4 k = some (SwAuditData.seed_8_47_T_4 k))]; unfold SwAuditData.seed_8_47_T_4; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 false 0 k = some (SwAuditData.seed_8_47_F_0 k))]; unfold SwAuditData.seed_8_47_F_0; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 false 1 k = some (SwAuditData.seed_8_47_F_1 k))]; unfold SwAuditData.seed_8_47_F_1; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 false 2 k = some (SwAuditData.seed_8_47_F_2 k))]; unfold SwAuditData.seed_8_47_F_2; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 false 3 k = some (SwAuditData.seed_8_47_F_3 k))]; unfold SwAuditData.seed_8_47_F_3; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 47 false 4 k = some (SwAuditData.seed_8_47_F_4 k))]; unfold SwAuditData.seed_8_47_F_4; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 19 false 0 k = some (SwAuditData.seed_8_19_F_0 k))]; unfold SwAuditData.seed_8_19_F_0; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 19 false 1 k = some (SwAuditData.seed_8_19_F_1 k))]; unfold SwAuditData.seed_8_19_F_1; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 19 false 2 k = some (SwAuditData.seed_8_19_F_2 k))]; unfold SwAuditData.seed_8_19_F_2; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 19 false 3 k = some (SwAuditData.seed_8_19_F_3 k))]; unfold SwAuditData.seed_8_19_F_3; dsimp only
    · rw [array_getD_eq_toList_getD, momPrincLo_eq_of_seed (by unfold SwAuditData.getSwHeadSeed; rfl : SwAuditData.getSwHeadSeed 8 19 false 4 k = some (SwAuditData.seed_8_19_F_4 k))]; unfold SwAuditData.seed_8_19_F_4; dsimp only
    · unfold momPrincLo SwAuditData.getSwHeadSeed; rw [hbf, ite_eq_right Bool.false_ne_true]; split <;> simp_all

/-! ## 3. Multiplicative Untilt & Tree-Table Evaluation Checker -/

/-- Single-step untilt factor `≥ exp((4 - sn) / (4 * si))`. -/
def mEPosStep (si sn : Nat) : SwSci18 :=
  if sn == 4 then SwSci18.one else expPosHiSci18 (4 - sn) (4 * si)

/-- Iterated `k`-step untilt factor `≥ exp(k * (4 - sn) / (4 * si))`. -/
def mEPosPow (si sn : Nat) : Nat → SwSci18
  | 0 => SwSci18.one
  | k + 1 => (mEPosPow si sn k).mul (mEPosStep si sn)

/-- Exact evaluated `(countBound, logBound)` pair at capacity `cap` using `mEPosPow`. -/
def momEvalPowAt (si fp : Nat) (prim : Bool) (sn cap b0 d0 : Nat) : SwSci18 × SwSci18 :=
  let u := mEPosPow si sn cap
  let bSci := (fixToSwSci18 (mLaneRaw b0 cap)).mul u
  let dSci := (fixToSwSci18 (mLaneRaw d0 cap)).mul u
  (bSci.sub18Lo (momPrincLo si fp prim sn cap), dSci.divNatCeil si)

/-- Verifies a precomputed `MapTree (SwSci18 × SwSci18)` matches `momEvalPowAt` at every `k = k0..k0+n-1`. -/
def mEvalCheckTree (si : Nat) (ePos : SwSci18) (b0L d0L : List Nat) (pr : List Int)
    (tab : MapTree (SwSci18 × SwSci18)) : Nat → Nat → SwSci18 → Bool
  | 0, _, _ => true
  | n + 1, k, curPos =>
    let bSci := (fixToSwSci18 (mLaneRawL b0L k)).mul curPos
    let dSci := (fixToSwSci18 (mLaneRawL d0L k)).mul curPos
    let pLo := momPrincAt pr k
    (tab.get k == some (bSci.sub18Lo pLo, dSci.divNatCeil si)) &&
      mEvalCheckTree si ePos b0L d0L pr tab n (k + 1) (curPos.mul ePos)

private theorem mEvalCheckTree_go (si fp : Nat) (prim : Bool) (sn : Nat)
    (b0L d0L : List Nat) (tab : MapTree (SwSci18 × SwSci18)) :
    ∀ n k0,
      mEvalCheckTree si (mEPosStep si sn) b0L d0L (momPrincArr si fp prim sn) tab n k0 (mEPosPow si sn k0) = true →
      ∀ t < n, tab.get (k0 + t) = some (momEvalPowAt si fp prim sn (k0 + t) (mUnpackL b0L) (mUnpackL d0L))
  | 0, _, _, _, ht => by cases ht
  | n + 1, k0, h, t, ht => by
    unfold mEvalCheckTree at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases t with
    | zero =>
      rw [Nat.add_zero, h.1]
      unfold momEvalPowAt
      rw [mLaneRaw_mUnpackL, mLaneRaw_mUnpackL, momPrincAt_eq_momPrincLo]
    | succ t' =>
      have hrec := mEvalCheckTree_go si fp prim sn b0L d0L tab n (k0 + 1) h.2 t' (by lia)
      have hidx : k0 + 1 + t' = k0 + (t' + 1) := by lia
      rw [hidx] at hrec; exact hrec

theorem mEvalCheckTree_sound {si fp : Nat} {prim : Bool} {sn maxCap : Nat}
    {b0L d0L : List Nat} {tab : MapTree (SwSci18 × SwSci18)}
    (h : mEvalCheckTree si (mEPosStep si sn) b0L d0L (momPrincArr si fp prim sn) tab (maxCap + 1) 0 SwSci18.one = true) :
    ∀ k ≤ maxCap, tab.get k = some (momEvalPowAt si fp prim sn k (mUnpackL b0L) (mUnpackL d0L)) := fun k hk => by
  have h1 := mEvalCheckTree_go si fp prim sn b0L d0L tab (maxCap + 1) 0 h k (by lia)
  simpa using h1

/-! ## 4. Head-Seed & Bin Normalization Checks + Group Target Helpers -/

def headSeedNormOk (sd : SwHeadSeed) : Bool :=
  sd.rows0.all (fun r => bleInt 0 r.1.mant && bltInt r.1.mant SWSCI18_HI && bltInt r.1.exp10 1000000 &&
                         bleInt 0 r.2.mant && bltInt r.2.mant SWSCI18_HI && bltInt r.2.exp10 1000000) &&
  sd.rows1.all (fun r => bleInt 0 r.1.mant && bltInt r.1.mant SWSCI18_HI && bltInt r.1.exp10 1000000 &&
                         bleInt 0 r.2.mant && bltInt r.2.mant SWSCI18_HI && bltInt r.2.exp10 1000000)

def allHeadSeedsNormOk : Bool :=
  ([(16, 47, true, 290), (8, 47, true, 270), (8, 47, false, 286), (8, 19, false, 566)] : List (Nat × Nat × Bool × Nat)).all
    fun (si, fp, prim, cap) =>
      ([0, 1, 2, 3, 4] : List Nat).all fun sn =>
        match SwAuditData.getSwHeadSeed si fp prim sn cap with
        | none => false
        | some sd => headSeedNormOk sd

theorem allHeadSeedsNorm_ok : allHeadSeedsNormOk = true := by decide +kernel

def swBinNormOk (b : SwBin18) : Bool :=
  Nat.ble b.exactCount 1000000000 && Nat.ble b.small.length 1000000 &&
  bleInt 0 b.restCountSci.mant && bltInt b.restCountSci.mant SWSCI18_HI &&
  bltInt b.restCountSci.exp10 1000000

def allSwBinsNormOk : Bool :=
  ([(16, 96), (8, 265), (4, 211), (2, 286), (1, 603)] : List (Nat × Nat)).all fun (si, mx) =>
    (List.range mx).all fun i => swBinNormOk (swBinOf si (i + 1))

theorem allSwBinsNorm_ok : allSwBinsNormOk = true := by decide +kernel

/-- The `sn`-th moment target `(countSciHi, logSciHi)` of a switch group (`sn ∈ 0..4`). -/
def swGroupMomentTarget (g : SwitchGroupCert) : Nat → SciHi × SciHi
  | 0 => g.m0
  | 1 => g.mQuarter
  | 2 => g.mHalf
  | 3 => g.mThreeQuarter
  | _ => g.m1

def momTargetNonzero (tgt : SciHi × SciHi) : Bool :=
  !(tgt.1 == SciHi.zero && tgt.2 == SciHi.zero)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
