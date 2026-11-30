import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertAudit
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwarCore
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_8_19
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_8_47_s0a
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_8_47_s0a2
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_8_47_s0b
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_8_47_s1a
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_8_47_s1b
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_16_47_s0a
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_16_47_s0b
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_16_47_s0c
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_16_47_s0d
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_16_47_s1a
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_16_47_s1b
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_16_47_s1c
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_16_47_s1d

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of GMP-SWAR Folded Head-Profile Certificates (`HeadProfSwarSound.lean`)

Proves that every pure-`Init` SWAR slice certificate (`HeadProfSwarCore.checkSlice = true`)
implies exact equality with `OrdinaryCertCheck.evalHeadProfileAt` on `[kLo, kHi]`, combines
the sharded slice certificates covering `[0, maxThreshUB]` with exact saturation beyond
`maxThreshUB`, and invokes `OrdinaryCertAudit.evalHeadProfileAt_sound` to discharge
`foldedHeadProf18_valid` for all 6 `(stepInv, foldPrime, prim)` configurations.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open HeadProfSwar

section SwarBitAlgebra

/-- Pack `N` lanes of width `W` bits into a single natural number. -/
private def packW (W N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, f i * (2 ^ W) ^ i

/-- Pack `N` standard `B`-bit SWAR lanes. -/
private abbrev packVec (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  packW B N f

private lemma packW_zero (W : ℕ) (f : ℕ → ℕ) : packW W 0 f = 0 := by
  simp [packW]

private lemma packW_one (W : ℕ) (f : ℕ → ℕ) : packW W 1 f = f 0 := by
  simp [packW]

private lemma packW_congr {W N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, f i = g i) :
    packW W N f = packW W N g := by
  unfold packW
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

private lemma packW_add (W N : ℕ) (f g : ℕ → ℕ) :
    packW W N f + packW W N g = packW W N (fun i => f i + g i) := by
  simp only [packW, ← Finset.sum_add_distrib, add_mul]

private lemma packW_sub {W N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, g i ≤ f i) :
    packW W N f - packW W N g = packW W N (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [packW_add]
  exact packW_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm

private lemma packW_mul_left (W N c : ℕ) (f : ℕ → ℕ) :
    c * packW W N f = packW W N (fun i => c * f i) := by
  simp only [packW, Finset.mul_sum, mul_assoc]

private lemma packW_mul_right (W N c : ℕ) (f : ℕ → ℕ) :
    packW W N f * c = packW W N (fun i => f i * c) := by
  simp only [packW, Finset.sum_mul, mul_right_comm]

private lemma packVec_split (M : ℕ) (f : ℕ → ℕ) :
    packVec (M + M) f = packVec M f + (packVec M (fun i => f (M + i)) <<< (M * B)) := by
  simp only [packVec, packW, Finset.sum_range_add, Nat.shiftLeft_eq, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_mul]
  ring

private lemma packW_lt (W N : ℕ) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ W) :
    packW W N f < (2 ^ W) ^ N := by
  induction N with
  | zero => simp [packW]
  | succ n ih =>
    simp only [packW, Finset.sum_range_succ, pow_succ]
    have h1 : packW W n f < (2 ^ W) ^ n := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f n + 1 ≤ 2 ^ W := hf n (Nat.lt_succ_self n)
    have h3 : (f n + 1) * (2 ^ W) ^ n ≤ 2 ^ W * (2 ^ W) ^ n := Nat.mul_le_mul_right _ h2
    have h4 : f n * (2 ^ W) ^ n + (2 ^ W) ^ n = (f n + 1) * (2 ^ W) ^ n := by ring
    have h5 : (2 ^ W) ^ n * 2 ^ W = 2 ^ W * (2 ^ W) ^ n := mul_comm _ _
    unfold packW at h1
    lia

private lemma testBit_add_mul_two_pow {a b s : ℕ} (ha : a < 2 ^ s) (k : ℕ) :
    (a + b * 2 ^ s).testBit k = if k < s then a.testBit k else b.testBit (k - s) := by
  by_cases hks : k < s
  · simp only [hks, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hsub : s = k + ((s - k - 1) + 1) := by lia
    have hpow : 2 ^ s = 2 ^ k * (2 * 2 ^ (s - k - 1)) := by
      conv_lhs => rw [hsub, pow_add, pow_succ']
    have hdiv : (a + b * 2 ^ s) / 2 ^ k = a / 2 ^ k + b * (2 * 2 ^ (s - k - 1)) := by
      rw [hpow, ← mul_assoc, mul_comm b (2 ^ k), mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    rw [hdiv]
    have hmod : (a / 2 ^ k + b * (2 * 2 ^ (s - k - 1))) % 2 = (a / 2 ^ k) % 2 := by
      rw [show b * (2 * 2 ^ (s - k - 1)) = 2 * (b * 2 ^ (s - k - 1)) by ring,
        Nat.add_mul_mod_self_left]
    rw [hmod]
  · simp only [hks, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hks' : k = s + (k - s) := by lia
    have hdiv : (a + b * 2 ^ s) / 2 ^ k = b / 2 ^ (k - s) := by
      conv_lhs => rw [hks', pow_add, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private lemma testBit_packW (W : ℕ) (hW : 0 < W) (N : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ W) (k : ℕ) :
    (packW W N f).testBit k = if k / W < N then (f (k / W)).testBit (k % W) else false := by
  induction N with
  | zero => simp [packW]
  | succ n ih =>
    have hstep : packW W (n + 1) f = packW W n f + f n * 2 ^ (n * W) := by
      simp only [packW, Finset.sum_range_succ, pow_mul, mul_comm n W]
    have hlt : packW W n f < 2 ^ (n * W) := by
      rw [mul_comm n W, pow_mul]
      exact packW_lt W n f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    rw [hstep, testBit_add_mul_two_pow hlt]
    by_cases hk : k < n * W
    · have hdiv_lt : k / W < n := (Nat.div_lt_iff_lt_mul hW).mpr hk
      have hdiv_lt' : k / W < n + 1 := Nat.lt_succ_of_lt hdiv_lt
      simp only [hk, hdiv_lt', ↓reduceIte]
      rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))]
      simp only [hdiv_lt, ↓reduceIte]
    · simp only [hk, ↓reduceIte]
      have hge : n ≤ k / W := (Nat.le_div_iff_mul_le hW).mpr (Nat.le_of_not_lt hk)
      by_cases hk2 : k < (n + 1) * W
      · have hdiv_lt' : k / W < n + 1 := (Nat.div_lt_iff_lt_mul hW).mpr hk2
        have hdiv_eq : k / W = n := by lia
        have hmod_eq : k - n * W = k % W := by
          have hdm := Nat.div_add_mod k W
          rw [hdiv_eq, mul_comm W n] at hdm
          lia
        simp only [hdiv_lt', ↓reduceIte]; rw [hdiv_eq, hmod_eq]
      · have hge2 : n + 1 ≤ k / W := (Nat.le_div_iff_mul_le hW).mpr (Nat.le_of_not_lt hk2)
        have hnot : ¬ k / W < n + 1 := by lia
        simp only [hnot, ↓reduceIte]
        have hksub : W ≤ k - n * W := by
          have : (n + 1) * W = n * W + W := by ring
          lia
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (hf n (Nat.lt_succ_self n)) (Nat.pow_le_pow_right (by decide) hksub))

private lemma B_pos : 0 < B := by decide

private lemma testBit_packVec (N : ℕ) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ B) (k : ℕ) :
    (packVec N f).testBit k = if k / B < N then (f (k / B)).testBit (k % B) else false :=
  testBit_packW B B_pos N f hf k

private lemma packVec_land (N : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ B) (hg : ∀ i < N, g i < 2 ^ B) :
    packVec N f &&& packVec N g = packVec N (fun i => f i &&& g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_packVec N f hf, testBit_packVec N g hg,
    testBit_packVec N _ (fun i hi => lt_of_le_of_lt Nat.and_le_left (hf i hi))]
  by_cases h : k / B < N <;> simp [h, Nat.testBit_and]

private lemma packVec_xor (N : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ B) (hg : ∀ i < N, g i < 2 ^ B) :
    packVec N f ^^^ packVec N g = packVec N (fun i => f i ^^^ g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_packVec N f hf, testBit_packVec N g hg,
    testBit_packVec N _ (fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi))]
  by_cases h : k / B < N <;> simp [h, Nat.testBit_xor]

private lemma packVec_shiftRight_lane (N s : ℕ) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ B) :
    packVec N f >>> (s * B) = packVec N (fun i => if i + s < N then f (i + s) else 0) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, testBit_packVec N f hf,
    testBit_packVec N _ (fun i _ => by
      split_ifs with h
      · exact hf (i + s) h
      · exact Nat.two_pow_pos B)]
  have hdiv : (k + s * B) / B = k / B + s := by
    rw [Nat.add_mul_div_right _ _ B_pos]
  have hmod : (k + s * B) % B = k % B := by
    rw [Nat.add_mul_mod_self_right]
  rw [Nat.add_comm (s * B) k, hdiv, hmod]
  by_cases h1 : k / B + s < N
  · have h2 : k / B < N := by lia
    simp [h1, h2]
  · by_cases h2 : k / B < N <;> simp [h1, h2]

private lemma packVec_shiftRight_within (N s : ℕ) (f : ℕ → ℕ)
    (hdvd : ∀ i < N, 2 ^ s ∣ f i) :
    packVec N f >>> s = packVec N (fun i => f i >>> s) := by
  rw [Nat.shiftRight_eq_div_pow]
  have heq : packVec N f = packVec N (fun i => f i >>> s) * 2 ^ s := by
    rw [packW_mul_right]
    refine packW_congr fun i hi => ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel (hdvd i hi)]
  rw [heq, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]

private lemma geom_sum_pow (R N : ℕ) (hR : 1 < R) :
    (R ^ N - 1) / (R - 1) = ∑ i ∈ Finset.range N, R ^ i := by
  have hmul : (R - 1) * ∑ i ∈ Finset.range N, R ^ i = R ^ N - 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      have h1 : 1 ≤ R ^ n := Nat.one_le_pow n R (by lia)
      have h2 : (R - 1) * R ^ n + R ^ n = R ^ n * R := by
        zify [show 1 ≤ R by lia]
        ring
      have h3 : R ^ n ≤ R ^ n * R := Nat.le_mul_of_pos_right _ (by lia)
      lia
  rw [← hmul, Nat.mul_div_cancel_left _ (by lia)]

private lemma one_shiftLeft_eq_pow (n : ℕ) : (1 <<< n) = 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]

private lemma laneMask_eq : LANE_MASK = 2 ^ B - 1 := by
  simp [LANE_MASK, one_shiftLeft_eq_pow]

private lemma laneMask_lt : LANE_MASK < 2 ^ B := by
  rw [laneMask_eq]
  exact Nat.sub_lt (Nat.two_pow_pos B) Nat.zero_lt_one

private lemma repLane_eq_packVec (N c : ℕ) :
    repLane N c = packVec N (fun _ => c) := by
  unfold repLane
  rw [one_shiftLeft_eq_pow, laneMask_eq, mul_comm N B, pow_mul,
    geom_sum_pow (2 ^ B) N (by exact Nat.one_lt_two_pow B_pos.ne')]
  simp [packVec, packW, Finset.mul_sum]

private lemma allMask_eq_packVec (N : ℕ) :
    (1 <<< (N * B)) - 1 = packVec N (fun _ => LANE_MASK) := by
  rw [one_shiftLeft_eq_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_two_pow_sub_one, testBit_packVec N _ (fun _ _ => laneMask_lt),
    laneMask_eq, Nat.testBit_two_pow_sub_one]
  have hmod : k % B < B := Nat.mod_lt k B_pos
  have hiff : k < N * B ↔ k / B < N := (Nat.div_lt_iff_lt_mul B_pos).symm
  by_cases h : k / B < N
  · simp [h, hmod, hiff.mpr h]
  · simp [h, show ¬ k < N * B from fun hk => h (hiff.mp hk)]

private lemma hiMask_eq_packVec (d i : ℕ) (hi : i < d) :
    hiMask d i = packVec (2 ^ d) (fun m => if m.testBit i then LANE_MASK else 0) := by
  unfold hiMask
  simp only [one_shiftLeft_eq_pow]
  set blockBits : ℕ := 2 ^ i * B
  set pairBits : ℕ := 2 * blockBits
  set nPairs : ℕ := 2 ^ (d - 1 - i)
  have hbb_pos : 0 < blockBits := Nat.mul_pos (Nat.two_pow_pos i) B_pos
  have hpb_pos : 0 < pairBits := by lia
  have hpb_lt : 1 < 2 ^ pairBits := Nat.one_lt_two_pow hpb_pos.ne'
  have htot : nPairs * pairBits = 2 ^ d * B := by
    dsimp only [nPairs, pairBits, blockBits]
    have hpow : 2 ^ (d - 1 - i) * 2 * 2 ^ i = 2 ^ d := by
      rw [← pow_succ, ← pow_add]
      congr 1; lia
    calc 2 ^ (d - 1 - i) * (2 * (2 ^ i * B))
        = (2 ^ (d - 1 - i) * 2 * 2 ^ i) * B := by ring
      _ = 2 ^ d * B := by rw [hpow]
  have hpack :
      ((2 ^ blockBits - 1) <<< blockBits) *
          ((2 ^ (nPairs * pairBits) - 1) / (2 ^ pairBits - 1)) =
        packW pairBits nPairs (fun _ => (2 ^ blockBits - 1) * 2 ^ blockBits) := by
    rw [mul_comm nPairs pairBits, show 2 ^ (pairBits * nPairs) = (2 ^ pairBits) ^ nPairs from pow_mul 2 pairBits nPairs,
      geom_sum_pow (2 ^ pairBits) nPairs hpb_lt, Nat.shiftLeft_eq]
    simp [packW, Finset.mul_sum]
  rw [hpack]
  have hone_lt : (2 ^ blockBits - 1) * 2 ^ blockBits < 2 ^ pairBits := by
    have h2 : 2 ^ pairBits = 2 ^ blockBits * 2 ^ blockBits := by
      dsimp only [pairBits]; rw [two_mul, pow_add]
    rw [h2]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos blockBits) Nat.zero_lt_one)
      (Nat.two_pow_pos blockBits)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_packW pairBits hpb_pos nPairs _ (fun _ _ => hone_lt),
    testBit_packVec (2 ^ d) _ (fun m _ => by
      split_ifs
      · exact laneMask_lt
      · exact Nat.two_pow_pos B)]
  have hlt_iff : k / pairBits < nPairs ↔ k / B < 2 ^ d := by
    rw [Nat.div_lt_iff_lt_mul hpb_pos, Nat.div_lt_iff_lt_mul B_pos, htot]
  by_cases hlt : k / B < 2 ^ d
  · have hlt' : k / pairBits < nPairs := hlt_iff.mpr hlt
    simp only [hlt, hlt', ↓reduceIte]
    have htb_one :
        ((2 ^ blockBits - 1) * 2 ^ blockBits).testBit (k % pairBits) =
          decide (blockBits ≤ k % pairBits) := by
      have h0 := testBit_add_mul_two_pow (a := 0) (b := 2 ^ blockBits - 1) (s := blockBits)
        (Nat.two_pow_pos blockBits) (k % pairBits)
      rw [Nat.zero_add] at h0
      rw [h0]
      by_cases hcm : k % pairBits < blockBits
      · simp [hcm, show ¬ blockBits ≤ k % pairBits by lia]
      · have hle : blockBits ≤ k % pairBits := by lia
        have hlt_rem : k % pairBits - blockBits < blockBits := by
          have := Nat.mod_lt k hpb_pos
          dsimp only [pairBits] at this
          lia
        simp [hcm, hle, Nat.testBit_two_pow_sub_one, hlt_rem]
    rw [htb_one]
    have hbit_eq : decide (blockBits ≤ k % pairBits) = (k / B).testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv_bb : k / blockBits = (k / B) / 2 ^ i := by
        dsimp only [blockBits]
        rw [mul_comm (2 ^ i) B, ← Nat.div_div_eq_div_mul]
      have hq : (k % pairBits) / blockBits = (k / blockBits) % 2 := by
        dsimp only [pairBits]
        have hdm := Nat.div_add_mod k (2 * blockBits)
        have hmod_lt := Nat.mod_lt k hpb_pos
        have hdiv1 : k / blockBits = 2 * (k / (2 * blockBits)) + (k % (2 * blockBits)) / blockBits := by
          conv_lhs => rw [← hdm]
          rw [show 2 * blockBits * (k / (2 * blockBits)) = blockBits * (2 * (k / (2 * blockBits))) by ring,
            Nat.mul_add_div hbb_pos]
        rw [hdiv1, Nat.mul_add_mod_self_left]
        exact (Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hbb_pos).mpr hmod_lt)).symm
      rw [← hdiv_bb]
      have hiff : blockBits ≤ k % pairBits ↔ (k / blockBits) % 2 = 1 := by
        rw [← hq]
        have hmod_lt : k % pairBits < 2 * blockBits := Nat.mod_lt k hpb_pos
        constructor
        · intro hle
          have h1 : 1 ≤ (k % pairBits) / blockBits := (Nat.le_div_iff_mul_le hbb_pos).mpr (by lia)
          have h2 : (k % pairBits) / blockBits < 2 := (Nat.div_lt_iff_lt_mul hbb_pos).mpr hmod_lt
          lia
        · intro heq
          have h1 : 1 ≤ (k % pairBits) / blockBits := by lia
          have := (Nat.le_div_iff_mul_le hbb_pos).mp h1
          lia
      simp [hiff]
    rw [hbit_eq]
    cases (k / B).testBit i with
    | false => simp
    | true =>
      simp only [↓reduceIte, laneMask_eq, Nat.testBit_two_pow_sub_one]
      exact (decide_eq_true (Nat.mod_lt k B_pos)).symm
  · have hlt' : ¬ k / pairBits < nPairs := fun h => hlt (hlt_iff.mp h)
    simp [hlt, hlt']

end SwarBitAlgebra

section SwarOpsSound

private lemma testBit_two_pow_add_local (a n k : ℕ) (hn : n.testBit a = false) :
    (2 ^ a + n).testBit k = (decide (a = k) || n.testBit k) := by
  induction a generalizing n k with
  | zero =>
    have hev : n % 2 = 0 := by
      rw [Nat.testBit_zero] at hn
      simp only [decide_eq_false_iff_not] at hn
      lia
    cases k with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or]
      have : (1 + n) % 2 = 1 := by lia
      simp [this]
    | succ k' =>
      simp only [pow_zero, Nat.testBit_succ, decide_eq_false (Nat.zero_ne_add_one k'), Bool.false_or]
      have hdiv : (1 + n) / 2 = n / 2 := by lia
      rw [hdiv]
  | succ a' ih =>
    rw [Nat.testBit_succ] at hn
    cases k with
    | zero =>
      simp only [pow_succ', Nat.testBit_zero, decide_eq_false (Nat.succ_ne_zero a'), Bool.false_or]
      have : (2 * 2 ^ a' + n) % 2 = n % 2 := Nat.mul_add_mod_self_left 2 (2 ^ a') n
      rw [this]
    | succ k' =>
      simp only [pow_succ', Nat.testBit_succ, Nat.succ.injEq]
      have hdiv : (2 * 2 ^ a' + n) / 2 = 2 ^ a' + n / 2 := Nat.mul_add_div (by decide) (2 ^ a') n
      rw [hdiv]
      exact ih (n / 2) k' hn

private lemma sosWithMasks_sound (d : ℕ) (f : ℕ → ℕ)
    (hsum_lt : ∀ m < 2 ^ d,
      (∑ m' ∈ Finset.range (2 ^ d),
        if (∀ b < d, m.testBit b = true → m'.testBit b = true) then f m' else 0) < 2 ^ B) :
    sosWithMasks (mkHiMasks d) (packVec (2 ^ d) f) =
      packVec (2 ^ d) (fun m =>
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < d, m.testBit b = true → m'.testBit b = true) then f m' else 0) := by
  classical
  have hgo :
      ∀ (rem j : ℕ) (g : ℕ → ℕ), rem + j = d →
        (∀ m < 2 ^ d, g m = ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
             (∀ b, j ≤ b → m'.testBit b = m.testBit b)
          then f m' else 0) →
        sosWithMasks (mkHiMasksGo d rem j) (packVec (2 ^ d) g) =
          packVec (2 ^ d) (fun m =>
            ∑ m' ∈ Finset.range (2 ^ d),
              if (∀ b < d, m.testBit b = true → m'.testBit b = true) then f m' else 0) := by
    intro rem
    induction rem with
    | zero =>
      intro j g hjd hg
      have hjeq : j = d := by lia
      subst j
      simp only [mkHiMasksGo, sosWithMasks]
      refine packW_congr fun m hm => ?_
      rw [hg m hm]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      have hm'_lt : m' < 2 ^ d := Finset.mem_range.mp hm'
      have hhi : ∀ b, d ≤ b → m'.testBit b = m.testBit b := fun b hb => by
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm'_lt (Nat.pow_le_pow_right (by decide) hb)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hb))]
      have hiff : ((∀ b < d, m.testBit b = true → m'.testBit b = true) ∧
          (∀ b, d ≤ b → m'.testBit b = m.testBit b)) ↔
          (∀ b < d, m.testBit b = true → m'.testBit b = true) := ⟨And.left, fun h => ⟨h, hhi⟩⟩
      simp only [hiff]
    | succ rem' ih =>
      intro j g hjd hg
      have hjd_lt : j < d := by lia
      have hg_lt : ∀ m < 2 ^ d, g m < 2 ^ B := fun m hm => by
        rw [hg m hm]
        refine lt_of_le_of_lt ?_ (hsum_lt m hm)
        refine Finset.sum_le_sum fun m' _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          intro b hb hmb
          by_cases hbj : b < j
          · exact h1.1 b hbj hmb
          · rw [h1.2 b (by lia), hmb]
        · exact Nat.zero_le _
        · exact le_rfl
      simp only [mkHiMasksGo, sosWithMasks]
      rw [hiMask_eq_packVec d j hjd_lt,
        packVec_land (2 ^ d) g _ hg_lt (fun m _ => by
          split_ifs
          · exact laneMask_lt
          · exact Nat.two_pow_pos B)]
      have hland_simp :
          packVec (2 ^ d) (fun m => g m &&& if m.testBit j = true then LANE_MASK else 0) =
            packVec (2 ^ d) (fun m => if m.testBit j = true then g m else 0) := by
        refine packW_congr fun m hm => ?_
        cases m.testBit j with
        | false => simp
        | true =>
          simp only [↓reduceIte, laneMask_eq]
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hg_lt m hm)]
      rw [hland_simp, one_shiftLeft_eq_pow,
        packVec_shiftRight_lane (2 ^ d) (2 ^ j) _ (fun m hm => by
          split_ifs
          · exact hg_lt m hm
          · exact Nat.two_pow_pos B),
        packW_add]
      set gNext : ℕ → ℕ := fun m =>
        g m + if m + 2 ^ j < 2 ^ d then
          if (m + 2 ^ j).testBit j = true then g (m + 2 ^ j) else 0
        else 0
      refine ih (j + 1) gNext (by lia) fun m hm => ?_
      dsimp only [gNext]
      by_cases hmj : m.testBit j = false
      · have hm2_lt : m + 2 ^ j < 2 ^ d := by
          have hq_even : (m / 2 ^ j) % 2 = 0 := by
            rw [Nat.testBit_eq_decide_div_mod_eq] at hmj
            simp only [decide_eq_false_iff_not] at hmj
            lia
          have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
          have hd_split : 2 ^ d = 2 ^ j * (2 * 2 ^ rem') := by
            rw [← hjd, show rem' + 1 + j = j + (rem' + 1) by lia, pow_add, pow_succ']
          have hq_lt : m / 2 ^ j < 2 * 2 ^ rem' := by
            rw [hd_split] at hm
            exact (Nat.div_lt_iff_lt_mul h2j_pos).mpr (by rw [mul_comm]; exact hm)
          have hdm := Nat.div_add_mod m (2 ^ j)
          have hmod_lt := Nat.mod_lt m h2j_pos
          have hmul : 2 ^ j * (m / 2 ^ j + 1 + 1) ≤ 2 ^ j * (2 * 2 ^ rem') :=
            Nat.mul_le_mul_left _ (by lia)
          have heq1 : 2 ^ j * (m / 2 ^ j + 1 + 1) = 2 ^ j * (m / 2 ^ j) + 2 ^ j + 2 ^ j := by ring
          rw [hd_split]; lia
        have hbit_add : ∀ b, (m + 2 ^ j).testBit b = (decide (b = j) || m.testBit b) := fun b => by
          rw [Nat.add_comm]
          simpa [eq_comm] using testBit_two_pow_add_local j m b hmj
        have hm2_j : (m + 2 ^ j).testBit j = true := by simp [hbit_add]
        simp only [hm2_lt, hm2_j, ↓reduceIte]
        rw [hg m hm, hg (m + 2 ^ j) hm2_lt, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have h1_iff :
            ((∀ b < j, (m + 2 ^ j).testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = (m + 2 ^ j).testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = true ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => hl b hb (by rw [hbit_add, hmb, Bool.or_true]),
              by simpa [hbit_add] using hr j le_rfl, fun b hb => by
                have h := hr b (by lia); rw [hbit_add] at h
                simpa [show b ≠ j by lia] using h⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨fun b hb hmb => hl b hb (by
              rw [hbit_add] at hmb; simpa [show b ≠ j by lia] using hmb), fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · simp [hbit_add, hmj']
            · rw [hbit_add, hr b (by lia)]; simp [show b ≠ j by lia]
        have h0_iff :
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = false ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨hl, hmj ▸ hr j le_rfl, fun b hb => hr b (by lia)⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨hl, fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hmj', hmj]
            · exact hr b (by lia)
        have ht_iff :
            ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨fun b hb => hl b (by lia), hr⟩
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, hr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
            · exact hl b hlt hmb
            · rw [hmj] at hmb; exact absurd hmb Bool.false_ne_true
        simp only [h0_iff, h1_iff, ht_iff]
        cases hmj' : m'.testBit j <;> by_cases hP : ∀ b < j, m.testBit b = true → m'.testBit b = true <;>
          by_cases hQ : ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b <;> simp [hP]
      · have hmjt : m.testBit j = true := by cases hm_eq : m.testBit j <;> simp_all
        have hm2_j_false : (m + 2 ^ j).testBit j = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hmjt ⊢
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hmjt ⊢
          rw [Nat.add_div_right _ (Nat.two_pow_pos j)]
          lia
        simp only [hm2_j_false, Bool.false_eq_true, ↓reduceIte, ite_self, Nat.add_zero]
        rw [hg m hm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have hiff :
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, fun b hb => hr b (by lia)⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | hbeq
            · exact hl b hlt hmb
            · rw [hbeq, hr j le_rfl, hmjt]
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb => hl b (by lia), fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hl j (Nat.lt_succ_self j) hmjt, hmjt]
            · exact hr b (by lia)
        simp [hiff]
  refine hgo d 0 f (Nat.add_zero d) fun m hm => ?_
  rw [Finset.sum_eq_single m]
  · split_ifs with h
    · rfl
    · exact absurd ⟨fun _ hb => absurd hb (Nat.not_lt_zero _), fun _ _ => rfl⟩ h
  · intro m' _ hne
    split_ifs with h
    · exact absurd (Nat.eq_of_testBit_eq fun b => h.2 b (Nat.zero_le b)) hne
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot

private lemma halfBias_eq : HALF_BIAS = 2 ^ SIGN_BIT := by
  simp [HALF_BIAS, SIGN_BIT, one_shiftLeft_eq_pow]

private lemma two_mul_halfBias_lt : 2 * HALF_BIAS < 2 ^ B := by
  rw [halfBias_eq, ← pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (by decide : SIGN_BIT + 1 < B)

private lemma hb_sub_lt {H B2 p q : ℕ} (hp : p < H) (h2 : 2 * H < B2) : H + p - q < B2 := by lia
private lemma hb_sub_lt_two {H p q : ℕ} (hp : p < H) : H + p - q < 2 * H := by lia
private lemma hb_le_add {H p q : ℕ} (hq : q < H) : q ≤ H + p := by lia
private lemma hb_ge_of_le {H p q : ℕ} (hq : q < H) (hqp : q ≤ p) : H ≤ H + p - q := by lia
private lemma hb_lt_of_gt {H p q : ℕ} (hq : q < H) (hqp : ¬ q ≤ p) : H + p - q < H := by lia
private lemma hb_sub_cancel_ge {H p q : ℕ} : H + p - q - H = p - q := by lia
private lemma hb_sub_cancel_lt {H p q : ℕ} (hq : q < H) (hqp : ¬ q ≤ p) : H - (H + p - q) = q - p := by lia
private lemma natAbs_sub_of_le {p q : ℕ} (h : q ≤ p) : ((p : ℤ) - (q : ℤ)).natAbs = p - q := by lia
private lemma natAbs_sub_of_gt {p q : ℕ} (h : ¬ q ≤ p) : ((p : ℤ) - (q : ℤ)).natAbs = q - p := by lia
private lemma div_eq_one_of_bounds {x H : ℕ} (hH : 0 < H) (h1 : H ≤ x) (h2 : x < 2 * H) : x / H = 1 := by
  have ha : 1 ≤ x / H := (Nat.le_div_iff_mul_le hH).mpr (by simpa using h1)
  have hb : x / H < 2 := (Nat.div_lt_iff_lt_mul hH).mpr h2
  lia

private lemma halfBias_lt_two_pow_B : HALF_BIAS < 2 ^ B :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left HALF_BIAS (by decide)) two_mul_halfBias_lt

private lemma land_laneMask {x : ℕ} (hx : x < 2 ^ B) : x &&& LANE_MASK = x := by
  rw [laneMask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private lemma absDiff_sign_lane {pi qi : ℕ} (hpi : pi < HALF_BIAS) (hqi : qi < HALF_BIAS) :
    ((HALF_BIAS + pi - qi) &&& 2 ^ SIGN_BIT) = if qi ≤ pi then 2 ^ SIGN_BIT else 0 := by
  have hdi_lt : HALF_BIAS + pi - qi < 2 * 2 ^ SIGN_BIT := halfBias_eq ▸ hb_sub_lt_two hpi
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hk : k = SIGN_BIT
  · subst hk
    simp only [decide_true, Bool.and_true]
    have hdiv : (HALF_BIAS + pi - qi) / 2 ^ SIGN_BIT = if qi ≤ pi then 1 else 0 := by
      split_ifs with hqp
      · exact div_eq_one_of_bounds (Nat.two_pow_pos SIGN_BIT) (halfBias_eq ▸ hb_ge_of_le hqi hqp) hdi_lt
      · exact Nat.div_eq_of_lt (halfBias_eq ▸ hb_lt_of_gt hqi hqp)
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    split_ifs with hqp
    · simp only [Nat.testBit_two_pow, decide_true]
    · simp only [Nat.zero_testBit]; rfl
  · have hne : SIGN_BIT ≠ k := Ne.symm hk
    simp only [decide_eq_false hne, Bool.and_false]
    split_ifs
    · simp only [Nat.testBit_two_pow, decide_eq_false hne]
    · exact (Nat.zero_testBit k).symm

private lemma absDiff_masks (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    let d := fun i => HALF_BIAS + p i - q i
    let posLane := packVec N (fun i => if q i ≤ p i then LANE_MASK else 0)
    let negLane := packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK)
    repLane N HALF_BIAS + packVec N p - packVec N q = packVec N d ∧
    ((packVec N d &&& repLane N (1 <<< SIGN_BIT)) >>> SIGN_BIT) * LANE_MASK = posLane ∧
    ((1 <<< (N * B)) - 1) ^^^ posLane = negLane := by
  dsimp only
  set d : ℕ → ℕ := fun i => HALF_BIAS + p i - q i
  have hd_lt : ∀ i < N, d i < 2 ^ B := fun i hi => hb_sub_lt (hp i hi) two_mul_halfBias_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [repLane_eq_packVec, packW_add, packW_sub (fun i hi => hb_le_add (hq i hi))]
  · have hpb : packVec N d &&& repLane N (1 <<< SIGN_BIT) =
        packVec N (fun i => if q i ≤ p i then 2 ^ SIGN_BIT else 0) := by
      rw [repLane_eq_packVec, one_shiftLeft_eq_pow,
        packVec_land N d _ hd_lt (fun _ _ => halfBias_eq ▸ halfBias_lt_two_pow_B)]
      exact packW_congr fun i hi => absDiff_sign_lane (hp i hi) (hq i hi)
    rw [hpb, packVec_shiftRight_within N SIGN_BIT _ (fun i _ => by split_ifs; exact dvd_refl _; exact dvd_zero _),
      packW_mul_right]
    refine packW_congr fun i _ => ?_
    split_ifs
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.two_pow_pos SIGN_BIT), one_mul]
    · rw [Nat.shiftRight_eq_div_pow, Nat.zero_div, zero_mul]
  · rw [allMask_eq_packVec, packVec_xor N _ _ (fun _ _ => laneMask_lt)
      (fun i _ => by split_ifs; exact laneMask_lt; exact Nat.two_pow_pos B)]
    refine packW_congr fun i _ => ?_
    split_ifs
    · exact Nat.xor_self LANE_MASK
    · exact Nat.xor_zero LANE_MASK

private lemma absDiff_pos_part (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    let d := fun i => HALF_BIAS + p i - q i
    let posLane := packVec N (fun i => if q i ≤ p i then LANE_MASK else 0)
    (packVec N d &&& posLane) - (packVec N (fun _ => HALF_BIAS) &&& posLane) =
      packVec N (fun i => if q i ≤ p i then p i - q i else 0) := by
  dsimp only
  set d : ℕ → ℕ := fun i => HALF_BIAS + p i - q i
  have hd_lt : ∀ i < N, d i < 2 ^ B := fun i hi => hb_sub_lt (hp i hi) two_mul_halfBias_lt
  have hpl_lt : ∀ i < N, (if q i ≤ p i then LANE_MASK else 0) < 2 ^ B := fun i _ => by
    split_ifs; exact laneMask_lt; exact Nat.two_pow_pos B
  have h1 : packVec N d &&& packVec N (fun i => if q i ≤ p i then LANE_MASK else 0) =
      packVec N (fun i => if q i ≤ p i then d i else 0) := by
    rw [packVec_land N d _ hd_lt hpl_lt]
    exact packW_congr fun i hi => by split_ifs; exact land_laneMask (hd_lt i hi); exact Nat.and_zero _
  have h2 : packVec N (fun _ => HALF_BIAS) &&& packVec N (fun i => if q i ≤ p i then LANE_MASK else 0) =
      packVec N (fun i => if q i ≤ p i then HALF_BIAS else 0) := by
    rw [packVec_land N _ _ (fun _ _ => halfBias_lt_two_pow_B) hpl_lt]
    exact packW_congr fun i _ => by split_ifs; exact land_laneMask halfBias_lt_two_pow_B; exact Nat.and_zero _
  rw [h1, h2, packW_sub (fun i hi => by split_ifs with hqp; exact hb_ge_of_le (hq i hi) hqp; exact le_rfl)]
  refine packW_congr fun i _ => ?_
  by_cases hqp : q i ≤ p i
  · simp only [hqp, ↓reduceIte, d]; exact hb_sub_cancel_ge
  · simp only [hqp, ↓reduceIte, Nat.sub_self]

private lemma absDiff_neg_part (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    let d := fun i => HALF_BIAS + p i - q i
    let negLane := packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK)
    (packVec N (fun _ => HALF_BIAS) &&& negLane) - (packVec N d &&& negLane) =
      packVec N (fun i => if q i ≤ p i then 0 else q i - p i) := by
  dsimp only
  set d : ℕ → ℕ := fun i => HALF_BIAS + p i - q i
  have hd_lt : ∀ i < N, d i < 2 ^ B := fun i hi => hb_sub_lt (hp i hi) two_mul_halfBias_lt
  have hnl_lt : ∀ i < N, (if q i ≤ p i then 0 else LANE_MASK) < 2 ^ B := fun i _ => by
    split_ifs; exact Nat.two_pow_pos B; exact laneMask_lt
  have h3 : packVec N (fun _ => HALF_BIAS) &&& packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK) =
      packVec N (fun i => if q i ≤ p i then 0 else HALF_BIAS) := by
    rw [packVec_land N _ _ (fun _ _ => halfBias_lt_two_pow_B) hnl_lt]
    exact packW_congr fun i _ => by split_ifs; exact Nat.and_zero _; exact land_laneMask halfBias_lt_two_pow_B
  have h4 : packVec N d &&& packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK) =
      packVec N (fun i => if q i ≤ p i then 0 else d i) := by
    rw [packVec_land N d _ hd_lt hnl_lt]
    exact packW_congr fun i hi => by split_ifs; exact Nat.and_zero _; exact land_laneMask (hd_lt i hi)
  rw [h3, h4, packW_sub (fun i hi => by split_ifs with hqp; exact le_rfl; exact le_of_lt (hb_lt_of_gt (hq i hi) hqp))]
  refine packW_congr fun i hi => ?_
  by_cases hqp : q i ≤ p i
  · simp only [hqp, ↓reduceIte, Nat.sub_self]
  · simp only [hqp, ↓reduceIte, d]; exact hb_sub_cancel_lt (hq i hi) hqp

private lemma absDiff_combine (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    let d := fun i => HALF_BIAS + p i - q i
    let posLane := packVec N (fun i => if q i ≤ p i then LANE_MASK else 0)
    let negLane := packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK)
    ((packVec N d &&& posLane) - (repLane N HALF_BIAS &&& posLane)) +
    ((repLane N HALF_BIAS &&& negLane) - (packVec N d &&& negLane)) =
      packVec N (fun i => ((p i : ℤ) - (q i : ℤ)).natAbs) := by
  dsimp only
  rw [repLane_eq_packVec, absDiff_pos_part N p q hp hq, absDiff_neg_part N p q hp hq, packW_add]
  refine packW_congr fun i _ => ?_
  by_cases hqp : q i ≤ p i
  · simp only [hqp, ↓reduceIte, Nat.add_zero]; exact (natAbs_sub_of_le hqp).symm
  · simp only [hqp, ↓reduceIte, Nat.zero_add]; exact (natAbs_sub_of_gt hqp).symm

private lemma absDiffPacked_sound (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    absDiffPacked ((1 <<< (N * B)) - 1) (repLane N HALF_BIAS) (repLane N (1 <<< SIGN_BIT))
        (packVec N p) (packVec N q) =
      packVec N (fun i => ((p i : ℤ) - (q i : ℤ)).natAbs) := by
  obtain ⟨hdiff, hpos, hneg⟩ := absDiff_masks N p q hp hq
  have hcomb := absDiff_combine N p q hp hq
  have hbody : ∀ (diff posLane negLane : ℕ),
      diff = packVec N (fun i => HALF_BIAS + p i - q i) →
      posLane = packVec N (fun i => if q i ≤ p i then LANE_MASK else 0) →
      negLane = packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK) →
      ((diff &&& posLane) - (repLane N HALF_BIAS &&& posLane)) +
      ((repLane N HALF_BIAS &&& negLane) - (diff &&& negLane)) =
      packVec N (fun i => ((p i : ℤ) - (q i : ℤ)).natAbs) := by
    rintro _ _ _ rfl rfl rfl; exact hcomb
  unfold absDiffPacked
  exact hbody _ _ _ hdiff (by rw [hdiff, hpos]) (by rw [hdiff, hpos, hneg])

private lemma dotPacked_sound (N : ℕ) (hN : 0 < N) (a w : ℕ → ℕ) (Ma Mw : ℕ)
    (ha : ∀ i < N, a i ≤ Ma) (hw : ∀ j < N, w j ≤ Mw)
    (hbound : N * Ma * Mw < 2 ^ B) :
    dotPacked N (packVec N a) (packVec N w) =
      ∑ i ∈ Finset.range N, a i * w (N - 1 - i) := by
  set R : ℕ := 2 ^ B
  have hR_pos : 0 < R := Nat.two_pow_pos B
  have hprod_sum :
      packVec N a * packVec N w =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, (a p.1 * w p.2) * R ^ (p.1 + p.2) := by
    rw [Finset.sum_product, packVec, packVec, packW, packW, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change a i * R ^ i * (w j * R ^ j) = a i * w j * R ^ (i + j)
    rw [pow_add]; ring
  set S := Finset.range N ×ˢ Finset.range N
  set Slo := S.filter (fun p => p.1 + p.2 < N - 1)
  set Smid := S.filter (fun p => p.1 + p.2 = N - 1)
  set Shi := S.filter (fun p => N ≤ p.1 + p.2)
  have hpart :
      ∑ p ∈ S, (a p.1 * w p.2) * R ^ (p.1 + p.2) =
        (∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2)) +
        (∑ p ∈ Smid, (a p.1 * w p.2) * R ^ (p.1 + p.2)) +
        (∑ p ∈ Shi, (a p.1 * w p.2) * R ^ (p.1 + p.2)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 < N - 1)
      (fun p => (a p.1 * w p.2) * R ^ (p.1 + p.2))).symm
    rw [h1]
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ p.1 + p.2 < N - 1))
      (fun p => p.1 + p.2 = N - 1) (fun p => (a p.1 * w p.2) * R ^ (p.1 + p.2))).symm
    rw [h2, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, Smid]; lia
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, Shi]; lia
  -- Bound `Slo` as a packed sum over `k < N - 1`
  set c : ℕ → ℕ := fun k => ∑ p ∈ S.filter (fun p => p.1 + p.2 = k), a p.1 * w p.2
  have hc_lt : ∀ k < N, c k < R := by
    intro k hk
    have hcard : (S.filter (fun p => p.1 + p.2 = k)).card ≤ N := by
      have hsub : S.filter (fun p => p.1 + p.2 = k) ⊆
          (Finset.range N).image (fun i => (i, k - i)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpk⟩
        rcases Finset.mem_product.mp hpS with ⟨hi, _⟩
        exact Finset.mem_image.mpr ⟨p.1, hi, by ext <;> simp; lia⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hle : c k ≤ (S.filter (fun p => p.1 + p.2 = k)).card * (Ma * Mw) := by
      calc c k ≤ ∑ _p ∈ S.filter (fun p => p.1 + p.2 = k), Ma * Mw := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hi, hj⟩
            exact Nat.mul_le_mul (ha p.1 (Finset.mem_range.mp hi)) (hw p.2 (Finset.mem_range.mp hj))
        _ = (S.filter (fun p => p.1 + p.2 = k)).card * (Ma * Mw) := by simp
    calc c k ≤ (S.filter (fun p => p.1 + p.2 = k)).card * (Ma * Mw) := hle
      _ ≤ N * (Ma * Mw) := Nat.mul_le_mul_right _ hcard
      _ = N * Ma * Mw := by ring
      _ < R := hbound
  have hlo_eq : ∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2) = packW B (N - 1) c := by
    rw [packW]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Slo) (t := Finset.range (N - 1))
      (g := fun p => p.1 + p.2) (f := fun p => (a p.1 * w p.2) * R ^ (p.1 + p.2))
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < N - 1 := Finset.mem_range.mp hk
    rw [Finset.sum_mul]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter, Slo]
      constructor
      · rintro ⟨⟨hpS, _⟩, rfl⟩; exact ⟨hpS, rfl⟩
      · rintro ⟨hpS, rfl⟩; exact ⟨⟨hpS, hk_lt⟩, rfl⟩
    · rw [(Finset.mem_filter.mp hp).2]
  have hlo_lt : ∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2) < R ^ (N - 1) := by
    rw [hlo_eq]
    exact packW_lt B (N - 1) c (fun k hk => hc_lt k (by lia))
  have hmid_eq :
      ∑ p ∈ Smid, (a p.1 * w p.2) * R ^ (p.1 + p.2) =
        (∑ i ∈ Finset.range N, a i * w (N - 1 - i)) * R ^ (N - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      ext
      · exact heq
      · dsimp only at heq; lia
    · intro i hi
      have hilt : i < N := Finset.mem_range.mp hi
      exact ⟨(i, N - 1 - i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr (by lia)⟩, by lia⟩, rfl⟩
    · intro p hp
      have hsum := (Finset.mem_filter.mp hp).2
      rw [hsum, show p.2 = N - 1 - p.1 by lia]
  have hmid_lt : (∑ i ∈ Finset.range N, a i * w (N - 1 - i)) < R := by
    have hcm : (∑ i ∈ Finset.range N, a i * w (N - 1 - i)) = c (N - 1) := by
      have := hmid_eq
      have hc_eq : ∑ p ∈ Smid, (a p.1 * w p.2) * R ^ (p.1 + p.2) = c (N - 1) * R ^ (N - 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
      rw [hc_eq] at this
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hR_pos (N - 1)) this.symm
    rw [hcm]
    exact hc_lt (N - 1) (by lia)
  have hhi_dvd : ∃ Q : ℕ, ∑ p ∈ Shi, (a p.1 * w p.2) * R ^ (p.1 + p.2) = Q * R * R ^ (N - 1) := by
    refine ⟨∑ p ∈ Shi, (a p.1 * w p.2) * R ^ (p.1 + p.2 - N), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hge : N ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
    have hsub : p.1 + p.2 = (p.1 + p.2 - N) + 1 + (N - 1) := by
      have h1 := Nat.sub_add_cancel hge
      have h2 := Nat.sub_add_cancel hN
      lia
    conv_lhs => rw [hsub, pow_add, pow_add, pow_one]
    ring
  rcases hhi_dvd with ⟨Q, hQ⟩
  unfold dotPacked
  rw [hprod_sum, hpart, hmid_eq, hQ, Nat.shiftRight_eq_div_pow, laneMask_eq,
    Nat.and_two_pow_sub_one_eq_mod, mul_comm (N - 1) B, pow_mul]
  change ((∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2)) +
      (∑ i ∈ Finset.range N, a i * w (N - 1 - i)) * R ^ (N - 1) +
      Q * R * R ^ (N - 1)) / R ^ (N - 1) % R = _
  rw [add_assoc, ← add_mul, Nat.add_mul_div_right _ _ (pow_pos hR_pos (N - 1)),
    Nat.div_eq_of_lt hlo_lt, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt]

end SwarOpsSound

section BitRevAndMasks

private def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, m => (m % 2) * 2 ^ d + bitRev d (m / 2)

private lemma bitRev_lt (d m : ℕ) : bitRev d m < 2 ^ d := by
  induction d generalizing m with
  | zero => simp [bitRev]
  | succ d ih =>
    simp only [bitRev, pow_succ]
    have h1 := ih (m / 2)
    have h2 : m % 2 ≤ 1 := by lia
    have h3 : m % 2 * 2 ^ d ≤ 2 ^ d := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    lia

private lemma testBit_bitRev (d m b : ℕ) (hb : b < d) :
    (bitRev d m).testBit b = m.testBit (d - 1 - b) := by
  induction d generalizing m b with
  | zero => lia
  | succ d ih =>
    simp only [bitRev]
    rw [Nat.add_comm, testBit_add_mul_two_pow (bitRev_lt d (m / 2))]
    by_cases hbd : b < d
    · simp only [hbd, ↓reduceIte]
      rw [ih (m / 2) b hbd]
      have hidx : d + 1 - 1 - b = (d - 1 - b) + 1 := by lia
      rw [hidx, Nat.testBit_succ]
    · have hbeq : b = d := by lia
      subst b
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
      have h0 : d + 1 - 1 - d = 0 := by lia
      rw [h0, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

private lemma bitRev_invol (d m : ℕ) (hm : m < 2 ^ d) : bitRev d (bitRev d m) = m := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < d
  · rw [testBit_bitRev d _ b hb, testBit_bitRev d m (d - 1 - b) (by lia)]
    congr 1; lia
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitRev_lt d _) (Nat.pow_le_pow_right (by decide) (by lia))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by lia)))]

private lemma bitRev_superset_iff (d m m' : ℕ) :
    (∀ b < d, m.testBit b = true → m'.testBit b = true) ↔
    (∀ b < d, (bitRev d m).testBit b = true → (bitRev d m').testBit b = true) := by
  constructor
  · intro h b hb htb
    rw [testBit_bitRev d m b hb] at htb
    rw [testBit_bitRev d m' b hb]
    exact h (d - 1 - b) (by lia) htb
  · intro h b hb htb
    have h1 := h (d - 1 - b) (by lia)
    rw [testBit_bitRev d m (d - 1 - b) (by lia), testBit_bitRev d m' (d - 1 - b) (by lia),
      show d - 1 - (d - 1 - b) = b by lia] at h1
    exact h1 htb

private lemma sum_bitRev {α : Type*} [AddCommMonoid α] (d : ℕ) (g : ℕ → α) :
    ∑ m ∈ Finset.range (2 ^ d), g (bitRev d m) = ∑ m ∈ Finset.range (2 ^ d), g m := by
  refine Finset.sum_nbij (bitRev d) ?_ ?_ ?_ ?_
  · intro m _; exact Finset.mem_range.mpr (bitRev_lt d m)
  · intro m1 hm1 m2 hm2 heq
    have h1 := congrArg (bitRev d) heq
    rwa [bitRev_invol d m1 (Finset.mem_range.mp hm1),
      bitRev_invol d m2 (Finset.mem_range.mp hm2)] at h1
  · intro m hm
    exact ⟨bitRev d m, Finset.mem_range.mpr (bitRev_lt d m),
      bitRev_invol d m (Finset.mem_range.mp hm)⟩
  · intro _ _; rfl

private lemma bitRev_succ_split (d j : ℕ) (hj : j < 2 ^ (d + 1)) :
    (j < 2 ^ d → bitRev (d + 1) j % 2 = 0 ∧ bitRev (d + 1) j / 2 = bitRev d j) ∧
    (2 ^ d ≤ j → bitRev (d + 1) j % 2 = 1 ∧ bitRev (d + 1) j / 2 = bitRev d (j - 2 ^ d)) := by
  set m := bitRev (d + 1) j
  have hm_lt : m < 2 ^ (d + 1) := bitRev_lt (d + 1) j
  have hinv : (m % 2) * 2 ^ d + bitRev d (m / 2) = j := by
    have := bitRev_invol (d + 1) j hj
    simpa [m, bitRev] using this
  have hbr_lt : bitRev d (m / 2) < 2 ^ d := bitRev_lt d (m / 2)
  have hm2_lt : m / 2 < 2 ^ d := by rw [pow_succ'] at hm_lt; lia
  constructor
  · intro hlt
    have hmod0 : m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · exact h
      · rw [h, one_mul] at hinv; lia
    rw [hmod0, zero_mul, zero_add] at hinv
    refine ⟨hmod0, ?_⟩
    rw [← hinv, bitRev_invol d (m / 2) hm2_lt]
  · intro hge
    have hmod1 : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rw [h, zero_mul, zero_add] at hinv; lia
      · exact h
    rw [hmod1, one_mul] at hinv
    have hsub : j - 2 ^ d = bitRev d (m / 2) := by lia
    refine ⟨hmod1, ?_⟩
    rw [hsub, bitRev_invol d (m / 2) hm2_lt]

private abbrev MaskEntry := ℕ × ℕ × ℤ × ℕ × ℕ × ℕ

private def stepMask (item : ℕ × ℕ) (e : MaskEntry) : MaskEntry :=
  ((item.1 - 1) * e.1, item.2 + e.2.1, -e.2.2.1,
   max (3 * item.2 + 1) (item.2 + e.2.2.2.2.1), item.2 + e.2.2.2.1, (item.1 - 2) * e.2.2.2.2.2)

private def runMasks (block : List (ℕ × ℕ)) (acc : List MaskEntry) : List MaskEntry :=
  block.foldl (fun a item => a ++ a.map (stepMask item)) acc

private def buildHeadMasksFrom (block : List (ℕ × ℕ)) (init : MaskEntry) : List MaskEntry :=
  runMasks block [init]

private lemma buildHeadMasks_eq_from (block : List (ℕ × ℕ)) :
    buildHeadMasks block = buildHeadMasksFrom block (1, 0, 1, 0, 0, 1) := by
  rfl

private lemma runMasks_length (block : List (ℕ × ℕ)) (acc : List MaskEntry) :
    (runMasks block acc).length = acc.length * 2 ^ block.length := by
  induction block generalizing acc with
  | nil => simp [runMasks]
  | cons item rest ih =>
    simp only [runMasks, List.foldl_cons] at ih ⊢
    rw [ih, List.length_append, List.length_map, List.length_cons, pow_succ]
    ring

private lemma runMasks_getD_stride (block : List (ℕ × ℕ)) (acc : List MaskEntry)
    (d0 : MaskEntry) (k r : ℕ) (hk : k < 2 ^ block.length) (hr : r < acc.length) :
    (runMasks block acc).getD (k * acc.length + r) d0 =
      (runMasks block [acc.getD r d0]).getD k d0 := by
  induction block using List.reverseRecOn generalizing k with
  | nil =>
    have hk0 : k = 0 := by simp at hk; lia
    subst hk0
    simp [runMasks]
  | append_singleton bs item ih =>
    have hstep : ∀ l, runMasks (bs ++ [item]) l = runMasks bs l ++ (runMasks bs l).map (stepMask item) := by
      intro l; unfold runMasks; rw [List.foldl_append]; rfl
    rw [hstep acc, hstep [acc.getD r d0]]
    have hlen_acc : (runMasks bs acc).length = acc.length * 2 ^ bs.length := runMasks_length bs acc
    have hlen_one : (runMasks bs [acc.getD r d0]).length = 2 ^ bs.length := by
      simpa using runMasks_length bs [acc.getD r d0]
    simp only [List.length_append, List.length_singleton, pow_succ] at hk
    by_cases hkb : k < 2 ^ bs.length
    · have hidx_lt : k * acc.length + r < (runMasks bs acc).length := by
        rw [hlen_acc]
        have h1 : (k + 1) * acc.length ≤ 2 ^ bs.length * acc.length := Nat.mul_le_mul_right _ hkb
        have h2 : (k + 1) * acc.length = k * acc.length + acc.length := by ring
        rw [mul_comm acc.length]; lia
      have hL1 : (runMasks bs acc ++ List.map (stepMask item) (runMasks bs acc)).getD (k * acc.length + r) d0 =
          (runMasks bs acc).getD (k * acc.length + r) d0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map]; lia),
          List.getElem_append_left hidx_lt, ← List.getD_eq_getElem _ _ hidx_lt]
      have hR1 : (runMasks bs [acc.getD r d0] ++ List.map (stepMask item) (runMasks bs [acc.getD r d0])).getD k d0 =
          (runMasks bs [acc.getD r d0]).getD k d0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map, hlen_one]; lia),
          List.getElem_append_left (by rw [hlen_one]; exact hkb),
          ← List.getD_eq_getElem _ _ (by rw [hlen_one]; exact hkb)]
      rw [hL1, hR1]
      exact ih k hkb
    · set k' := k - 2 ^ bs.length
      have hk'_lt : k' < 2 ^ bs.length := by lia
      have hidx_ge : (runMasks bs acc).length ≤ k * acc.length + r := by
        rw [hlen_acc, mul_comm acc.length]
        have h1 : 2 ^ bs.length * acc.length ≤ k * acc.length := Nat.mul_le_mul_right _ (by lia)
        lia
      have hidx_sub : k * acc.length + r - (runMasks bs acc).length = k' * acc.length + r := by
        rw [hlen_acc, mul_comm acc.length]
        have h1 : k = 2 ^ bs.length + k' := by lia
        rw [h1, add_mul]; lia
      have hk'_idx_lt : k' * acc.length + r < (runMasks bs acc).length := by
        rw [hlen_acc]
        have h1 : (k' + 1) * acc.length ≤ 2 ^ bs.length * acc.length := Nat.mul_le_mul_right _ hk'_lt
        have h2 : (k' + 1) * acc.length = k' * acc.length + acc.length := by ring
        rw [mul_comm acc.length]; lia
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map]; lia),
        List.getElem_append_right hidx_ge, List.getElem_map,
        List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map, hlen_one]; lia),
        List.getElem_append_right (by rw [hlen_one]; lia), List.getElem_map]
      have hL : (runMasks bs acc)[k * acc.length + r - (runMasks bs acc).length]'(by lia) =
          (runMasks bs acc).getD (k' * acc.length + r) d0 := by
        rw [List.getD_eq_getElem _ _ hk'_idx_lt]; congr 1
      have hk_sub_eq : k - (runMasks bs [acc.getD r d0]).length = k' := by rw [hlen_one]
      have hR : (runMasks bs [acc.getD r d0])[k - (runMasks bs [acc.getD r d0]).length]'(by rw [hlen_one]; lia) =
          (runMasks bs [acc.getD r d0]).getD k' d0 := by
        symm
        rw [List.getD_eq_getElem _ _ (by rw [hlen_one]; exact hk'_lt)]
        congr 1
        exact hk_sub_eq.symm
      rw [hL, hR, ih k' hk'_lt]

private def entryAt (block : List (ℕ × ℕ)) (init : MaskEntry) (j : ℕ) : MaskEntry :=
  (buildHeadMasksFrom block init).getD (bitRev block.length j) (1, 0, 1, 0, 0, 1)

private lemma entryAt_nil (init : MaskEntry) (j : ℕ) :
    entryAt [] init j = init := by
  simp [entryAt, buildHeadMasksFrom, runMasks, bitRev]

private lemma entryAt_cons (item : ℕ × ℕ) (rest : List (ℕ × ℕ)) (init : MaskEntry)
    (j : ℕ) (hj : j < 2 ^ (rest.length + 1)) :
    entryAt (item :: rest) init j =
      if j < 2 ^ rest.length then entryAt rest init j
      else entryAt rest (stepMask item init) (j - 2 ^ rest.length) := by
  unfold entryAt buildHeadMasksFrom
  simp only [List.length_cons]
  have hrun : runMasks (item :: rest) [init] = runMasks rest [init, stepMask item init] := by
    simp [runMasks]
  rw [hrun]
  set m := bitRev (rest.length + 1) j
  have hm_lt : m < 2 ^ (rest.length + 1) := bitRev_lt (rest.length + 1) j
  have hm2_lt : m / 2 < 2 ^ rest.length := by rw [pow_succ'] at hm_lt; lia
  have hdecomp : m = (m / 2) * 2 + m % 2 := by lia
  have hmod_lt : m % 2 < ([init, stepMask item init] : List MaskEntry).length := by simp; lia
  have hstride := runMasks_getD_stride rest [init, stepMask item init] (1, 0, 1, 0, 0, 1)
    (m / 2) (m % 2) hm2_lt hmod_lt
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hstride
  rw [← hdecomp] at hstride
  rw [hstride]
  have hsp := bitRev_succ_split rest.length j hj
  by_cases hjlt : j < 2 ^ rest.length
  · simp only [hjlt, ↓reduceIte]
    have ⟨hmod0, hdiv⟩ := hsp.1 hjlt
    change m % 2 = 0 at hmod0
    change m / 2 = bitRev rest.length j at hdiv
    rw [hmod0, hdiv]; rfl
  · simp only [hjlt, ↓reduceIte]
    have ⟨hmod1, hdiv⟩ := hsp.2 (by lia)
    change m % 2 = 1 at hmod1
    change m / 2 = bitRev rest.length (j - 2 ^ rest.length) at hdiv
    rw [hmod1, hdiv]; rfl

private lemma packWeightsRec_spec (block : List (ℕ × ℕ)) (ph deg pc : ℕ) :
    let d := block.length
    let ws := packWeightsRec block (2 ^ d * B) ph deg pc
    let init : MaskEntry := (ph, deg, 1, 0, 0, pc)
    ws.m0 = packVec (2 ^ d) (fun j => (entryAt block init (2 ^ d - 1 - j)).1) ∧
    ws.d0 = packVec (2 ^ d) (fun j =>
      let e := entryAt block init (2 ^ d - 1 - j); e.1 * e.2.1) ∧
    ws.mP = packVec (2 ^ d) (fun j => (entryAt block init (2 ^ d - 1 - j)).2.2.2.2.2) ∧
    ws.dP = packVec (2 ^ d) (fun j =>
      let e := entryAt block init (2 ^ d - 1 - j); e.2.2.2.2.2 * e.2.1) := by
  induction block generalizing ph deg pc with
  | nil =>
    simp [packWeightsRec, packVec, packW_one, entryAt_nil]
  | cons item rest ih =>
    simp only [List.length_cons, packWeightsRec]
    have hhalf : (2 ^ (rest.length + 1) * B) / 2 = 2 ^ rest.length * B := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hhalf]
    have ihLo := ih ((item.1 - 1) * ph) (item.2 + deg) ((item.1 - 2) * pc)
    have ihHi := ih ph deg pc
    have hpow : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by rw [pow_succ]; ring
    have hstep_eq : stepMask item (ph, deg, 1, 0, 0, pc) =
        ((item.1 - 1) * ph, item.2 + deg, -1, max (3 * item.2 + 1) (item.2 + 0), item.2 + 0, (item.1 - 2) * pc) := rfl
    -- Better: split each of the 4 fields with `packVec_split` directly!
    have hsplit : ∀ (F : MaskEntry → ℕ),
        (∀ b a1 a2 a6 s1 s2 u1 u2 l1 l2 j, j < 2 ^ b.length →
          F (entryAt b (a1, a2, s1, u1, l1, a6) j) = F (entryAt b (a1, a2, s2, u2, l2, a6) j)) →
        packVec (2 ^ rest.length)
            (fun j => F (entryAt rest ((item.1 - 1) * ph, item.2 + deg, 1, 0, 0, (item.1 - 2) * pc) (2 ^ rest.length - 1 - j))) +
          (packVec (2 ^ rest.length)
            (fun j => F (entryAt rest (ph, deg, 1, 0, 0, pc) (2 ^ rest.length - 1 - j))) <<< (2 ^ rest.length * B)) =
        packVec (2 ^ (rest.length + 1))
            (fun j => F (entryAt (item :: rest) (ph, deg, 1, 0, 0, pc) (2 ^ (rest.length + 1) - 1 - j))) := by
      intro F hF
      rw [hpow, packVec_split]
      congr 1
      · refine packW_congr fun j hj => ?_
        have hj' : 2 ^ rest.length + 2 ^ rest.length - 1 - j < 2 ^ (rest.length + 1) := by rw [hpow]; lia
        rw [entryAt_cons item rest _ _ hj']
        have hnot : ¬ (2 ^ rest.length + 2 ^ rest.length - 1 - j < 2 ^ rest.length) := by lia
        simp only [hnot, ↓reduceIte, hstep_eq]
        have hsub : 2 ^ rest.length + 2 ^ rest.length - 1 - j - 2 ^ rest.length = 2 ^ rest.length - 1 - j := by lia
        rw [hsub]
        exact hF rest _ _ _ 1 (-1) 0 (max (3 * item.2 + 1) (item.2 + 0)) 0 (item.2 + 0) _ (by lia)
      · congr 1
        refine packW_congr fun j hj => ?_
        have hj' : 2 ^ rest.length + 2 ^ rest.length - 1 - (2 ^ rest.length + j) < 2 ^ (rest.length + 1) := by
          rw [hpow]; lia
        rw [entryAt_cons item rest _ _ hj']
        have hlt : 2 ^ rest.length + 2 ^ rest.length - 1 - (2 ^ rest.length + j) < 2 ^ rest.length := by lia
        simp only [hlt, ↓reduceIte]
        have hsub : 2 ^ rest.length + 2 ^ rest.length - 1 - (2 ^ rest.length + j) = 2 ^ rest.length - 1 - j := by lia
        rw [hsub]
    have hF_base : ∀ (b : List (ℕ × ℕ)) (a1 a2 a6 : ℕ) (s1 s2 : ℤ) (u1 u2 l1 l2 j : ℕ),
        j < 2 ^ b.length →
        let e1 := entryAt b (a1, a2, s1, u1, l1, a6) j
        let e2 := entryAt b (a1, a2, s2, u2, l2, a6) j
        e1.1 = e2.1 ∧ e1.2.1 = e2.2.1 ∧ e1.2.2.2.2.2 = e2.2.2.2.2.2 := by
      intro b
      induction b with
      | nil => intro _ _ _ _ _ _ _ _ _ _ _; simp [entryAt_nil]
      | cons it rs ihr =>
        intro a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj
        simp only [List.length_cons] at hj
        rw [entryAt_cons it rs _ j hj, entryAt_cons it rs _ j hj]
        split_ifs with hlt
        · exact ihr a1 a2 a6 s1 s2 u1 u2 l1 l2 j hlt
        · exact ihr ((it.1 - 1) * a1) (it.2 + a2) ((it.1 - 2) * a6) (-s1) (-s2)
            (max (3 * it.2 + 1) (it.2 + l1)) (max (3 * it.2 + 1) (it.2 + l2))
            (it.2 + u1) (it.2 + u2) (j - 2 ^ rs.length) (by rw [pow_succ] at hj; lia)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ihLo.1, ihHi.1]; exact hsplit (fun e => e.1) fun b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj =>
        (hF_base b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj).1
    · rw [ihLo.2.1, ihHi.2.1]; exact hsplit (fun e => e.1 * e.2.1) fun b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj => by
        have h := hF_base b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj; rw [h.1, h.2.1]
    · rw [ihLo.2.2.1, ihHi.2.2.1]; exact hsplit (fun e => e.2.2.2.2.2) fun b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj =>
        (hF_base b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj).2.2
    · rw [ihLo.2.2.2, ihHi.2.2.2]; exact hsplit (fun e => e.2.2.2.2.2 * e.2.1) fun b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj => by
        have h := hF_base b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj; rw [h.2.2, h.2.1]

private lemma entryAt_ignore_deg_pc (b : List (ℕ × ℕ)) (ph : ℕ) (sgn : ℤ) (tU tL : ℕ)
    (d1 d2 pc1 pc2 j : ℕ) (hj : j < 2 ^ b.length) :
    let e1 := entryAt b (ph, d1, sgn, tU, tL, pc1) j
    let e2 := entryAt b (ph, d2, sgn, tU, tL, pc2) j
    e1.1 = e2.1 ∧ e1.2.2.1 = e2.2.2.1 ∧ e1.2.2.2.1 = e2.2.2.2.1 ∧ e1.2.2.2.2.1 = e2.2.2.2.2.1 := by
  induction b generalizing ph sgn tU tL d1 d2 pc1 pc2 j with
  | nil => simp [entryAt_nil]
  | cons it rs ih =>
    simp only [List.length_cons] at hj
    rw [entryAt_cons it rs _ j hj, entryAt_cons it rs _ j hj]
    split_ifs with hlt
    · exact ih ph sgn tU tL d1 d2 pc1 pc2 j hlt
    · exact ih ((it.1 - 1) * ph) (-sgn) (max (3 * it.2 + 1) (it.2 + tL)) (it.2 + tU)
        (it.2 + d1) (it.2 + d2) ((it.1 - 2) * pc1) ((it.1 - 2) * pc2)
        (j - 2 ^ rs.length) (by rw [pow_succ] at hj; lia)

private lemma buildRawLt_spec (side denom kLo : ℕ) (block : List (ℕ × ℕ))
    (ph : ℕ) (isPos : Bool) (tU tL : ℕ) :
    let d := block.length
    let r := buildRawLt side denom kLo block (2 ^ d * B) ph isPos tU tL
    let init : MaskEntry := (ph, 0, if isPos then 1 else -1, tU, tL, 1)
    r.pos = packVec (2 ^ d) (fun j =>
      let e := entryAt block init j
      if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
    r.neg = packVec (2 ^ d) (fun j =>
      let e := entryAt block init j
      if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = -1 then denom / e.1 else 0) := by
  induction block generalizing ph isPos tU tL with
  | nil =>
    cases isPos <;> simp [buildRawLt, packVec, packW_one, entryAt_nil] <;> split_ifs <;> simp
  | cons item rest ih =>
    simp only [List.length_cons, buildRawLt]
    have hhalf : (2 ^ (rest.length + 1) * B) / 2 = 2 ^ rest.length * B := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hhalf]
    have ihLo := ih ph isPos tU tL
    have ihHi := ih ((item.1 - 1) * ph) (!isPos) (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU)
    have hpow : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by rw [pow_succ]; ring
    have hsgn : (if (!isPos) then (1 : ℤ) else -1) = -(if isPos then (1 : ℤ) else -1) := by
      cases isPos <;> rfl
    have hsplit : ∀ (want : ℤ),
        packVec (2 ^ rest.length) (fun j =>
          let e := entryAt rest (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = want then denom / e.1 else 0) +
        (packVec (2 ^ rest.length) (fun j =>
          let e := entryAt rest ((item.1 - 1) * ph, 0, if !isPos then 1 else -1,
            max (3 * item.2 + 1) (item.2 + tL), item.2 + tU, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = want then denom / e.1 else 0) <<<
          (2 ^ rest.length * B)) =
        packVec (2 ^ (rest.length + 1)) (fun j =>
          let e := entryAt (item :: rest) (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = want then denom / e.1 else 0) := by
      intro want
      rw [hpow, packVec_split]
      congr 1
      · refine packW_congr fun j hj => ?_
        rw [entryAt_cons item rest _ j (by rw [hpow]; lia)]
        simp [hj]
      · congr 1
        refine packW_congr fun j hj => ?_
        rw [entryAt_cons item rest _ (2 ^ rest.length + j) (by rw [hpow]; lia)]
        have hnot : ¬ (2 ^ rest.length + j < 2 ^ rest.length) := by lia
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, stepMask, ← hsgn]
        have hig := entryAt_ignore_deg_pc rest ((item.1 - 1) * ph) (if !isPos then 1 else -1)
          (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU) 0 (item.2 + 0) 1 ((item.1 - 2) * 1) j hj
        rw [hig.1, hig.2.1, hig.2.2.1, hig.2.2.2]
    exact ⟨by rw [ihLo.1, ihHi.1]; exact hsplit 1, by rw [ihLo.2, ihHi.2]; exact hsplit (-1)⟩

private def buckPosAt (bs : List BucketNode) (t : ℕ) : ℕ :=
  match bs.find? (fun b => b.t == t) with
  | some b => b.pos
  | none => 0

private def buckNegAt (bs : List BucketNode) (t : ℕ) : ℕ :=
  match bs.find? (fun b => b.t == t) with
  | some b => b.neg
  | none => 0

private lemma buck_find_of_lt_head {b : BucketNode} {bs : List BucketNode} {t : ℕ}
    (hsort : (b :: bs).Pairwise (fun x y => x.t < y.t)) (hlt : t < b.t) :
    (b :: bs).find? (fun x => x.t == t) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [beq_iff_eq]
  rcases List.mem_cons.mp hx with rfl | hx'
  · lia
  · have := (List.pairwise_cons.mp hsort).1 x hx'
    lia

private lemma buckPosAt_cons_of_lt {b : BucketNode} {bs : List BucketNode} {t : ℕ}
    (hsort : (b :: bs).Pairwise (fun x y => x.t < y.t)) (hlt : t < b.t) :
    buckPosAt (b :: bs) t = 0 := by
  simp [buckPosAt, buck_find_of_lt_head hsort hlt]

private lemma buckNegAt_cons_of_lt {b : BucketNode} {bs : List BucketNode} {t : ℕ}
    (hsort : (b :: bs).Pairwise (fun x y => x.t < y.t)) (hlt : t < b.t) :
    buckNegAt (b :: bs) t = 0 := by
  simp [buckNegAt, buck_find_of_lt_head hsort hlt]

private lemma buck_map_shift (halfBits : ℕ) (ys : List BucketNode) :
    let ys' := ys.map (fun b => ⟨b.t, b.pos <<< halfBits, b.neg <<< halfBits⟩)
    (ys.Pairwise (fun x y => x.t < y.t) → ys'.Pairwise (fun x y => x.t < y.t)) ∧
    (∀ kLo kHi, (∀ b ∈ ys, kLo ≤ b.t ∧ b.t ≤ kHi) → ∀ b ∈ ys', kLo ≤ b.t ∧ b.t ≤ kHi) ∧
    (∀ t, buckPosAt ys' t = buckPosAt ys t <<< halfBits ∧
          buckNegAt ys' t = buckNegAt ys t <<< halfBits) := by
  refine ⟨fun hs => ?_, fun kLo kHi hr b hb => ?_, fun t => ?_⟩
  · exact List.pairwise_map.mpr hs
  · rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    exact hr b0 hb0
  · induction ys with
    | nil => simp [buckPosAt, buckNegAt]
    | cons a rs ih =>
      simp only [List.map_cons, buckPosAt, buckNegAt, List.find?_cons]
      by_cases hat : (a.t == t) = true
      · simp [hat]
      · have hf : (a.t == t) = false := by cases h : (a.t == t) <;> simp_all
        simp only [hf]
        exact ih

private lemma mergeBuckAux_spec (halfBits kLo kHi : ℕ) :
    ∀ (f : ℕ) (xs ys : List BucketNode),
      xs.length + ys.length ≤ f →
      xs.Pairwise (fun a b => a.t < b.t) →
      ys.Pairwise (fun a b => a.t < b.t) →
      (∀ b ∈ xs, kLo ≤ b.t ∧ b.t ≤ kHi) →
      (∀ b ∈ ys, kLo ≤ b.t ∧ b.t ≤ kHi) →
      let out := mergeBuckAux halfBits f xs ys
      out.Pairwise (fun a b => a.t < b.t) ∧
      (∀ b ∈ out, kLo ≤ b.t ∧ b.t ≤ kHi) ∧
      (∀ t, buckPosAt out t = buckPosAt xs t + (buckPosAt ys t <<< halfBits) ∧
            buckNegAt out t = buckNegAt xs t + (buckNegAt ys t <<< halfBits)) := by
  intro f
  induction f with
  | zero =>
    intro xs ys hlen _ _ _ _
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by lia)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by lia)
    subst hx; subst hy
    simp [mergeBuckAux, buckPosAt, buckNegAt]
  | succ f' ih =>
    intro xs ys hlen hsx hsy hrx hry
    cases xs with
    | nil =>
      have hm := buck_map_shift halfBits ys
      refine ⟨hm.1 hsy, hm.2.1 kLo kHi hry, fun t => ?_⟩
      simpa [mergeBuckAux, buckPosAt, buckNegAt] using hm.2.2 t
    | cons a xs1 =>
      cases ys with
      | nil =>
        refine ⟨hsx, hrx, fun t => ?_⟩
        simp [mergeBuckAux, buckPosAt, buckNegAt]
      | cons b ys1 =>
        simp only [mergeBuckAux]
        have hsx' := List.pairwise_cons.mp hsx
        have hsy' := List.pairwise_cons.mp hsy
        have hrx_a := hrx a List.mem_cons_self
        have hrx_tl : ∀ c ∈ xs1, kLo ≤ c.t ∧ c.t ≤ kHi := fun c hc => hrx c (List.mem_cons_of_mem a hc)
        have hry_b := hry b List.mem_cons_self
        have hry_tl : ∀ c ∈ ys1, kLo ≤ c.t ∧ c.t ≤ kHi := fun c hc => hry c (List.mem_cons_of_mem b hc)
        have hmem_merge : ∀ {f0 : ℕ} {l1 l2 : List BucketNode} {c : BucketNode},
            c ∈ mergeBuckAux halfBits f0 l1 l2 →
            (∃ x ∈ l1, c.t = x.t) ∨ (∃ y ∈ l2, c.t = y.t) := by
          intro f0
          induction f0 with
          | zero => intro l1 _ c hc; exact Or.inl ⟨c, hc, rfl⟩
          | succ f1 ih1 =>
            intro l1 l2 c hc
            cases l1 with
            | nil =>
              rcases List.mem_map.mp hc with ⟨y, hy, rfl⟩
              exact Or.inr ⟨y, hy, rfl⟩
            | cons u us =>
              cases l2 with
              | nil => exact Or.inl ⟨c, hc, rfl⟩
              | cons v vs =>
                simp only [mergeBuckAux] at hc
                split_ifs at hc
                · rcases List.mem_cons.mp hc with hcu | htl
                  · exact Or.inl ⟨u, List.mem_cons_self, congrArg BucketNode.t hcu⟩
                  · rcases ih1 htl with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
                    · exact Or.inl ⟨x, List.mem_cons_of_mem u hx, he⟩
                    · exact Or.inr ⟨y, hy, he⟩
                · rcases List.mem_cons.mp hc with hcv | htl
                  · exact Or.inr ⟨v, List.mem_cons_self, by rw [hcv]⟩
                  · rcases ih1 htl with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
                    · exact Or.inl ⟨x, hx, he⟩
                    · exact Or.inr ⟨y, List.mem_cons_of_mem v hy, he⟩
                · rcases List.mem_cons.mp hc with hcu | htl
                  · exact Or.inl ⟨u, List.mem_cons_self, by rw [hcu]⟩
                  · rcases ih1 htl with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
                    · exact Or.inl ⟨x, List.mem_cons_of_mem u hx, he⟩
                    · exact Or.inr ⟨y, List.mem_cons_of_mem v hy, he⟩
        by_cases hab : a.t < b.t
        · simp only [hab, ↓reduceIte]
          have hrec := ih xs1 (b :: ys1) (by simp only [List.length_cons] at hlen ⊢; lia) hsx'.2 hsy hrx_tl hry
          refine ⟨List.pairwise_cons.mpr ⟨fun c hc => ?_, hrec.1⟩, ?_, fun t => ?_⟩
          · rcases hmem_merge hc with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
            · rw [he]; exact hsx'.1 x hx
            · rw [he]
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hab
              · exact lt_trans hab (hsy'.1 y hy')
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | htl
            · exact hrx_a
            · exact hrec.2.1 c htl
          · by_cases hta : a.t = t
            · subst hta
              have hy0 := buckPosAt_cons_of_lt hsy hab
              have hy0n := buckNegAt_cons_of_lt hsy hab
              rw [hy0, hy0n]; simp [buckPosAt, buckNegAt]
            · have hne : (a.t == t) = false := beq_false_of_ne hta
              simpa [buckPosAt, buckNegAt, List.find?_cons, hne] using hrec.2.2 t
        · by_cases hba : b.t < a.t
          · simp only [hab, hba, ↓reduceIte]
            have hrec := ih (a :: xs1) ys1 (by simp only [List.length_cons] at hlen ⊢; lia) hsx hsy'.2 hrx hry_tl
            refine ⟨List.pairwise_cons.mpr ⟨fun c hc => ?_, hrec.1⟩, ?_, fun t => ?_⟩
            · rcases hmem_merge hc with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
              · rw [he]
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hba
                · exact lt_trans hba (hsx'.1 x hx')
              · rw [he]; exact hsy'.1 y hy
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | htl
              · exact hry_b
              · exact hrec.2.1 c htl
            · by_cases htb : b.t = t
              · subst htb
                have hx0 := buckPosAt_cons_of_lt hsx hba
                have hx0n := buckNegAt_cons_of_lt hsx hba
                rw [hx0, hx0n]; simp [buckPosAt, buckNegAt]
              · have hne : (b.t == t) = false := beq_false_of_ne htb
                simpa [buckPosAt, buckNegAt, List.find?_cons, hne] using hrec.2.2 t
          · have heq : a.t = b.t := by lia
            simp only [hab, hba, ↓reduceIte]
            have hrec := ih xs1 ys1 (by simp at hlen; lia) hsx'.2 hsy'.2 hrx_tl hry_tl
            refine ⟨List.pairwise_cons.mpr ⟨fun c hc => ?_, hrec.1⟩, ?_, fun t => ?_⟩
            · rcases hmem_merge hc with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
              · rw [he]; exact hsx'.1 x hx
              · rw [he, heq]; exact hsy'.1 y hy
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | htl
              · exact hrx_a
              · exact hrec.2.1 c htl
            · by_cases hta : a.t = t
              · subst hta
                simp [buckPosAt, buckNegAt, heq.symm]
              · have hnea : (a.t == t) = false := beq_false_of_ne hta
                have hneb : (b.t == t) = false := beq_false_of_ne (by lia)
                simpa [buckPosAt, buckNegAt, List.find?_cons, hnea, hneb] using hrec.2.2 t

private lemma buildBucketsRange_spec (side denom kLo kHi : ℕ) (block : List (ℕ × ℕ))
    (ph : ℕ) (isPos : Bool) (tU tL : ℕ) :
    let d := block.length
    let bs := buildBucketsRange side denom kLo kHi block (2 ^ d * B) ph isPos tU tL
    let init : MaskEntry := (ph, 0, if isPos then 1 else -1, tU, tL, 1)
    bs.Pairwise (fun a b => a.t < b.t) ∧
    (∀ b ∈ bs, kLo ≤ b.t ∧ b.t ≤ kHi) ∧
    (∀ t, kLo ≤ t → t ≤ kHi →
      buckPosAt bs t = packVec (2 ^ d) (fun j =>
        let e := entryAt block init j
        if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
      buckNegAt bs t = packVec (2 ^ d) (fun j =>
        let e := entryAt block init j
        if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = -1 then denom / e.1 else 0)) := by
  induction block generalizing ph isPos tU tL with
  | nil =>
    simp only [List.length_nil, pow_zero, buildBucketsRange]
    set th := if side == 0 then tU else tL
    by_cases hrg : (kLo <= th && th <= kHi) = true
    · simp only [hrg, ↓reduceIte]
      have hrg' : kLo ≤ th ∧ th ≤ kHi := by simpa [Bool.and_eq_true] using hrg
      cases isPos with
      | true =>
        refine ⟨by simp, by simp [hrg'], fun t _ _ => ?_⟩
        simp only [buckPosAt, buckNegAt, packVec, packW_one, entryAt_nil, ↓reduceIte, List.find?_cons, List.find?_nil]
        by_cases hteq : th = t
        · have hbt : (th == t) = true := beq_iff_eq.mpr hteq
          rw [hbt]; dsimp only [th] at hteq; simp only [beq_iff_eq] at hteq
          simp [hteq]
        · have hbf : (th == t) = false := beq_false_of_ne hteq
          rw [hbf]; dsimp only [th] at hteq; simp only [beq_iff_eq] at hteq
          simp [hteq]
      | false =>
        refine ⟨by simp, by simp [hrg'], fun t _ _ => ?_⟩
        simp only [buckPosAt, buckNegAt, packVec, packW_one, entryAt_nil, Bool.false_eq_true, ↓reduceIte, List.find?_cons, List.find?_nil]
        by_cases hteq : th = t
        · have hbt : (th == t) = true := beq_iff_eq.mpr hteq
          rw [hbt]; dsimp only [th] at hteq; simp only [beq_iff_eq] at hteq
          simp [hteq]
        · have hbf : (th == t) = false := beq_false_of_ne hteq
          rw [hbf]; dsimp only [th] at hteq; simp only [beq_iff_eq] at hteq
          simp [hteq]
    · simp only [hrg, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (kLo ≤ th ∧ th ≤ kHi) := by simpa [Bool.and_eq_true] using hrg
      refine ⟨by simp, by simp, fun t ht1 ht2 => ?_⟩
      have hne : th ≠ t := fun h => hnot ⟨h ▸ ht1, h ▸ ht2⟩
      cases isPos <;>
        (simp only [buckPosAt, buckNegAt, List.find?_nil, packVec, packW_one, entryAt_nil];
         change 0 = (if th = t ∧ _ then denom / ph else 0) ∧ 0 = (if th = t ∧ _ then denom / ph else 0);
         simp [hne])
  | cons item rest ih =>
    simp only [List.length_cons, buildBucketsRange]
    have hhalf : (2 ^ (rest.length + 1) * B) / 2 = 2 ^ rest.length * B := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hhalf]
    set lo := buildBucketsRange side denom kLo kHi rest (2 ^ rest.length * B) ph isPos tU tL
    set hi := buildBucketsRange side denom kLo kHi rest (2 ^ rest.length * B)
      ((item.1 - 1) * ph) (!isPos) (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU)
    have ihLo := ih ph isPos tU tL
    have ihHi := ih ((item.1 - 1) * ph) (!isPos) (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU)
    have hpow : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by rw [pow_succ]; ring
    have hsgn : (if (!isPos) then (1 : ℤ) else -1) = -(if isPos then (1 : ℤ) else -1) := by
      cases isPos <;> rfl
    have hcomb : ∀ (out : List BucketNode),
        out.Pairwise (fun a b => a.t < b.t) →
        (∀ b ∈ out, kLo ≤ b.t ∧ b.t ≤ kHi) →
        (∀ t, buckPosAt out t = buckPosAt lo t + (buckPosAt hi t <<< (2 ^ rest.length * B)) ∧
              buckNegAt out t = buckNegAt lo t + (buckNegAt hi t <<< (2 ^ rest.length * B))) →
        out.Pairwise (fun a b => a.t < b.t) ∧
        (∀ b ∈ out, kLo ≤ b.t ∧ b.t ≤ kHi) ∧
        (∀ t, kLo ≤ t → t ≤ kHi →
          buckPosAt out t = packVec (2 ^ (rest.length + 1)) (fun j =>
            let e := entryAt (item :: rest) (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
          buckNegAt out t = packVec (2 ^ (rest.length + 1)) (fun j =>
            let e := entryAt (item :: rest) (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = -1 then denom / e.1 else 0)) := by
      intro out hso hro hbo
      refine ⟨hso, hro, fun t ht1 ht2 => ?_⟩
      have hsplit : ∀ (want : ℤ),
          packVec (2 ^ rest.length) (fun j =>
            let e := entryAt rest (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = want then denom / e.1 else 0) +
          (packVec (2 ^ rest.length) (fun j =>
            let e := entryAt rest ((item.1 - 1) * ph, 0, if !isPos then 1 else -1,
              max (3 * item.2 + 1) (item.2 + tL), item.2 + tU, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = want then denom / e.1 else 0) <<<
            (2 ^ rest.length * B)) =
          packVec (2 ^ (rest.length + 1)) (fun j =>
            let e := entryAt (item :: rest) (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = want then denom / e.1 else 0) := by
        intro want
        rw [hpow, packVec_split]
        congr 1
        · refine packW_congr fun j hj => ?_
          rw [entryAt_cons item rest _ j (by rw [hpow]; lia)]
          simp [hj]
        · congr 1
          refine packW_congr fun j hj => ?_
          rw [entryAt_cons item rest _ (2 ^ rest.length + j) (by rw [hpow]; lia)]
          have hnot : ¬ (2 ^ rest.length + j < 2 ^ rest.length) := by lia
          simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, stepMask, ← hsgn]
          have hig := entryAt_ignore_deg_pc rest ((item.1 - 1) * ph) (if !isPos then 1 else -1)
            (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU) 0 (item.2 + 0) 1 ((item.1 - 2) * 1) j hj
          rw [hig.1, hig.2.1, hig.2.2.1, hig.2.2.2]
      exact ⟨by rw [(hbo t).1, (ihLo.2.2 t ht1 ht2).1, (ihHi.2.2 t ht1 ht2).1]; exact hsplit 1,
             by rw [(hbo t).2, (ihLo.2.2 t ht1 ht2).2, (ihHi.2.2 t ht1 ht2).2]; exact hsplit (-1)⟩
    cases hlo : lo with
    | nil =>
      cases hhi : hi with
      | nil =>
        refine hcomb [] (by simp) (by simp) fun t => by simp [hlo, hhi, buckPosAt, buckNegAt]
      | cons b bs =>
        have hm := buck_map_shift (2 ^ rest.length * B) (b :: bs)
        refine hcomb _ (hm.1 (hhi ▸ ihHi.1)) (hm.2.1 kLo kHi (hhi ▸ ihHi.2.1)) fun t => ?_
        simpa [hlo, hhi, buckPosAt, buckNegAt] using hm.2.2 t
    | cons a as =>
      cases hhi : hi with
      | nil =>
        refine hcomb (a :: as) (hlo ▸ ihLo.1) (hlo ▸ ihLo.2.1) fun t => by
          simp [hlo, hhi, buckPosAt, buckNegAt]
      | cons b bs =>
        have hm := mergeBuckAux_spec (2 ^ rest.length * B) kLo kHi
          ((a :: as).length + (b :: bs).length) (a :: as) (b :: bs) le_rfl
          (hlo ▸ ihLo.1) (hhi ▸ ihHi.1) (hlo ▸ ihLo.2.1) (hhi ▸ ihHi.2.1)
        refine hcomb _ hm.1 hm.2.1 fun t => by simpa [hlo, hhi] using hm.2.2 t

end BitRevAndMasks

section EvalEquivalence

private lemma buildHeadMasks_invariants (block : List (ℕ × ℕ)) (h3 : ∀ q ∈ block, 3 ≤ q.1) :
    let entries := buildHeadMasks block
    let denom := (block.map (fun q => q.1 - 1)).prod
    entries.length = 2 ^ block.length ∧
    (∃ last tl, entries.reverse = last :: tl ∧ last.1 = denom) ∧
    (∀ e ∈ entries,
      0 < e.1 ∧ e.1 ∣ denom ∧ e.2.2.2.2.2 ≤ e.1 ∧
      e.2.1 ≤ (block.map Prod.snd).sum ∧
      (e.2.2.1 = 1 ∨ e.2.2.1 = -1) ∧
      e.2.2.2.1 ≤ (maxThreshUB block).1 ∧ e.2.2.2.2.1 ≤ (maxThreshUB block).2) ∧
    (entries.map (fun e => denom / e.1)).sum = (block.map Prod.fst).prod := by
  induction block using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [buildHeadMasks], ⟨(1, 0, 1, 0, 0, 1), [], by simp [buildHeadMasks]⟩,
      fun e he => by simp [buildHeadMasks, maxThreshUB] at he ⊢; rcases he with rfl; simp,
      by simp [buildHeadMasks]⟩
  | append_singleton bs item ih =>
    rcases item with ⟨p, cost⟩
    have h3_bs : ∀ q ∈ bs, 3 ≤ q.1 := fun q hq => h3 q (List.mem_append_left _ hq)
    have hp3 : 3 ≤ p := h3 (p, cost) (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hlen, ⟨last0, tl0, hrev0, hlast0⟩, hinv, hsum⟩ := ih h3_bs
    have hbm : buildHeadMasks (bs ++ [(p, cost)]) =
        buildHeadMasks bs ++ (buildHeadMasks bs).map (stepMask (p, cost)) := by
      unfold buildHeadMasks; rw [List.foldl_append]; rfl
    have hmt : maxThreshUB (bs ++ [(p, cost)]) =
        (max (maxThreshUB bs).1 (max (3 * cost + 1) (cost + (maxThreshUB bs).2)),
         max (maxThreshUB bs).2 (cost + (maxThreshUB bs).1)) := by
      unfold maxThreshUB; rw [List.foldl_append]; rfl
    have hden : ((bs ++ [(p, cost)]).map (fun q => q.1 - 1)).prod =
        (bs.map (fun q => q.1 - 1)).prod * (p - 1) := by
      simp [List.map_append, List.prod_append]
    set D0 := (bs.map (fun q => q.1 - 1)).prod
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbm, List.length_append, List.length_map, hlen, List.length_append, List.length_singleton,
        pow_succ]; ring
    · refine ⟨stepMask (p, cost) last0, tl0.map (stepMask (p, cost)) ++ (buildHeadMasks bs).reverse, ?_, ?_⟩
      · rw [hbm, List.reverse_append, ← List.map_reverse, hrev0, List.map_cons, List.cons_append]
      · rw [hden]; simp [stepMask, hlast0, mul_comm]
    · intro e he
      rw [hbm, List.mem_append] at he
      rw [hden, hmt]
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      rcases he with he0 | he1
      · obtain ⟨hpos, hdvd, hpc, hdeg, hsgn, htU, htL⟩ := hinv e he0
        exact ⟨hpos, dvd_mul_of_dvd_left hdvd (p - 1), hpc, by lia, hsgn,
          le_trans htU (le_max_left _ _), le_trans htL (le_max_left _ _)⟩
      · rcases List.mem_map.mp he1 with ⟨e0, he0, rfl⟩
        obtain ⟨hpos, hdvd, hpc, hdeg, hsgn, htU, htL⟩ := hinv e0 he0
        refine ⟨Nat.mul_pos (by lia) hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [mul_comm D0 (p - 1)]; exact mul_dvd_mul_left (p - 1) hdvd
        · exact Nat.mul_le_mul (by lia) hpc
        · simp [stepMask]; lia
        · simp only [stepMask]; rcases hsgn with h | h <;> simp [h]
        · simp only [stepMask]
          exact le_trans (max_le_max_left _ (Nat.add_le_add_left htL cost)) (le_max_right _ _)
        · simp only [stepMask]
          exact le_trans (Nat.add_le_add_left htU cost) (le_max_right _ _)
    · rw [hbm, hden, List.map_append, List.sum_append, List.map_map]
      have h1 : ((buildHeadMasks bs).map fun e => D0 * (p - 1) / e.1).sum =
          (p - 1) * ((buildHeadMasks bs).map fun e => D0 / e.1).sum := by
        have hcongr : (buildHeadMasks bs).map (fun e => D0 * (p - 1) / e.1) =
            (buildHeadMasks bs).map (fun e => (p - 1) * (D0 / e.1)) := by
          refine List.map_congr_left fun e he => ?_
          rcases (hinv e he).2.1 with ⟨q, hq⟩
          have hepos := (hinv e he).1
          rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hepos,
            Nat.mul_div_cancel_left _ hepos, mul_comm]
        rw [hcongr]
        clear hcongr
        induction buildHeadMasks bs with
        | nil => simp
        | cons x xs ihx => simp [ihx, mul_add]
      have h2 : ((buildHeadMasks bs).map ((fun e => D0 * (p - 1) / e.1) ∘ stepMask (p, cost))).sum =
          ((buildHeadMasks bs).map fun e => D0 / e.1).sum := by
        congr 1
        refine List.map_congr_left fun e _ => ?_
        simp only [Function.comp_apply, stepMask, mul_comm D0 (p - 1), Nat.mul_div_mul_left _ _ (by lia : 0 < p - 1)]
      rw [h1, h2, hsum]
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
      have : (p - 1) * (bs.map Prod.fst).prod + (bs.map Prod.fst).prod =
          (bs.map Prod.fst).prod * p := by
        zify [show 1 ≤ p by lia]; ring
      exact this

private lemma sosChunk_spec_local (hb : ℕ) (hhb : 0 < hb) :
    ∀ (q f : ℕ) (l : List ℤ), l.length = 2 * hb * q → q ≤ f →
      let out := sosSuperset.pass.chunk hb f l
      out.length = l.length ∧
      ∀ t < l.length,
        out.getD t 0 = if (t / hb) % 2 = 0 then l.getD t 0 + l.getD (t + hb) 0 else l.getD t 0 := by
  intro q
  induction q with
  | zero =>
    intro f l hlen _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    cases f <;> simp [sosSuperset.pass.chunk]
  | succ q' ih =>
    intro f l hlen hqf
    cases f with
    | zero => lia
    | succ f' =>
      unfold sosSuperset.pass.chunk
      have hne : l.isEmpty = false := by cases l with | nil => simp at hlen; lia | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      set lo := l.take hb
      set rest1 := l.drop hb
      set hi := rest1.take hb
      set rest2 := rest1.drop hb
      set lo' := List.zipWith (· + ·) lo hi
      have hlo_len : lo.length = hb := by simp only [lo, List.length_take]; lia
      have hrest1_len : rest1.length = 2 * hb * q' + hb := by simp only [rest1, List.length_drop]; lia
      have hhi_len : hi.length = hb := by simp only [hi, List.length_take]; lia
      have hrest2_len : rest2.length = 2 * hb * q' := by simp only [rest2, List.length_drop]; lia
      have hlo'_len : lo'.length = hb := by simp only [lo', List.length_zipWith, hlo_len, hhi_len, min_self]
      have hrec := ih f' rest2 hrest2_len (by lia)
      refine ⟨by simp only [List.length_append, hlo'_len, hhi_len, hrec.1, hrest2_len, hlen]; ring, fun t ht => ?_⟩
      by_cases ht1 : t < hb
      · have hdiv0 : (t / hb) % 2 = 0 := by rw [Nat.div_eq_of_lt ht1]
        simp only [hdiv0, ↓reduceIte]
        rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlo'_len]; lia),
          List.getElem_append_left (by lia : t < lo'.length)]
        simp only [lo', List.getElem_zipWith, lo, hi, rest1, List.getElem_take, List.getElem_drop]
        rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
        congr 2; lia
      · by_cases ht2 : t < 2 * hb
        · have hdiv1 : ¬ (t / hb) % 2 = 0 := by
            have hq1 : t / hb = 1 := Nat.div_eq_of_lt_le (by lia) (by lia)
            rw [hq1]; decide
          simp only [hdiv1, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [hlo'_len, hhi_len]; lia),
            List.getElem_append_left (by simp [hlo'_len, hhi_len]; lia),
            List.getElem_append_right (by lia : lo'.length ≤ t)]
          simp only [hlo'_len, hi, rest1, List.getElem_take, List.getElem_drop]
          rw [List.getD_eq_getElem _ _ ht]
          congr 1; lia
        · set t' := t - 2 * hb
          have ht'_lt : t' < rest2.length := by lia
          have hdiv_eq : (t' / hb) % 2 = (t / hb) % 2 := by
            have hstep : t = t' + 2 * hb := by lia
            rw [hstep, show t' + 2 * hb = t' + hb * 2 by ring, Nat.add_mul_div_left _ _ hhb,
              Nat.add_mod_right]
          rw [List.getD_eq_getElem _ _ (by simp [hlo'_len, hhi_len, hrec.1, hrest2_len]; lia),
            List.getElem_append_right (by simp [hlo'_len, hhi_len]; lia),
            ← List.getD_eq_getElem _ _ (by rw [hrec.1]; simp [hlo'_len, hhi_len]; lia)]
          have hsub : t - (lo' ++ hi).length = t' := by simp [hlo'_len, hhi_len, t']; lia
          rw [hsub, hrec.2 t' ht'_lt, hdiv_eq]
          have hrest2_get : ∀ u, u < rest2.length → rest2.getD u 0 = l.getD (u + 2 * hb) 0 := fun u hu => by
            rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ (by lia)]
            simp only [rest2, rest1, List.getElem_drop]; congr 1; lia
          by_cases hpar : (t / hb) % 2 = 0
          · have ht'hb : t' + hb < rest2.length := by
              have hq_even : (t' / hb) % 2 = 0 := by rwa [hdiv_eq]
              have hq_lt : t' / hb < 2 * q' := by
                have ht'_lt' : t' < (2 * q') * hb := by rw [hrest2_len] at ht'_lt; linarith
                exact (Nat.div_lt_iff_lt_mul hhb).mpr ht'_lt'
              have hdm := Nat.div_add_mod t' hb
              have hmod_lt := Nat.mod_lt t' hhb
              have h1 : hb * (t' / hb + 2) ≤ hb * (2 * q') := Nat.mul_le_mul_left hb (by lia)
              have h2 : hb * (t' / hb + 2) = hb * (t' / hb) + hb + hb := by ring
              have h3 : 2 * hb * q' = hb * (2 * q') := by ring
              lia
            simp only [hpar, ↓reduceIte, hrest2_get t' ht'_lt, hrest2_get (t' + hb) ht'hb]
            congr 2 <;> lia
          · simp only [hpar, ↓reduceIte, hrest2_get t' ht'_lt]
            congr 1; lia

private lemma sosSuperset_spec_local (d : ℕ) (xs : List ℤ) (hlen : xs.length = 2 ^ d) :
    (sosSuperset d xs).length = 2 ^ d ∧
    ∀ m < 2 ^ d,
      (sosSuperset d xs).getD m 0 =
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < d, m.testBit b = true → m'.testBit b = true) then xs.getD m' 0 else 0 := by
  classical
  have hpass : ∀ (rem j : ℕ) (cur : List ℤ), j + rem = d → cur.length = 2 ^ d →
      (∀ m < 2 ^ d, cur.getD m 0 = ∑ m' ∈ Finset.range (2 ^ d),
        if (∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
           (∀ b, j ≤ b → m'.testBit b = m.testBit b)
        then xs.getD m' 0 else 0) →
      (sosSuperset.pass rem (2 ^ j) cur).length = 2 ^ d ∧
      ∀ m < 2 ^ d, (sosSuperset.pass rem (2 ^ j) cur).getD m 0 =
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < d, m.testBit b = true → m'.testBit b = true) then xs.getD m' 0 else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro j cur hjd hcl hcur
      have hjeq : j = d := by lia
      subst j
      refine ⟨by simpa [sosSuperset.pass] using hcl, fun m hm => ?_⟩
      simp only [sosSuperset.pass]
      rw [hcur m hm]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      have hm'_lt : m' < 2 ^ d := Finset.mem_range.mp hm'
      have hhi : ∀ b, d ≤ b → m'.testBit b = m.testBit b := fun b hb => by
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm'_lt (Nat.pow_le_pow_right (by decide) hb)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hb))]
      have hiff : ((∀ b < d, m.testBit b = true → m'.testBit b = true) ∧
          (∀ b, d ≤ b → m'.testBit b = m.testBit b)) ↔
          (∀ b < d, m.testBit b = true → m'.testBit b = true) := ⟨And.left, fun h => ⟨h, hhi⟩⟩
      simp only [hiff]
    | succ rem' ih =>
      intro j cur hjd hcl hcur
      unfold sosSuperset.pass
      have hhb_pos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hlen_mul : cur.length = 2 * 2 ^ j * 2 ^ rem' := by
        rw [hcl, ← hjd, pow_add, pow_succ']; ring
      have hq_le : 2 ^ rem' ≤ cur.length + 1 := by
        have h1 : 1 ≤ 2 * 2 ^ j := by lia
        have h2 := Nat.mul_le_mul_right (2 ^ rem') h1
        lia
      have hchk := sosChunk_spec_local (2 ^ j) hhb_pos (2 ^ rem') (cur.length + 1) cur hlen_mul hq_le
      rw [show 2 ^ j * 2 = 2 ^ (j + 1) by rw [pow_succ]]
      refine ih (j + 1) _ (by lia) (hchk.1.trans hcl) fun m hm => ?_
      rw [hchk.2 m (by lia)]
      have hbit_iff : (m / 2 ^ j) % 2 = 0 ↔ m.testBit j = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false_iff_not]; lia
      by_cases hmj : m.testBit j = false
      · have hmod0 : (m / 2 ^ j) % 2 = 0 := hbit_iff.mpr hmj
        simp only [hmod0, ↓reduceIte]
        have hm2_lt : m + 2 ^ j < 2 ^ d := by
          have hq_lt : m / 2 ^ j < 2 * 2 ^ rem' := by
            rw [← hcl, hlen_mul] at hm
            exact (Nat.div_lt_iff_lt_mul hhb_pos).mpr (by rw [mul_comm, ← mul_assoc, mul_comm (2 ^ j)]; exact hm)
          have hdm := Nat.div_add_mod m (2 ^ j)
          have hmod_lt := Nat.mod_lt m hhb_pos
          have h1 : 2 ^ j * (m / 2 ^ j + 2) ≤ 2 ^ j * (2 * 2 ^ rem') := Nat.mul_le_mul_left _ (by lia)
          have h2 : 2 ^ j * (m / 2 ^ j + 2) = 2 ^ j * (m / 2 ^ j) + 2 ^ j + 2 ^ j := by ring
          have h3 : 2 * 2 ^ j * 2 ^ rem' = 2 ^ j * (2 * 2 ^ rem') := by ring
          rw [← hcl, hlen_mul]; lia
        have hbit_add : ∀ b, (m + 2 ^ j).testBit b = (decide (b = j) || m.testBit b) := fun b => by
          rw [Nat.add_comm]
          simpa [eq_comm] using testBit_two_pow_add_local j m b hmj
        rw [hcur m hm, hcur (m + 2 ^ j) hm2_lt, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have h1_iff :
            ((∀ b < j, (m + 2 ^ j).testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = (m + 2 ^ j).testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = true ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => hl b hb (by rw [hbit_add, hmb, Bool.or_true]),
              by simpa [hbit_add] using hr j le_rfl, fun b hb => by
                have h := hr b (by lia); rw [hbit_add] at h
                simpa [show b ≠ j by lia] using h⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨fun b hb hmb => hl b hb (by
              rw [hbit_add] at hmb; simpa [show b ≠ j by lia] using hmb), fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · simp [hbit_add, hmj']
            · rw [hbit_add, hr b (by lia)]; simp [show b ≠ j by lia]
        have h0_iff :
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = false ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨hl, hmj ▸ hr j le_rfl, fun b hb => hr b (by lia)⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨hl, fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hmj', hmj]
            · exact hr b (by lia)
        have ht_iff :
            ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨fun b hb => hl b (by lia), hr⟩
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, hr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
            · exact hl b hlt hmb
            · rw [hmj] at hmb; exact absurd hmb Bool.false_ne_true
        simp only [h0_iff, h1_iff, ht_iff]
        cases hmj' : m'.testBit j <;> by_cases hP : ∀ b < j, m.testBit b = true → m'.testBit b = true <;>
          by_cases hQ : ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b <;> simp [hP]
      · have hmjt : m.testBit j = true := by cases hm_eq : m.testBit j <;> simp_all
        have hmod1 : ¬ (m / 2 ^ j) % 2 = 0 := fun h => hmj (hbit_iff.mp h)
        simp only [hmod1, ↓reduceIte]
        rw [hcur m hm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have hiff :
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, fun b hb => hr b (by lia)⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | hbeq
            · exact hl b hlt hmb
            · rw [hbeq, hr j le_rfl, hmjt]
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb => hl b (by lia), fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hl j (Nat.lt_succ_self j) hmjt, hmjt]
            · exact hr b (by lia)
        simp [hiff]
  exact hpass d 0 xs (Nat.zero_add d) hlen fun m hm => by
    rw [Finset.sum_eq_single m]
    · split_ifs with h
      · rfl
      · exact absurd ⟨fun _ hb => absurd hb (Nat.not_lt_zero _), fun _ _ => rfl⟩ h
    · intro m' _ hne
      split_ifs with h
      · exact absurd (Nat.eq_of_testBit_eq fun b => h.2 b (Nat.zero_le b)) hne
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot

/-- Exact `σ = 0` head-profile evaluation with strict threshold `< k` (equals `evalHeadProfileAt` at `k - 1`
    for `k > 0`, and evaluates to `(0, 0)` at `k = 0`). -/
private def evalHeadProfileLt (block : List (ℕ × ℕ)) (side : ℕ) (prim : Bool) (k : ℕ) : ℤ × ℤ :=
  let entries := buildHeadMasks block
  let denom : ℤ :=
    match entries.reverse with
    | [] => 1
    | last :: _ => (last.1 : ℤ)
  let rawCoeff : List ℤ := entries.map fun ⟨ph, _, sgn, tU, tL, _⟩ =>
    let th := if side == 0 then tU else tL
    if th < k then sgn * (denom / (ph : ℤ)) else 0
  let signed := sosSuperset block.length rawCoeff
  evalHeadProfileAt.sumW prim denom signed entries 0 0

private lemma evalHeadProfileLt_succ (block : List (ℕ × ℕ)) (side : ℕ) (prim : Bool) (k : ℕ) :
    evalHeadProfileLt block side prim (k + 1) = evalHeadProfileAt block side prim k := by
  unfold evalHeadProfileLt evalHeadProfileAt
  dsimp only
  congr 2
  refine List.map_congr_left fun e _ => ?_
  rcases e with ⟨ph, deg, sgn, tU, tL, pc⟩
  by_cases h : (if side == 0 then tU else tL) ≤ k
  · have h' : (if side == 0 then tU else tL) < k + 1 := Nat.lt_succ_iff.mpr h
    simp only [h, h', ↓reduceIte]
    cases (buildHeadMasks block).reverse <;> rfl
  · have h' : ¬ (if side == 0 then tU else tL) < k + 1 := fun hlt => h (Nat.lt_succ_iff.mp hlt)
    simp only [h, h', ↓reduceIte]

private lemma sumW_spec (prim : Bool) (denom : ℤ) :
    ∀ (sgs : List ℤ) (es : List MaskEntry) (ms mm : ℤ),
      sgs.length = es.length →
      evalHeadProfileAt.sumW prim denom sgs es ms mm =
        (ceilDiv ((ms + ∑ m ∈ Finset.range es.length,
          (Int.natAbs (sgs.getD m 0) : ℤ) *
            (if prim then ((es.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
             else ((es.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ))) * OrdS18) denom,
         ceilDiv ((mm + ∑ m ∈ Finset.range es.length,
          (Int.natAbs (sgs.getD m 0) : ℤ) *
            (if prim then ((es.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
             else ((es.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ)) *
            ((es.getD m (1, 0, 1, 0, 0, 1)).2.1 : ℤ)) * OrdS18) denom) := by
  intro sgs
  induction sgs with
  | nil =>
    intro es ms mm hlen
    cases es with
    | nil => simp [evalHeadProfileAt.sumW]
    | cons _ _ => simp at hlen
  | cons sg sgs' ih =>
    intro es ms mm hlen
    cases es with
    | nil => simp at hlen
    | cons e es' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [evalHeadProfileAt.sumW]
      rw [ih es' _ _ hlen]
      simp only [List.length_cons, Finset.sum_range_succ']
      have h0 : (sg :: sgs').getD 0 0 = sg := rfl
      have h0e : (e :: es').getD 0 (1, 0, 1, 0, 0, 1) = e := rfl
      have hs : ∀ m, (sg :: sgs').getD (m + 1) 0 = sgs'.getD m 0 := fun _ => rfl
      have hse : ∀ m, (e :: es').getD (m + 1) (1, 0, 1, 0, 0, 1) = es'.getD m (1, 0, 1, 0, 0, 1) := fun _ => rfl
      simp only [h0, h0e, hs, hse]
      congr 2 <;> ring

private def rawPosFn (block : List (ℕ × ℕ)) (denom side k : ℕ) (j : ℕ) : ℕ :=
  let e := entryAt block (1, 0, 1, 0, 0, 1) j
  if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < k ∧ e.2.2.1 = 1 then denom / e.1 else 0

private def rawNegFn (block : List (ℕ × ℕ)) (denom side k : ℕ) (j : ℕ) : ℕ :=
  let e := entryAt block (1, 0, 1, 0, 0, 1) j
  if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < k ∧ e.2.2.1 = -1 then denom / e.1 else 0

private def sosFn (d : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ j' ∈ Finset.range (2 ^ d),
    if (∀ b < d, j.testBit b = true → j'.testBit b = true) then f j' else 0

private lemma swarStep_eq_evalHeadProfileLt
    (block : List (ℕ × ℕ)) (denom side k : ℕ)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS)
    (hdot_lt : 2 ^ block.length * HALF_BIAS * (denom * max 1 (block.map Prod.snd).sum) < 2 ^ B) :
    let d := block.length
    let N := 2 ^ d
    let ws := packWeightsRec block (N * B) 1 0 1
    let allMask := (1 <<< (N * B)) - 1
    let biasVec := repLane N HALF_BIAS
    let signMask := repLane N (1 <<< SIGN_BIT)
    let curPos := packVec N (sosFn d (rawPosFn block denom side k))
    let curNeg := packVec N (sosFn d (rawNegFn block denom side k))
    let ab := absDiffPacked allMask biasVec signMask curPos curNeg
    (ceilDiv ((dotPacked N ab ws.m0 : ℤ) * OrdS18) (denom : ℤ),
     ceilDiv ((dotPacked N ab ws.d0 : ℤ) * OrdS18) (denom : ℤ)) =
      evalHeadProfileLt block side false k ∧
    (ceilDiv ((dotPacked N ab ws.mP : ℤ) * OrdS18) (denom : ℤ),
     ceilDiv ((dotPacked N ab ws.dP : ℤ) * OrdS18) (denom : ℤ)) =
      evalHeadProfileLt block side true k := by
  set d := block.length
  set N := 2 ^ d
  have hN_pos : 0 < N := Nat.two_pow_pos d
  obtain ⟨hlen_e, ⟨last, tl, hrev, hlast⟩, hinv, hsum_den⟩ := buildHeadMasks_invariants block h3
  have hlast_eq : last.1 = denom := hlast.trans hden.symm
  have hentry_mem : ∀ j < N, entryAt block (1, 0, 1, 0, 0, 1) j ∈ buildHeadMasks block := fun j _ => by
    unfold entryAt
    rw [← buildHeadMasks_eq_from]
    have hlt : bitRev d j < (buildHeadMasks block).length := by rw [hlen_e]; exact bitRev_lt d j
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  -- Total sum of `denom / e.1` over all `j < N` equals `prod_p < HALF_BIAS`
  have hsum_all :
      (∑ j ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j).1) =
        (block.map Prod.fst).prod := by
    rw [← hsum_den, hden]
    have h1 : (∑ j ∈ Finset.range N,
        (block.map (fun q => q.1 - 1)).prod / (entryAt block (1, 0, 1, 0, 0, 1) j).1) =
      (∑ m ∈ Finset.range N,
        (block.map (fun q => q.1 - 1)).prod / ((buildHeadMasks block).getD m (1, 0, 1, 0, 0, 1)).1) := by
      simpa [entryAt, buildHeadMasks_eq_from] using sum_bitRev d
        (fun m => (block.map (fun q => q.1 - 1)).prod / ((buildHeadMasks block).getD m (1, 0, 1, 0, 0, 1)).1)
    rw [h1]
    have hlist : ∀ (l : List MaskEntry) (f : MaskEntry → ℕ),
        (l.map f).sum = ∑ m ∈ Finset.range l.length, f (l.getD m (1, 0, 1, 0, 0, 1)) := by
      intro l f
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
        rw [add_comm, ih]; rfl
    rw [hlist (buildHeadMasks block) _, hlen_e]
  have hsos_pos_lt : ∀ j < N, sosFn d (rawPosFn block denom side k) j < HALF_BIAS := fun j _ => by
    calc sosFn d (rawPosFn block denom side k) j
        ≤ ∑ j' ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j').1 := by
          refine Finset.sum_le_sum fun j' _ => ?_
          dsimp only [rawPosFn]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _
      _ = (block.map Prod.fst).prod := hsum_all
      _ < HALF_BIAS := hprod_lt
  have hsos_neg_lt : ∀ j < N, sosFn d (rawNegFn block denom side k) j < HALF_BIAS := fun j _ => by
    calc sosFn d (rawNegFn block denom side k) j
        ≤ ∑ j' ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j').1 := by
          refine Finset.sum_le_sum fun j' _ => ?_
          dsimp only [rawNegFn]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _
      _ = (block.map Prod.fst).prod := hsum_all
      _ < HALF_BIAS := hprod_lt
  have hab_eq := absDiffPacked_sound N
    (sosFn d (rawPosFn block denom side k)) (sosFn d (rawNegFn block denom side k))
    hsos_pos_lt hsos_neg_lt
  set abFn : ℕ → ℕ := fun j =>
    ((sosFn d (rawPosFn block denom side k) j : ℤ) -
     (sosFn d (rawNegFn block denom side k) j : ℤ)).natAbs
  have hab_le : ∀ j < N, abFn j ≤ HALF_BIAS := fun j hj => by
    have h1 := hsos_pos_lt j hj
    have h2 := hsos_neg_lt j hj
    dsimp only [abFn]; lia
  set Mw : ℕ := denom * max 1 (block.map Prod.snd).sum
  have hw_specs := packWeightsRec_spec block 1 0 1
  have hmax1 : 1 ≤ max 1 (block.map Prod.snd).sum := le_max_left _ _
  have hmaxS : (block.map Prod.snd).sum ≤ max 1 (block.map Prod.snd).sum := le_max_right _ _
  have hden_pos : 0 < denom := by
    rw [hden]
    have : ∀ l : List (ℕ × ℕ), (∀ q ∈ l, 3 ≤ q.1) → 0 < (l.map (fun q => q.1 - 1)).prod := by
      intro l hl; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons]
        have hx := hl x List.mem_cons_self
        exact Nat.mul_pos (by lia) (ih fun q hq => hl q (List.mem_cons_of_mem x hq))
    exact this block h3
  have hw_le : ∀ j < N,
      let e := entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - j)
      e.1 ≤ Mw ∧ e.1 * e.2.1 ≤ Mw ∧ e.2.2.2.2.2 ≤ Mw ∧ e.2.2.2.2.2 * e.2.1 ≤ Mw := by
    intro j hj
    have he := hinv _ (hentry_mem (N - 1 - j) (by lia))
    have he1_le : (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - j)).1 ≤ denom :=
      Nat.le_of_dvd hden_pos (hden.symm ▸ he.2.1)
    have hpc_le : (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - j)).2.2.2.2.2 ≤ denom :=
      le_trans he.2.2.1 he1_le
    have hdeg_le : (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - j)).2.1 ≤ max 1 (block.map Prod.snd).sum :=
      le_trans he.2.2.2.1 hmaxS
    refine ⟨le_trans he1_le (Nat.le_mul_of_pos_right denom (by lia)),
            Nat.mul_le_mul he1_le hdeg_le,
            le_trans hpc_le (Nat.le_mul_of_pos_right denom (by lia)),
            Nat.mul_le_mul hpc_le hdeg_le⟩
  have hdot_m0 := dotPacked_sound N hN_pos abFn _ HALF_BIAS Mw hab_le (fun j hj => (hw_le j hj).1) hdot_lt
  have hdot_d0 := dotPacked_sound N hN_pos abFn _ HALF_BIAS Mw hab_le (fun j hj => (hw_le j hj).2.1) hdot_lt
  have hdot_mP := dotPacked_sound N hN_pos abFn _ HALF_BIAS Mw hab_le (fun j hj => (hw_le j hj).2.2.1) hdot_lt
  have hdot_dP := dotPacked_sound N hN_pos abFn _ HALF_BIAS Mw hab_le (fun j hj => (hw_le j hj).2.2.2) hdot_lt
  -- Connect `abFn (bitRev d m)` to `Int.natAbs ((sosSuperset d rawCoeff).getD m 0)`
  set entries := buildHeadMasks block
  set rawCoeff : List ℤ := entries.map fun ⟨ph, _, sgn, tU, tL, _⟩ =>
    let th := if side == 0 then tU else tL
    if th < k then sgn * ((denom : ℤ) / (ph : ℤ)) else 0
  have hraw_len : rawCoeff.length = N := by dsimp only [rawCoeff, entries, N]; rw [List.length_map, hlen_e]
  have hsos_spec := sosSuperset_spec_local d rawCoeff hraw_len
  have hab_match : ∀ m < N,
      abFn (bitRev d m) = Int.natAbs ((sosSuperset d rawCoeff).getD m 0) := by
    intro m hm
    rw [hsos_spec.2 m hm]
    dsimp only [abFn, sosFn]
    congr 1
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have hrew := sum_bitRev d (fun j' =>
      ((if ∀ b < d, (bitRev d m).testBit b = true → j'.testBit b = true then rawPosFn block denom side k j' else 0 : ℕ) : ℤ) -
      ((if ∀ b < d, (bitRev d m).testBit b = true → j'.testBit b = true then rawNegFn block denom side k j' else 0 : ℕ) : ℤ))
    rw [← hrew]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    have hm'_lt : m' < N := Finset.mem_range.mp hm'
    by_cases hsub : ∀ b < d, m.testBit b = true → m'.testBit b = true
    · have hsub' : ∀ b < d, (bitRev d m).testBit b = true → (bitRev d m').testBit b = true :=
        (bitRev_superset_iff d m m').mp hsub
      simp only [eq_true hsub, eq_true hsub', ↓reduceIte]
      have hget_raw : rawCoeff.getD m' 0 =
          let e := entries.getD m' (1, 0, 1, 0, 0, 1)
          let th := if side == 0 then e.2.2.2.1 else e.2.2.2.2.1
          if th < k then e.2.2.1 * ((denom : ℤ) / (e.1 : ℤ)) else 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hraw_len]; exact hm'_lt),
          List.getD_eq_getElem _ _ (by rw [hlen_e]; exact hm'_lt)]
        simp [rawCoeff]
      rw [hget_raw]
      have he_eq : entryAt block (1, 0, 1, 0, 0, 1) (bitRev d m') = entries.getD m' (1, 0, 1, 0, 0, 1) := by
        unfold entryAt
        rw [← buildHeadMasks_eq_from, bitRev_invol d m' hm'_lt]
      dsimp only [rawPosFn, rawNegFn]
      rw [he_eq]
      set e := entries.getD m' (1, 0, 1, 0, 0, 1)
      have hsgn := (hinv e (by
        dsimp only [e]
        rw [List.getD_eq_getElem _ _ (by rw [hlen_e]; exact hm'_lt)]
        exact List.getElem_mem _)).2.2.2.2.1
      have hdiv_cast : ((denom / e.1 : ℕ) : ℤ) = (denom : ℤ) / (e.1 : ℤ) := Int.natCast_ediv denom e.1
      set th := if side == 0 then e.2.2.2.1 else e.2.2.2.2.1
      by_cases hth : th < k
      · rcases hsgn with h1 | h1 <;> simp [hth, h1, hdiv_cast]
      · simp [hth]
    · have hsub' : ¬ (∀ b < d, (bitRev d m).testBit b = true → (bitRev d m').testBit b = true) :=
        fun h => hsub ((bitRev_superset_iff d m m').mpr h)
      simp only [eq_false hsub, eq_false hsub', ↓reduceIte, Nat.cast_zero, sub_self]
  -- Helper matching a `dotPacked` sum with `sumW`
  have hsum_bridge : ∀ (G : MaskEntry → ℕ),
      ((∑ j ∈ Finset.range N,
        abFn j * G (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))) : ℕ) : ℤ) =
      ∑ m ∈ Finset.range N,
        (Int.natAbs ((sosSuperset d rawCoeff).getD m 0) : ℤ) *
          (G (entries.getD m (1, 0, 1, 0, 0, 1)) : ℤ) := by
    intro G
    rw [Nat.cast_sum]
    have h1 := sum_bitRev d (fun j =>
      ((abFn j * G (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))) : ℕ) : ℤ))
    rw [← h1]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hbr_lt : bitRev d m < N := bitRev_lt d m
    rw [show N - 1 - (N - 1 - bitRev d m) = bitRev d m by lia, Nat.cast_mul, hab_match m hm_lt]
    have he_eq : entryAt block (1, 0, 1, 0, 0, 1) (bitRev d m) = entries.getD m (1, 0, 1, 0, 0, 1) := by
      unfold entryAt; rw [← buildHeadMasks_eq_from, bitRev_invol d m hm_lt]
    rw [he_eq]
  -- Close both `prim = false` and `prim = true`
  have heval_eq : ∀ prim : Bool,
      evalHeadProfileLt block side prim k =
        (ceilDiv ((∑ m ∈ Finset.range N,
          (Int.natAbs ((sosSuperset d rawCoeff).getD m 0) : ℤ) *
            (if prim then ((entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
             else ((entries.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ))) * OrdS18) (denom : ℤ),
         ceilDiv ((∑ m ∈ Finset.range N,
          (Int.natAbs ((sosSuperset d rawCoeff).getD m 0) : ℤ) *
            (if prim then ((entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
             else ((entries.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ)) *
            ((entries.getD m (1, 0, 1, 0, 0, 1)).2.1 : ℤ)) * OrdS18) (denom : ℤ)) := by
    intro prim
    unfold evalHeadProfileLt
    dsimp only
    rw [show (buildHeadMasks block).reverse = last :: tl from hrev]
    dsimp only
    rw [hlast_eq]
    have hsw := sumW_spec prim (denom : ℤ) (sosSuperset d rawCoeff) entries 0 0
      (by rw [hsos_spec.1, hlen_e])
    rw [hlen_e, zero_add, zero_add] at hsw
    exact hsw
  dsimp only
  rw [hab_eq, hw_specs.1, hw_specs.2.1, hw_specs.2.2.1, hw_specs.2.2.2,
    hdot_m0, hdot_d0, hdot_mP, hdot_dP, heval_eq false, heval_eq true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · rw [hsum_bridge (fun e => e.1)]
  · rw [show ((∑ j ∈ Finset.range N, abFn j * ((entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))).1 *
      (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))).2.1) : ℕ) : ℤ) =
      ∑ m ∈ Finset.range N, ↑((sosSuperset d rawCoeff).getD m 0).natAbs *
        ↑(entries.getD m (1, 0, 1, 0, 0, 1)).1 * ↑(entries.getD m (1, 0, 1, 0, 0, 1)).2.1 from by
      simpa [Nat.cast_mul, mul_assoc] using hsum_bridge (fun e => e.1 * e.2.1)]
  · rw [hsum_bridge (fun e => e.2.2.2.2.2)]
  · rw [show ((∑ j ∈ Finset.range N, abFn j * ((entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))).2.2.2.2.2 *
      (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))).2.1) : ℕ) : ℤ) =
      ∑ m ∈ Finset.range N, ↑((sosSuperset d rawCoeff).getD m 0).natAbs *
        ↑(entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 * ↑(entries.getD m (1, 0, 1, 0, 0, 1)).2.1 from by
      simpa [Nat.cast_mul, mul_assoc] using hsum_bridge (fun e => e.2.2.2.2.2 * e.2.1)]

private lemma rawPosFn_succ (block : List (ℕ × ℕ)) (denom side k j : ℕ) :
    rawPosFn block denom side (k + 1) j =
      rawPosFn block denom side k j +
        (let e := entryAt block (1, 0, 1, 0, 0, 1) j
         if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = 1 then denom / e.1 else 0) := by
  dsimp only [rawPosFn]
  set th := if side == 0 then (entryAt block (1, 0, 1, 0, 0, 1) j).2.2.2.1
            else (entryAt block (1, 0, 1, 0, 0, 1) j).2.2.2.2.1
  by_cases hlt : th < k
  · have h1 : th < k + 1 := by lia
    have h2 : th ≠ k := by lia
    simp [hlt, h1, h2]
  · by_cases heq : th = k
    · have h1 : th < k + 1 := by lia
      simp only [eq_false hlt, eq_true heq, eq_true h1, ↓reduceIte, true_and, false_and, Nat.zero_add]
    · have h1 : ¬ th < k + 1 := by lia
      simp only [eq_false hlt, eq_false heq, eq_false h1, ↓reduceIte, false_and, Nat.add_zero]

private lemma rawNegFn_succ (block : List (ℕ × ℕ)) (denom side k j : ℕ) :
    rawNegFn block denom side (k + 1) j =
      rawNegFn block denom side k j +
        (let e := entryAt block (1, 0, 1, 0, 0, 1) j
         if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = -1 then denom / e.1 else 0) := by
  dsimp only [rawNegFn]
  set th := if side == 0 then (entryAt block (1, 0, 1, 0, 0, 1) j).2.2.2.1
            else (entryAt block (1, 0, 1, 0, 0, 1) j).2.2.2.2.1
  by_cases hlt : th < k
  · have h1 : th < k + 1 := by lia
    have h2 : th ≠ k := by lia
    simp [hlt, h1, h2]
  · by_cases heq : th = k
    · have h1 : th < k + 1 := by lia
      simp only [eq_false hlt, eq_true heq, eq_true h1, ↓reduceIte, true_and, false_and, Nat.zero_add]
    · have h1 : ¬ th < k + 1 := by lia
      simp only [eq_false hlt, eq_false heq, eq_false h1, ↓reduceIte, false_and, Nat.add_zero]

private lemma packVec_eq_zero_iff_all_zero (N : ℕ) (f : ℕ → ℕ) (h0 : packVec N f = 0) :
    ∀ j < N, f j = 0 := by
  intro j hj
  by_contra hne
  have hpos : 0 < f j * (2 ^ B) ^ j := Nat.mul_pos (Nat.pos_of_ne_zero hne) (pow_pos (Nat.two_pow_pos B) j)
  have hle : f j * (2 ^ B) ^ j ≤ packVec N f :=
    Finset.single_le_sum (f := fun i => f i * (2 ^ B) ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  lia

private lemma sos_apply_of_dom (block : List (ℕ × ℕ)) (denom : ℕ)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS)
    (f : ℕ → ℕ)
    (hf : ∀ j < 2 ^ block.length, f j ≤ denom / (entryAt block (1, 0, 1, 0, 0, 1) j).1) :
    (if packVec (2 ^ block.length) f == 0 then 0
     else sosWithMasks (mkHiMasks block.length) (packVec (2 ^ block.length) f)) =
      packVec (2 ^ block.length) (sosFn block.length f) := by
  set d := block.length
  set N := 2 ^ d
  obtain ⟨hlen_e, _, _, hsum_den⟩ := buildHeadMasks_invariants block h3
  have hsum_all :
      (∑ j ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j).1) =
        (block.map Prod.fst).prod := by
    rw [← hsum_den, hden]
    have h1 : (∑ j ∈ Finset.range N,
        (block.map (fun q => q.1 - 1)).prod / (entryAt block (1, 0, 1, 0, 0, 1) j).1) =
      (∑ m ∈ Finset.range N,
        (block.map (fun q => q.1 - 1)).prod / ((buildHeadMasks block).getD m (1, 0, 1, 0, 0, 1)).1) := by
      simpa [entryAt, buildHeadMasks_eq_from] using sum_bitRev d
        (fun m => (block.map (fun q => q.1 - 1)).prod / ((buildHeadMasks block).getD m (1, 0, 1, 0, 0, 1)).1)
    rw [h1]
    have hlist : ∀ (l : List MaskEntry) (g : MaskEntry → ℕ),
        (l.map g).sum = ∑ m ∈ Finset.range l.length, g (l.getD m (1, 0, 1, 0, 0, 1)) := by
      intro l g
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
        rw [add_comm, ih]; rfl
    rw [hlist (buildHeadMasks block) _, hlen_e]
  have hlt : ∀ m < N, sosFn d f m < 2 ^ B := fun m _ => by
    calc sosFn d f m ≤ ∑ j' ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j').1 := by
          refine Finset.sum_le_sum fun j' hj' => ?_
          split_ifs
          · exact hf j' (Finset.mem_range.mp hj')
          · exact Nat.zero_le _
      _ = (block.map Prod.fst).prod := hsum_all
      _ < HALF_BIAS := hprod_lt
      _ < 2 ^ B := halfBias_lt_two_pow_B
  by_cases h0 : (packVec N f == 0) = true
  · simp only [h0, ↓reduceIte]
    have hf0 := packVec_eq_zero_iff_all_zero N f (beq_iff_eq.mp h0)
    symm
    rw [show (0 : ℕ) = packVec N (fun _ => 0) by simp [packVec, packW]]
    refine packW_congr fun m _ => ?_
    dsimp only [sosFn]
    refine Finset.sum_eq_zero fun j' hj' => ?_
    split_ifs
    · exact hf0 j' (Finset.mem_range.mp hj')
    · rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact sosWithMasks_sound d f hlt

private lemma sos_step_add_pos (block : List (ℕ × ℕ)) (denom side k : ℕ)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS) :
    let d := block.length
    let N := 2 ^ d
    let vP := packVec N (fun j =>
      let e := entryAt block (1, 0, 1, 0, 0, 1) j
      if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = 1 then denom / e.1 else 0)
    (if vP == 0 then packVec N (sosFn d (rawPosFn block denom side k))
     else packVec N (sosFn d (rawPosFn block denom side k)) + sosWithMasks (mkHiMasks d) vP) =
      packVec N (sosFn d (rawPosFn block denom side (k + 1))) := by
  dsimp only
  set d := block.length
  set N := 2 ^ d
  set fP : ℕ → ℕ := fun j =>
    let e := entryAt block (1, 0, 1, 0, 0, 1) j
    if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = 1 then denom / e.1 else 0
  have hsos := sos_apply_of_dom block denom h3 hden hprod_lt fP
    (fun j _ => by dsimp only [fP]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _)
  have hsum :
      packVec N (sosFn d (rawPosFn block denom side k)) + packVec N (sosFn d fP) =
        packVec N (sosFn d (rawPosFn block denom side (k + 1))) := by
    rw [packW_add]
    refine packW_congr fun m _ => ?_
    dsimp only [sosFn]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hsub : ∀ b < d, m.testBit b = true → j'.testBit b = true
    · simp only [eq_true hsub, ↓reduceIte]
      exact (rawPosFn_succ block denom side k j').symm
    · simp only [eq_false hsub, ↓reduceIte, Nat.add_zero]
  change (if (packVec N fP == 0) = true then 0 else sosWithMasks (mkHiMasks d) (packVec N fP)) =
    packVec N (sosFn d fP) at hsos
  by_cases hz : (packVec N fP == 0) = true
  · simp only [hz, ↓reduceIte] at hsos ⊢
    rw [← hsum, ← hsos, Nat.add_zero]
  · simp only [eq_false hz, ↓reduceIte] at hsos ⊢
    rw [← hsum, ← hsos]

private lemma sos_step_add_neg (block : List (ℕ × ℕ)) (denom side k : ℕ)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS) :
    let d := block.length
    let N := 2 ^ d
    let vN := packVec N (fun j =>
      let e := entryAt block (1, 0, 1, 0, 0, 1) j
      if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = -1 then denom / e.1 else 0)
    (if vN == 0 then packVec N (sosFn d (rawNegFn block denom side k))
     else packVec N (sosFn d (rawNegFn block denom side k)) + sosWithMasks (mkHiMasks d) vN) =
      packVec N (sosFn d (rawNegFn block denom side (k + 1))) := by
  dsimp only
  set d := block.length
  set N := 2 ^ d
  set fN : ℕ → ℕ := fun j =>
    let e := entryAt block (1, 0, 1, 0, 0, 1) j
    if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = -1 then denom / e.1 else 0
  have hsos := sos_apply_of_dom block denom h3 hden hprod_lt fN
    (fun j _ => by dsimp only [fN]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _)
  have hsum :
      packVec N (sosFn d (rawNegFn block denom side k)) + packVec N (sosFn d fN) =
        packVec N (sosFn d (rawNegFn block denom side (k + 1))) := by
    rw [packW_add]
    refine packW_congr fun m _ => ?_
    dsimp only [sosFn]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hsub : ∀ b < d, m.testBit b = true → j'.testBit b = true
    · simp only [eq_true hsub, ↓reduceIte]
      exact (rawNegFn_succ block denom side k j').symm
    · simp only [eq_false hsub, ↓reduceIte, Nat.add_zero]
  change (if (packVec N fN == 0) = true then 0 else sosWithMasks (mkHiMasks d) (packVec N fN)) =
    packVec N (sosFn d fN) at hsos
  by_cases hz : (packVec N fN == 0) = true
  · simp only [hz, ↓reduceIte] at hsos ⊢
    rw [← hsum, ← hsos, Nat.add_zero]
  · simp only [eq_false hz, ↓reduceIte] at hsos ⊢
    rw [← hsum, ← hsos]

private lemma sweepSlice_sound
    (block : List (ℕ × ℕ)) (denom side kLo kHi : ℕ) (prof0 profP : List (ℤ × ℤ))
    (masks : List (ℕ × ℕ)) (allMask biasVec signMask : ℕ) (ws : W4)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS)
    (hdot_lt : 2 ^ block.length * HALF_BIAS * (denom * max 1 (block.map Prod.snd).sum) < 2 ^ B)
    (hws : ws = packWeightsRec block (2 ^ block.length * B) 1 0 1)
    (hmasks : masks = mkHiMasks block.length)
    (hallMask : allMask = (1 <<< (2 ^ block.length * B)) - 1)
    (hbiasVec : biasVec = repLane (2 ^ block.length) HALF_BIAS)
    (hsignMask : signMask = repLane (2 ^ block.length) (1 <<< SIGN_BIT)) :
    ∀ (p0 pP : List (ℤ × ℤ)) (k : ℕ) (bs : List BucketNode) (m0 d0 mP dP : ℤ),
      p0.length = pP.length →
      kLo ≤ k →
      k + p0.length = kHi + 1 →
      (∀ j < p0.length, p0.getD j (0, 0) = prof0.getD (k + j) (0, 0) ∧
                        pP.getD j (0, 0) = profP.getD (k + j) (0, 0)) →
      bs.Pairwise (fun a b => a.t < b.t) →
      (∀ b ∈ bs, k ≤ b.t ∧ b.t ≤ kHi) →
      (∀ t, k ≤ t → t ≤ kHi →
        buckPosAt bs t = packVec (2 ^ block.length) (fun j =>
          let e := entryAt block (1, 0, 1, 0, 0, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
        buckNegAt bs t = packVec (2 ^ block.length) (fun j =>
          let e := entryAt block (1, 0, 1, 0, 0, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = -1 then denom / e.1 else 0)) →
      (m0, d0) = evalHeadProfileLt block side false k →
      (mP, dP) = evalHeadProfileLt block side true k →
      sweepSlice denom (2 ^ block.length) masks allMask biasVec signMask ws
        k (packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k)))
          (packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k)))
          m0 d0 mP dP bs p0 pP = true →
      ∀ j < p0.length,
        prof0.getD (k + j) (0, 0) = evalHeadProfileAt block side false (k + j) ∧
        profP.getD (k + j) (0, 0) = evalHeadProfileAt block side true (k + j) := by
  intro p0
  induction p0 with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj; simp at hj
  | cons q0 r0 ih =>
    intro pP k bs m0 d0 mP dP hlen hklo hkend hslice hsort hbr hbat hm0 hmP hsw
    cases pP with
    | nil => simp at hlen
    | cons qP rP =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hq_eq := hslice 0 (by simp)
      have hq0_eq : q0 = prof0.getD k (0, 0) := by simpa using hq_eq.1
      have hqP_eq : qP = profP.getD k (0, 0) := by simpa using hq_eq.2
      have hslice_tl : ∀ j < r0.length,
          r0.getD j (0, 0) = prof0.getD (k + 1 + j) (0, 0) ∧
          rP.getD j (0, 0) = profP.getD (k + 1 + j) (0, 0) := fun j hj => by
        have := hslice (j + 1) (by simp only [List.length_cons]; lia)
        simpa [show k + (j + 1) = k + 1 + j by lia] using this
      have hk_le_hi : k ≤ kHi := by simp only [List.length_cons] at hkend; lia
      have hkend_next : k + 1 + r0.length = kHi + 1 := by simp only [List.length_cons] at hkend; lia
      have hno_buck :
          buckPosAt bs k = 0 → buckNegAt bs k = 0 →
          (((m0 == q0.1) && (d0 == q0.2) && (mP == qP.1) && (dP == qP.2) &&
            sweepSlice denom (2 ^ block.length) masks allMask biasVec signMask ws (k + 1)
              (packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k)))
              (packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k)))
              m0 d0 mP dP bs r0 rP) = true) →
          (∀ b ∈ bs, k + 1 ≤ b.t ∧ b.t ≤ kHi) →
          ∀ j < (q0 :: r0).length,
            prof0.getD (k + j) (0, 0) = evalHeadProfileAt block side false (k + j) ∧
            profP.getD (k + j) (0, 0) = evalHeadProfileAt block side true (k + j) := by
        intro hbp0 hbn0 hcond hbr_next
        have hpos_zero := packVec_eq_zero_iff_all_zero (2 ^ block.length) _ ((hbat k le_rfl hk_le_hi).1.symm.trans hbp0)
        have hneg_zero := packVec_eq_zero_iff_all_zero (2 ^ block.length) _ ((hbat k le_rfl hk_le_hi).2.symm.trans hbn0)
        have hrawP_eq : packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side (k + 1))) =
            packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k)) := by
          refine packW_congr fun m _ => Finset.sum_congr rfl fun j' hj' => ?_
          rw [rawPosFn_succ, hpos_zero j' (Finset.mem_range.mp hj'), Nat.add_zero]
        have hrawN_eq : packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side (k + 1))) =
            packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k)) := by
          refine packW_congr fun m _ => Finset.sum_congr rfl fun j' hj' => ?_
          rw [rawNegFn_succ, hneg_zero j' (Finset.mem_range.mp hj'), Nat.add_zero]
        have hstep_k := swarStep_eq_evalHeadProfileLt block denom side k h3 hden hprod_lt hdot_lt
        have hstep_k1 := swarStep_eq_evalHeadProfileLt block denom side (k + 1) h3 hden hprod_lt hdot_lt
        have hev0_eq : evalHeadProfileLt block side false (k + 1) = evalHeadProfileLt block side false k := by
          rw [← hstep_k.1, ← hstep_k1.1, hrawP_eq, hrawN_eq]
        have hevP_eq : evalHeadProfileLt block side true (k + 1) = evalHeadProfileLt block side true k := by
          rw [← hstep_k.2, ← hstep_k1.2, hrawP_eq, hrawN_eq]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hm0q, hd0q⟩, hmPq⟩, hdPq⟩, hsw_next⟩
        rw [← hrawP_eq, ← hrawN_eq] at hsw_next
        have hrec := ih rP (k + 1) bs m0 d0 mP dP hlen (by lia) hkend_next
          hslice_tl hsort hbr_next (fun t ht1 ht2 => hbat t (by lia) ht2)
          (hm0.trans hev0_eq.symm) (hmP.trans hevP_eq.symm) hsw_next
        intro j hj
        cases j with
        | zero =>
          rw [Nat.add_zero, ← hq0_eq, ← hqP_eq, ← evalHeadProfileLt_succ, ← evalHeadProfileLt_succ,
            hev0_eq, hevP_eq, ← hm0, ← hmP]
          exact ⟨Prod.ext hm0q.symm hd0q.symm, Prod.ext hmPq.symm hdPq.symm⟩
        | succ j' =>
          have hj' : j' < r0.length := by simp only [List.length_cons] at hj; lia
          simpa [show k + (j' + 1) = k + 1 + j' by lia] using hrec j' hj'
      cases hbs : bs with
      | nil =>
        simp only [hbs, sweepSlice] at hsw
        exact hno_buck (by simp [hbs, buckPosAt]) (by simp [hbs, buckNegAt]) (hbs ▸ hsw) (by simp [hbs])
      | cons b bs1 =>
        simp only [hbs, sweepSlice] at hsw
        by_cases hbt : (b.t == k) = true
        · simp only [hbt, ↓reduceIte] at hsw
          have hbt_eq : b.t = k := beq_iff_eq.mp hbt
          have hbp_eq : b.pos = buckPosAt (b :: bs1) k := by simp [buckPosAt, hbt]
          have hbn_eq : b.neg = buckNegAt (b :: bs1) k := by simp [buckNegAt, hbt]
          have hbatk := hbat k le_rfl hk_le_hi
          rw [hbs] at hbatk
          have hnp_let :
              (if b.pos == 0 then packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k))
               else packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k)) + sosWithMasks masks b.pos) =
              packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side (k + 1))) := by
            rw [hbp_eq, hbatk.1, hmasks]
            exact sos_step_add_pos block denom side k h3 hden hprod_lt
          have hnn_let :
              (if b.neg == 0 then packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k))
               else packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k)) + sosWithMasks masks b.neg) =
              packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side (k + 1))) := by
            rw [hbn_eq, hbatk.2, hmasks]
            exact sos_step_add_neg block denom side k h3 hden hprod_lt
          rw [hnp_let, hnn_let] at hsw
          simp only [Bool.and_eq_true, beq_iff_eq] at hsw
          rcases hsw with ⟨⟨⟨⟨hnm0, hnd0⟩, hnmP⟩, hndP⟩, hsw_next⟩
          have hstep_k1 := swarStep_eq_evalHeadProfileLt block denom side (k + 1) h3 hden hprod_lt hdot_lt
          dsimp only at hstep_k1
          rw [← hws, ← hallMask, ← hbiasVec, ← hsignMask] at hstep_k1
          have hsort1 := (List.pairwise_cons.mp (hbs ▸ hsort))
          have hbr1 : ∀ c ∈ bs1, k + 1 ≤ c.t ∧ c.t ≤ kHi := fun c hc =>
            ⟨by have := hsort1.1 c hc; lia, (hbr c (hbs ▸ List.mem_cons_of_mem b hc)).2⟩
          have hbat1 : ∀ t, k + 1 ≤ t → t ≤ kHi →
              buckPosAt bs1 t = packVec (2 ^ block.length) (fun j =>
                let e := entryAt block (1, 0, 1, 0, 0, 1) j
                if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
              buckNegAt bs1 t = packVec (2 ^ block.length) (fun j =>
                let e := entryAt block (1, 0, 1, 0, 0, 1) j
                if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = -1 then denom / e.1 else 0) := by
            intro t ht1 ht2
            have hne : (b.t == t) = false := beq_false_of_ne (by lia)
            have hb' := hbat t (by lia) ht2
            simpa [hbs, buckPosAt, buckNegAt, List.find?_cons, hne] using hb'
          have hrec := ih rP (k + 1) bs1 _ _ _ _ hlen (by lia) hkend_next
            hslice_tl hsort1.2 hbr1 hbat1 hstep_k1.1 hstep_k1.2 hsw_next
          intro j hj
          cases j with
          | zero =>
            rw [Nat.add_zero, ← hq0_eq, ← hqP_eq, ← evalHeadProfileLt_succ, ← evalHeadProfileLt_succ,
              ← hstep_k1.1, ← hstep_k1.2]
            exact ⟨Prod.ext hnm0.symm hnd0.symm, Prod.ext hnmP.symm hndP.symm⟩
          | succ j' =>
            have hj' : j' < r0.length := by simp only [List.length_cons] at hj; lia
            simpa [show k + (j' + 1) = k + 1 + j' by lia] using hrec j' hj'
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte] at hsw
          have hbt_gt : k < b.t := by
            have hge := (hbr b (hbs ▸ List.mem_cons_self)).1
            have hne : b.t ≠ k := fun h => hbt (beq_iff_eq.mpr h)
            lia
          have hbr_next : ∀ c ∈ b :: bs1, k + 1 ≤ c.t ∧ c.t ≤ kHi := fun c hc => by
            have hrc := hbr c (hbs ▸ hc)
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨by lia, hrc.2⟩
            · have := (List.pairwise_cons.mp (hbs ▸ hsort)).1 c hc'
              exact ⟨by lia, hrc.2⟩
          exact hno_buck (hbs ▸ buckPosAt_cons_of_lt (hbs ▸ hsort) hbt_gt)
            (hbs ▸ buckNegAt_cons_of_lt (hbs ▸ hsort) hbt_gt) (hbs ▸ hsw) (hbs ▸ hbr_next)

private lemma checkSlice_sound
    (block : List (ℕ × ℕ)) (denom side kLo kHi : ℕ) (prof0 profP : List (ℤ × ℤ))
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS)
    (hdot_lt : 2 ^ block.length * HALF_BIAS * (denom * max 1 (block.map Prod.snd).sum) < 2 ^ B)
    (hlo_le : kLo ≤ kHi) (hhi0 : kHi < prof0.length) (hhiP : kHi < profP.length)
    (hchk : checkSlice block denom side kLo kHi prof0 profP = true) :
    ∀ k, kLo ≤ k → k ≤ kHi →
      prof0.getD k (0, 0) = evalHeadProfileAt block side false k ∧
      profP.getD k (0, 0) = evalHeadProfileAt block side true k := by
  set d := block.length
  set N := 2 ^ d
  obtain ⟨ws, hws⟩ : ∃ x, x = packWeightsRec block (N * B) 1 0 1 := ⟨_, rfl⟩
  obtain ⟨masks, hmasks⟩ : ∃ x, x = mkHiMasks d := ⟨_, rfl⟩
  obtain ⟨allMask, hallMask⟩ : ∃ x, x = (1 <<< (N * B)) - 1 := ⟨_, rfl⟩
  obtain ⟨biasVec, hbiasVec⟩ : ∃ x, x = repLane N HALF_BIAS := ⟨_, rfl⟩
  obtain ⟨signMask, hsignMask⟩ : ∃ x, x = repLane N (1 <<< SIGN_BIT) := ⟨_, rfl⟩
  obtain ⟨bucksAll, hbucksAll⟩ : ∃ x, x = buildBucketsRange side denom kLo kHi block (N * B) 1 true 0 0 := ⟨_, rfl⟩
  have hrawLt := buildRawLt_spec side denom kLo block 1 true 0 0
  have hbucks := buildBucketsRange_spec side denom kLo kHi block 1 true 0 0
  unfold checkSlice at hchk
  dsimp only at hchk
  rw [show (1 <<< block.length) = N from one_shiftLeft_eq_pow block.length,
    ← hws, ← hmasks, ← hallMask, ← hbiasVec, ← hsignMask, ← hbucksAll] at hchk
  have hcurP0 :
      (if (buildRawLt side denom kLo block (N * B) 1 true 0 0).pos == 0 then 0
       else sosWithMasks masks (buildRawLt side denom kLo block (N * B) 1 true 0 0).pos) =
      packVec N (sosFn d (rawPosFn block denom side kLo)) := by
    rw [hrawLt.1, hmasks]
    exact sos_apply_of_dom block denom h3 hden hprod_lt (rawPosFn block denom side kLo)
      (fun j _ => by dsimp only [rawPosFn]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _)
  have hcurN0 :
      (if (buildRawLt side denom kLo block (N * B) 1 true 0 0).neg == 0 then 0
       else sosWithMasks masks (buildRawLt side denom kLo block (N * B) 1 true 0 0).neg) =
      packVec N (sosFn d (rawNegFn block denom side kLo)) := by
    rw [hrawLt.2, hmasks]
    exact sos_apply_of_dom block denom h3 hden hprod_lt (rawNegFn block denom side kLo)
      (fun j _ => by dsimp only [rawNegFn]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _)
  rw [hcurP0, hcurN0] at hchk
  have hstep0 := swarStep_eq_evalHeadProfileLt block denom side kLo h3 hden hprod_lt hdot_lt
  dsimp only at hstep0 hbucks
  rw [← hws, ← hallMask, ← hbiasVec, ← hsignMask] at hstep0
  rw [← hbucksAll] at hbucks
  set p0Slice := (prof0.drop kLo).take (kHi - kLo + 1)
  set pPSlice := (profP.drop kLo).take (kHi - kLo + 1)
  have hp0_len : p0Slice.length = kHi - kLo + 1 := by
    simp only [p0Slice, List.length_take, List.length_drop]; lia
  have hpP_len : pPSlice.length = kHi - kLo + 1 := by
    simp only [pPSlice, List.length_take, List.length_drop]; lia
  have hslice_get : ∀ j < p0Slice.length,
      p0Slice.getD j (0, 0) = prof0.getD (kLo + j) (0, 0) ∧
      pPSlice.getD j (0, 0) = profP.getD (kLo + j) (0, 0) := fun j hj => by
    have hj0 : kLo + j < prof0.length := by lia
    have hjP : j < pPSlice.length := by lia
    have hjP0 : kLo + j < profP.length := by lia
    constructor
    · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj0]
      simp [p0Slice]
    · rw [List.getD_eq_getElem _ _ hjP, List.getD_eq_getElem _ _ hjP0]
      simp [pPSlice]
  have hall := sweepSlice_sound block denom side kLo kHi prof0 profP masks allMask biasVec signMask ws
    h3 hden hprod_lt hdot_lt hws hmasks hallMask hbiasVec hsignMask
    p0Slice pPSlice kLo bucksAll _ _ _ _
    (hp0_len.trans hpP_len.symm) le_rfl (by rw [hp0_len]; lia) hslice_get hbucks.1 hbucks.2.1 hbucks.2.2
    hstep0.1 hstep0.2 hchk
  intro k hk1 hk2
  have hj : k - kLo < p0Slice.length := by lia
  simpa [show kLo + (k - kLo) = k by lia] using hall (k - kLo) hj

private lemma evalHeadProfileAt_saturate (block : List (ℕ × ℕ)) (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (side : ℕ) (prim : Bool) (kMax k : ℕ)
    (hmax : (if side == 0 then (maxThreshUB block).1 else (maxThreshUB block).2) ≤ kMax)
    (hk : kMax ≤ k) :
    evalHeadProfileAt block side prim kMax = evalHeadProfileAt block side prim k := by
  unfold evalHeadProfileAt
  dsimp only
  have hinv := (buildHeadMasks_invariants block h3).2.2.1
  congr 2
  refine List.map_congr_left fun e he => ?_
  obtain ⟨_, _, _, _, _, htU, htL⟩ := hinv e he
  rcases e with ⟨ph, deg, sgn, tU, tL, pc⟩
  have hth_le : (if side == 0 then tU else tL) ≤ kMax := by
    split_ifs at hmax ⊢ <;> lia
  have hth_le' : (if side == 0 then tU else tL) ≤ k := le_trans hth_le hk
  simp only [hth_le, hth_le', ↓reduceIte]

private lemma getLastD_eq_getD_sub_one {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLastD d = l.getD (l.length - 1) d := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons b ys =>
      have h1 : (a :: b :: ys).getLastD d = (b :: ys).getLastD d := rfl
      rw [h1, ih (List.cons_ne_nil b ys)]
      simp

private lemma div_ordS18_eq_mul_zpow (x : ℝ) :
    x / (OrdS18 : ℝ) = x * (10 : ℝ) ^ (-18 : ℤ) := by
  have h18 : (OrdS18 : ℝ) = (10 : ℝ) ^ (18 : ℕ) := by
    unfold OrdS18; norm_num
  rw [div_eq_mul_inv, h18, zpow_neg]; norm_cast

private lemma headProfValid_of_exact_cover
    (stepInv foldPrime : ℕ) (prim : Bool) (prof0 prof1 : List (ℤ × ℤ))
    (h0_len : 0 < prof0.length) (h1_len : 0 < prof1.length)
    (hmax0 : (maxThreshUB (ordFoldBlock stepInv foldPrime).2).1 ≤ prof0.length - 1)
    (hmax1 : (maxThreshUB (ordFoldBlock stepInv foldPrime).2).2 ≤ prof1.length - 1)
    (hcov0 : ∀ k, 0 ≤ k → k ≤ prof0.length - 1 →
      prof0.getD k (0, 0) = evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 0 prim k)
    (hcov1 : ∀ k, 0 ≤ k → k ≤ prof1.length - 1 →
      prof1.getD k (0, 0) = evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 1 prim k) :
    ∀ cap, HeadProfValid stepInv foldPrime prim cap prof0 prof1 := by
  have hprops := ordFoldBlock_props stepInv foldPrime
  have h3 : ∀ q ∈ (ordFoldBlock stepInv foldPrime).2, 3 ≤ q.1 := fun q hq => (hprops.1 q hq).2
  have hnod : ((ordFoldBlock stepInv foldPrime).2.map Prod.fst).Nodup := hprops.2.1
  have h0_ne : prof0 ≠ [] := List.ne_nil_of_length_pos h0_len
  have h1_ne : prof1 ≠ [] := List.ne_nil_of_length_pos h1_len
  intro cap
  refine ⟨h0_ne, h1_ne, ?_, ?_⟩
  · intro k _
    have hpr : (if k < prof0.length then prof0.getD k (0, 0) else prof0.getLastD (0, 0)) =
        evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 0 prim k := by
      split_ifs with hk
      · exact hcov0 k (Nat.zero_le k) (by lia)
      · rw [getLastD_eq_getD_sub_one prof0 (0, 0) h0_ne,
          hcov0 (prof0.length - 1) (Nat.zero_le _) le_rfl]
        exact evalHeadProfileAt_saturate _ h3 0 prim (prof0.length - 1) k (by simpa using hmax0) (by lia)
    dsimp only
    rw [hpr]
    have hs := evalHeadProfileAt_sound (ordFoldBlock stepInv foldPrime).2 hnod h3 false prim k
    simpa [div_ordS18_eq_mul_zpow] using hs
  · intro k _
    have hpr : (if k < prof1.length then prof1.getD k (0, 0) else prof1.getLastD (0, 0)) =
        evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 1 prim k := by
      split_ifs with hk
      · exact hcov1 k (Nat.zero_le k) (by lia)
      · rw [getLastD_eq_getD_sub_one prof1 (0, 0) h1_ne,
          hcov1 (prof1.length - 1) (Nat.zero_le _) le_rfl]
        exact evalHeadProfileAt_saturate _ h3 1 prim (prof1.length - 1) k (by simpa using hmax1) (by lia)
    dsimp only
    rw [hpr]
    have hs := evalHeadProfileAt_sound (ordFoldBlock stepInv foldPrime).2 hnod h3 true prim k
    simpa [div_ordS18_eq_mul_zpow] using hs

private lemma cover_union {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ k, a ≤ k → k ≤ b → P k)
    (h2 : ∀ k, b + 1 ≤ k → k ≤ c → P k) :
    ∀ k, a ≤ k → k ≤ c → P k := by
  intro k ha hc
  by_cases hkb : k ≤ b
  · exact h1 k ha hkb
  · exact h2 k (by lia) hc

end EvalEquivalence

section ConcreteAssembly

private lemma h3_8_19 : ∀ q ∈ blk_8_19, 3 ≤ q.1 := by decide
private lemma hden_8_19 : denom19 = (blk_8_19.map (fun q => q.1 - 1)).prod := by decide
private lemma hprod_8_19 : (blk_8_19.map Prod.fst).prod < HALF_BIAS := by decide
private lemma hdot_8_19 : 2 ^ blk_8_19.length * HALF_BIAS * (denom19 * max 1 (blk_8_19.map Prod.snd).sum) < 2 ^ B := by decide

private lemma h3_8_47 : ∀ q ∈ blk_8_47, 3 ≤ q.1 := by decide
private lemma hden_8_47 : denom47 = (blk_8_47.map (fun q => q.1 - 1)).prod := by decide
private lemma hprod_8_47 : (blk_8_47.map Prod.fst).prod < HALF_BIAS := by decide
private lemma hdot_8_47 : 2 ^ blk_8_47.length * HALF_BIAS * (denom47 * max 1 (blk_8_47.map Prod.snd).sum) < 2 ^ B := by decide

private lemma h3_16_47 : ∀ q ∈ blk_16_47, 3 ≤ q.1 := by decide
private lemma hden_16_47 : denom47 = (blk_16_47.map (fun q => q.1 - 1)).prod := by decide
private lemma hprod_16_47 : (blk_16_47.map Prod.fst).prod < HALF_BIAS := by decide
private lemma hdot_16_47 : 2 ^ blk_16_47.length * HALF_BIAS * (denom47 * max 1 (blk_16_47.map Prod.snd).sum) < 2 ^ B := by decide

private theorem cov_8_19_s0 :
    ∀ k, 0 ≤ k → k ≤ 145 →
      (headProf18 8 19 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_19 0 false k ∧
      (headProf18 8 19 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_19 0 true k :=
  checkSlice_sound blk_8_19 denom19 0 0 145 _ _ h3_8_19 hden_8_19 hprod_8_19 hdot_8_19
    (by decide) (by rw [hp18_8_19_s0_len.1]; decide) (by rw [hp18_8_19_s0_len.2]; decide)
    slice_8_19_s0_0_145

private theorem cov_8_19_s1 :
    ∀ k, 0 ≤ k → k ≤ 144 →
      (headProf18 8 19 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_19 1 false k ∧
      (headProf18 8 19 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_19 1 true k :=
  checkSlice_sound blk_8_19 denom19 1 0 144 _ _ h3_8_19 hden_8_19 hprod_8_19 hdot_8_19
    (by decide) (by rw [hp18_8_19_s1_len.1]; decide) (by rw [hp18_8_19_s1_len.2]; decide)
    slice_8_19_s1_0_144

private theorem cov_8_47_s0 :
    ∀ k, 0 ≤ k → k ≤ 346 →
      (headProf18 8 47 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_47 0 false k ∧
      (headProf18 8 47 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_47 0 true k := by
  have mk : ∀ {lo hi : ℕ}, lo ≤ hi → hi < 347 →
      checkSlice blk_8_47 denom47 0 lo hi (headProf18 8 47 false).2.1 (headProf18 8 47 true).2.1 = true →
      ∀ k, lo ≤ k → k ≤ hi →
        (headProf18 8 47 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_47 0 false k ∧
        (headProf18 8 47 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_47 0 true k :=
    fun h1 h2 hc => checkSlice_sound blk_8_47 denom47 0 _ _ _ _ h3_8_47 hden_8_47 hprod_8_47 hdot_8_47
      h1 (by rw [hp18_8_47_s0_len.1]; exact h2) (by rw [hp18_8_47_s0_len.2]; exact h2) hc
  have c := mk (by decide) (by decide) slice_8_47_s0_0_86
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_87_110)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_111_134)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_135_158)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_159_170)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_171_182)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_183_194)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_195_206)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_207_230)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_231_254)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_255_278)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_279_302)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_303_345)
  exact cover_union c (mk (by decide) (by decide) slice_8_47_s0_346_346)

private theorem cov_8_47_s1 :
    ∀ k, 0 ≤ k → k ≤ 347 →
      (headProf18 8 47 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_47 1 false k ∧
      (headProf18 8 47 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_47 1 true k := by
  have mk : ∀ {lo hi : ℕ}, lo ≤ hi → hi < 348 →
      checkSlice blk_8_47 denom47 1 lo hi (headProf18 8 47 false).2.2 (headProf18 8 47 true).2.2 = true →
      ∀ k, lo ≤ k → k ≤ hi →
        (headProf18 8 47 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_47 1 false k ∧
        (headProf18 8 47 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_47 1 true k :=
    fun h1 h2 hc => checkSlice_sound blk_8_47 denom47 1 _ _ _ _ h3_8_47 hden_8_47 hprod_8_47 hdot_8_47
      h1 (by rw [hp18_8_47_s1_len.1]; exact h2) (by rw [hp18_8_47_s1_len.2]; exact h2) hc
  have c := mk (by decide) (by decide) slice_8_47_s1_0_57
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_58_84)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_85_108)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_109_132)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_133_156)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_157_180)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_181_204)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_205_228)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_229_252)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_253_276)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_277_300)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_301_346)
  exact cover_union c (mk (by decide) (by decide) slice_8_47_s1_347_347)

private theorem cov_16_47_s0 :
    ∀ k, 0 ≤ k → k ≤ 687 →
      (headProf18 16 47 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_16_47 0 false k ∧
      (headProf18 16 47 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_16_47 0 true k := by
  have mk : ∀ {lo hi : ℕ}, lo ≤ hi → hi < 688 →
      checkSlice blk_16_47 denom47 0 lo hi (headProf18 16 47 false).2.1 (headProf18 16 47 true).2.1 = true →
      ∀ k, lo ≤ k → k ≤ hi →
        (headProf18 16 47 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_16_47 0 false k ∧
        (headProf18 16 47 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_16_47 0 true k :=
    fun h1 h2 hc => checkSlice_sound blk_16_47 denom47 0 _ _ _ _ h3_16_47 hden_16_47 hprod_16_47 hdot_16_47
      h1 (by rw [hp18_16_47_s0_len.1]; exact h2) (by rw [hp18_16_47_s0_len.2]; exact h2) hc
  have c := mk (by decide) (by decide) slice_16_47_s0_0_163
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_164_192)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_193_216)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_217_240)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_241_264)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_265_288)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_289_312)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_313_336)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_337_360)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_361_384)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_385_408)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_409_432)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_433_456)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_457_480)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_481_504)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_505_528)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_529_552)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_553_576)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_577_603)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_604_654)
  exact cover_union c (mk (by decide) (by decide) slice_16_47_s0_655_687)

private theorem cov_16_47_s1 :
    ∀ k, 0 ≤ k → k ≤ 689 →
      (headProf18 16 47 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_16_47 1 false k ∧
      (headProf18 16 47 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_16_47 1 true k := by
  have mk : ∀ {lo hi : ℕ}, lo ≤ hi → hi < 690 →
      checkSlice blk_16_47 denom47 1 lo hi (headProf18 16 47 false).2.2 (headProf18 16 47 true).2.2 = true →
      ∀ k, lo ≤ k → k ≤ hi →
        (headProf18 16 47 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_16_47 1 false k ∧
        (headProf18 16 47 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_16_47 1 true k :=
    fun h1 h2 hc => checkSlice_sound blk_16_47 denom47 1 _ _ _ _ h3_16_47 hden_16_47 hprod_16_47 hdot_16_47
      h1 (by rw [hp18_16_47_s1_len.1]; exact h2) (by rw [hp18_16_47_s1_len.2]; exact h2) hc
  have c := mk (by decide) (by decide) slice_16_47_s1_0_110
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_111_157)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_158_184)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_185_208)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_209_232)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_233_256)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_257_280)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_281_304)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_305_328)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_329_352)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_353_376)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_377_400)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_401_424)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_425_448)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_449_472)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_473_496)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_497_520)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_521_544)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_545_568)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_569_593)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_594_625)
  exact cover_union c (mk (by decide) (by decide) slice_16_47_s1_626_689)

/-- All 6 folded head-profile tables in `PrimeBins18Data.headProf18` satisfy `HeadProfValid`
    for every capacity `cap : ℕ`, certified via pure-kernel GMP-SWAR arithmetic. -/
theorem foldedHeadProf18_valid :
    (∀ cap, HeadProfValid 16 47 false cap (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2) ∧
    (∀ cap, HeadProfValid 16 47 true cap (headProf18 16 47 true).2.1 (headProf18 16 47 true).2.2) ∧
    (∀ cap, HeadProfValid 8 47 false cap (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2) ∧
    (∀ cap, HeadProfValid 8 47 true cap (headProf18 8 47 true).2.1 (headProf18 8 47 true).2.2) ∧
    (∀ cap, HeadProfValid 8 19 false cap (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2) ∧
    (∀ cap, HeadProfValid 8 19 true cap (headProf18 8 19 true).2.1 (headProf18 8 19 true).2.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact headProfValid_of_exact_cover 16 47 false _ _
      (by rw [hp18_16_47_s0_len.1]; decide) (by rw [hp18_16_47_s1_len.1]; decide)
      (by rw [hp18_16_47_s0_len.1]; change (maxThreshUB blk_16_47).1 ≤ _; rw [maxThreshUB_16_47])
      (by rw [hp18_16_47_s1_len.1]; change (maxThreshUB blk_16_47).2 ≤ _; rw [maxThreshUB_16_47])
      (fun k h0 hk => (cov_16_47_s0 k h0 (by rw [hp18_16_47_s0_len.1] at hk; exact hk)).1)
      (fun k h0 hk => (cov_16_47_s1 k h0 (by rw [hp18_16_47_s1_len.1] at hk; exact hk)).1)
  · exact headProfValid_of_exact_cover 16 47 true _ _
      (by rw [hp18_16_47_s0_len.2]; decide) (by rw [hp18_16_47_s1_len.2]; decide)
      (by rw [hp18_16_47_s0_len.2]; change (maxThreshUB blk_16_47).1 ≤ _; rw [maxThreshUB_16_47])
      (by rw [hp18_16_47_s1_len.2]; change (maxThreshUB blk_16_47).2 ≤ _; rw [maxThreshUB_16_47])
      (fun k h0 hk => (cov_16_47_s0 k h0 (by rw [hp18_16_47_s0_len.2] at hk; exact hk)).2)
      (fun k h0 hk => (cov_16_47_s1 k h0 (by rw [hp18_16_47_s1_len.2] at hk; exact hk)).2)
  · exact headProfValid_of_exact_cover 8 47 false _ _
      (by rw [hp18_8_47_s0_len.1]; decide) (by rw [hp18_8_47_s1_len.1]; decide)
      (by rw [hp18_8_47_s0_len.1]; change (maxThreshUB blk_8_47).1 ≤ _; rw [maxThreshUB_8_47])
      (by rw [hp18_8_47_s1_len.1]; change (maxThreshUB blk_8_47).2 ≤ _; rw [maxThreshUB_8_47])
      (fun k h0 hk => (cov_8_47_s0 k h0 (by rw [hp18_8_47_s0_len.1] at hk; exact hk)).1)
      (fun k h0 hk => (cov_8_47_s1 k h0 (by rw [hp18_8_47_s1_len.1] at hk; exact hk)).1)
  · exact headProfValid_of_exact_cover 8 47 true _ _
      (by rw [hp18_8_47_s0_len.2]; decide) (by rw [hp18_8_47_s1_len.2]; decide)
      (by rw [hp18_8_47_s0_len.2]; change (maxThreshUB blk_8_47).1 ≤ _; rw [maxThreshUB_8_47])
      (by rw [hp18_8_47_s1_len.2]; change (maxThreshUB blk_8_47).2 ≤ _; rw [maxThreshUB_8_47])
      (fun k h0 hk => (cov_8_47_s0 k h0 (by rw [hp18_8_47_s0_len.2] at hk; exact hk)).2)
      (fun k h0 hk => (cov_8_47_s1 k h0 (by rw [hp18_8_47_s1_len.2] at hk; exact hk)).2)
  · exact headProfValid_of_exact_cover 8 19 false _ _
      (by rw [hp18_8_19_s0_len.1]; decide) (by rw [hp18_8_19_s1_len.1]; decide)
      (by rw [hp18_8_19_s0_len.1]; change (maxThreshUB blk_8_19).1 ≤ _; rw [maxThreshUB_8_19])
      (by rw [hp18_8_19_s1_len.1]; change (maxThreshUB blk_8_19).2 ≤ _; rw [maxThreshUB_8_19])
      (fun k h0 hk => (cov_8_19_s0 k h0 (by rw [hp18_8_19_s0_len.1] at hk; exact hk)).1)
      (fun k h0 hk => (cov_8_19_s1 k h0 (by rw [hp18_8_19_s1_len.1] at hk; exact hk)).1)
  · exact headProfValid_of_exact_cover 8 19 true _ _
      (by rw [hp18_8_19_s0_len.2]; decide) (by rw [hp18_8_19_s1_len.2]; decide)
      (by rw [hp18_8_19_s0_len.2]; change (maxThreshUB blk_8_19).1 ≤ _; rw [maxThreshUB_8_19])
      (by rw [hp18_8_19_s1_len.2]; change (maxThreshUB blk_8_19).2 ≤ _; rw [maxThreshUB_8_19])
      (fun k h0 hk => (cov_8_19_s0 k h0 (by rw [hp18_8_19_s0_len.2] at hk; exact hk)).2)
      (fun k h0 hk => (cov_8_19_s1 k h0 (by rw [hp18_8_19_s1_len.2] at hk; exact hk)).2)

end ConcreteAssembly

end BuchstabSwitchingK2.FiniteSlabs
