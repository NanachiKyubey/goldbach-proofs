import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomSoundSwar
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomSoundSci
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwBinValidSound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadInterface

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of Tilted Bin Coefficients, Initial Rows, and Final Moment Evaluation (`SwMomSoundArith`)
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-! ## 3. Tilted Bin Coefficients (`mBinCoeffs_sound`) & Initial Rows (`mInitRows_sound`) -/

private theorem elemSymReal_eq_sum_powersetCard {g : ℕ → ℝ} :
    ∀ (ps : List ℕ), ps.Nodup → ∀ r,
      elemSymReal g ps r = ∑ S ∈ ps.toFinset.powersetCard r, ∏ ℓ ∈ S, g ℓ
  | [], _, 0 => by simp [elemSymReal]
  | [], _, r + 1 => by
    rw [elemSymReal, List.toFinset_nil]; symm
    exact Finset.sum_eq_zero fun S hS => by
      have h1 := Finset.subset_empty.mp (Finset.mem_powersetCard.mp hS).1
      have h2 := (Finset.mem_powersetCard.mp hS).2
      rw [h1, Finset.card_empty] at h2; cases h2
  | p :: rest, hnd, 0 => by simp [elemSymReal]
  | p :: rest, hnd, r + 1 => by
    obtain ⟨hp_not, hnd_r⟩ := List.nodup_cons.mp hnd
    have hp_fs : p ∉ rest.toFinset := by simpa using hp_not
    rw [elemSymReal, elemSymReal_eq_sum_powersetCard rest hnd_r (r + 1),
      elemSymReal_eq_sum_powersetCard rest hnd_r r, List.toFinset_cons,
      Finset.powersetCard_succ_insert hp_fs, Finset.sum_union]
    · rw [Finset.sum_image, Finset.mul_sum]
      · congr 1; apply Finset.sum_congr rfl; intro S hS
        have hpS : p ∉ S := fun h => hp_fs ((Finset.mem_powersetCard.mp hS).1 h)
        rw [Finset.prod_insert hpS]
      · intro a ha b hb heq
        have hpa : p ∉ a := fun h => hp_fs ((Finset.mem_powersetCard.mp ha).1 h)
        have hpb : p ∉ b := fun h => hp_fs ((Finset.mem_powersetCard.mp hb).1 h)
        simpa [Finset.erase_insert hpa, Finset.erase_insert hpb] using congrArg (·.erase p) heq
    · apply Finset.disjoint_left.mpr
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      exact hp_fs ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self p T))

private theorem mCoeffCount_spec (cnt : ℕ) (hcnt : cnt ≤ 10 ^ 9) {eNeg : SwSci18} {eR : ℝ}
    (he0 : 0 ≤ eR) (heM : SwSci18.MemUpper eR eNeg) (heN : SwSci18.Norm eNeg) (heE : eNeg.exp10 ≤ 128) :
    ∀ (f r0 : ℕ) (cur : SwSci18) (acc : List ℕ),
      1 ≤ r0 → r0 + f ≤ cnt + 1 →
      SwSci18.MemUpper ((Nat.choose cnt (r0 - 1) : ℝ) * eR ^ (r0 - 1)) cur →
      SwSci18.Norm cur → cur.exp10 ≤ (r0 : ℤ) * 400 →
      (mCoeffCount cnt eNeg f r0 cur acc).length = acc.length + f ∧
      (∀ i < acc.length, (mCoeffCount cnt eNeg f r0 cur acc).getD i 0 = acc.reverse.getD i 0) ∧
      ∀ t < f,
        (Nat.choose cnt (r0 + t) : ℝ) * eR ^ (r0 + t) ≤
          ((mCoeffCount cnt eNeg f r0 cur acc).getD (acc.length + t) 0 : ℝ) / (MONE : ℝ) := by
  intro f; induction f with
  | zero =>
    intro r0 cur acc _ _ _ _ _
    simp [mCoeffCount]
  | succ f ih =>
    intro r0 cur acc hr0 hrf hcurM hcurN hcurE
    unfold mCoeffCount; dsimp only
    set nxt := ((cur.mulNat (cnt + 1 - r0)).mul eNeg).divNatCeil r0
    have hchoose : ((Nat.choose cnt r0 : ℝ) * eR ^ r0) =
        (((cnt + 1 - r0 : ℕ) : ℝ) * ((Nat.choose cnt (r0 - 1) : ℝ) * eR ^ (r0 - 1)) * eR) / (r0 : ℝ) := by
      have hnat : r0 * Nat.choose cnt r0 = (cnt + 1 - r0) * Nat.choose cnt (r0 - 1) := by
        have h1 := Nat.choose_succ_right_eq cnt (r0 - 1)
        have h2 : r0 - 1 + 1 = r0 := by lia
        have h3 : cnt - (r0 - 1) = cnt + 1 - r0 := by lia
        rw [h2, h3] at h1; rw [Nat.mul_comm r0, Nat.mul_comm (cnt + 1 - r0)]; exact h1
      have hpow : eR ^ r0 = eR ^ (r0 - 1) * eR := by
        conv => lhs; rw [show r0 = (r0 - 1) + 1 by lia, pow_succ]
      have hrR : (r0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      rw [eq_div_iff hrR, hpow]
      have hnatR : (Nat.choose cnt r0 : ℝ) * (r0 : ℝ) = ((cnt + 1 - r0 : ℕ) : ℝ) * (Nat.choose cnt (r0 - 1) : ℝ) := by
        exact_mod_cast (Nat.mul_comm _ _ ▸ hnat)
      calc (Nat.choose cnt r0 : ℝ) * (eR ^ (r0 - 1) * eR) * (r0 : ℝ)
          = ((Nat.choose cnt r0 : ℝ) * (r0 : ℝ)) * eR ^ (r0 - 1) * eR := by ring
        _ = ((cnt + 1 - r0 : ℕ) : ℝ) * ((Nat.choose cnt (r0 - 1) : ℝ) * eR ^ (r0 - 1)) * eR := by rw [hnatR]; ring
    have hmul1M := SwSci18.mulNat_mem (cnt + 1 - r0) hcurM
    have hmul1NE := SwSci18.mulNat_norm_exp (c := cnt + 1 - r0) (by lia) hcurN
    have hmul2M := SwSci18.mom_mul_mem (by positivity) he0 hmul1M heM
    have hmul2NE := SwSci18.mul_norm_exp hmul1NE.1 heN
    have hnxtM : SwSci18.MemUpper ((Nat.choose cnt r0 : ℝ) * eR ^ r0) nxt := by
      rw [hchoose]; exact SwSci18.mom_divNatCeil_mem (by lia) hmul2M
    have hnxtNE := SwSci18.divNatCeil_norm_exp (d := r0) (by lia) hmul2NE.1
    have hnxtE : nxt.exp10 ≤ ((r0 + 1 : ℕ) : ℤ) * 400 := by
      have h1 := hnxtNE.2; have h2 := hmul2NE.2; have h3 := hmul1NE.2
      push_cast; lia
    have hrec := ih (r0 + 1) nxt (swSciToFix nxt :: acc) (by lia) (by lia)
      (by simpa using hnxtM) hnxtNE.1 hnxtE
    refine ⟨by simp [hrec.1]; lia, fun i hi => ?_, fun t ht => ?_⟩
    · have hi' : i < (swSciToFix nxt :: acc).length := by simp; lia
      have hlen_rev : i < acc.reverse.length := by rw [List.length_reverse]; exact hi
      rw [hrec.2.1 i hi', List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlen_rev]
    · cases t with
      | zero =>
        have h0 := hrec.2.1 acc.length (by simp)
        simp only [Nat.add_zero]
        rw [h0, List.reverse_cons]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : acc.reverse.length ≤ acc.length),
          List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have he60 : nxt.exp10 < 2 ^ 60 := by
          have : ((r0 + 1 : ℕ) : ℤ) ≤ 10 ^ 9 + 1 := by exact_mod_cast (show r0 + 1 ≤ 10 ^ 9 + 1 by lia)
          lia
        exact swSciToFix_sound hnxtM hnxtNE.1.2 he60
      | succ t' =>
        have h1 := hrec.2.2 t' (by lia)
        have hidx : (swSciToFix nxt :: acc).length + t' = acc.length + (t' + 1) := by simp; lia
        have hr1 : r0 + 1 + t' = r0 + (t' + 1) := by lia
        rw [hidx, hr1] at h1; exact h1

private theorem mCoeffPow_spec {cntT : SwSci18} {vR : ℝ}
    (hv0 : 0 ≤ vR) (hvM : SwSci18.MemUpper vR cntT) (hvN : SwSci18.Norm cntT) (hvE : cntT.exp10 ≤ 2000000) :
    ∀ (f r0 : ℕ) (cur : SwSci18) (acc : List ℕ),
      1 ≤ r0 → r0 + f ≤ 2048 →
      SwSci18.MemUpper (vR ^ (r0 - 1) / ((r0 - 1).factorial : ℝ)) cur →
      SwSci18.Norm cur → cur.exp10 ≤ (r0 : ℤ) * 2000200 →
      (mCoeffPow cntT f r0 cur acc).length = acc.length + f ∧
      (∀ i < acc.length, (mCoeffPow cntT f r0 cur acc).getD i 0 = acc.reverse.getD i 0) ∧
      ∀ t < f,
        vR ^ (r0 + t) / ((r0 + t).factorial : ℝ) ≤
          ((mCoeffPow cntT f r0 cur acc).getD (acc.length + t) 0 : ℝ) / (MONE : ℝ) := by
  intro f; induction f with
  | zero =>
    intro r0 cur acc _ _ _ _ _
    simp [mCoeffPow]
  | succ f ih =>
    intro r0 cur acc hr0 hrf hcurM hcurN hcurE
    unfold mCoeffPow; dsimp only
    set nxt := (cur.mul cntT).divNatCeil r0
    have hfac : vR ^ r0 / (r0.factorial : ℝ) =
        (vR ^ (r0 - 1) / ((r0 - 1).factorial : ℝ) * vR) / (r0 : ℝ) := by
      have hr : r0 = (r0 - 1) + 1 := by lia
      have hrR : ((r0 - 1 : ℕ) : ℝ) + 1 = (r0 : ℝ) := by exact_mod_cast hr.symm
      conv => lhs; rw [hr, pow_succ, Nat.factorial_succ]
      push_cast; rw [hrR]; ring
    have hmulM := SwSci18.mom_mul_mem (by positivity) hv0 hcurM hvM
    have hmulNE := SwSci18.mul_norm_exp hcurN hvN
    have hnxtM : SwSci18.MemUpper (vR ^ r0 / (r0.factorial : ℝ)) nxt := by
      rw [hfac]; exact SwSci18.mom_divNatCeil_mem (by lia) hmulM
    have hnxtNE := SwSci18.divNatCeil_norm_exp (d := r0) (by lia) hmulNE.1
    have hnxtE : nxt.exp10 ≤ ((r0 + 1 : ℕ) : ℤ) * 2000200 := by
      have h1 := hnxtNE.2; have h2 := hmulNE.2
      push_cast; lia
    have hrec := ih (r0 + 1) nxt (swSciToFix nxt :: acc) (by lia) (by lia)
      (by simpa using hnxtM) hnxtNE.1 hnxtE
    refine ⟨by simp [hrec.1]; lia, fun i hi => ?_, fun t ht => ?_⟩
    · have hi' : i < (swSciToFix nxt :: acc).length := by simp; lia
      have hlen_rev : i < acc.reverse.length := by rw [List.length_reverse]; exact hi
      rw [hrec.2.1 i hi', List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlen_rev]
    · cases t with
      | zero =>
        have h0 := hrec.2.1 acc.length (by simp)
        simp only [Nat.add_zero]
        rw [h0, List.reverse_cons]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : acc.reverse.length ≤ acc.length),
          List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have he60 : nxt.exp10 < 2 ^ 60 := by
          have : ((r0 + 1 : ℕ) : ℤ) ≤ 2049 := by exact_mod_cast (show r0 + 1 ≤ 2049 by lia)
          lia
        exact swSciToFix_sound hnxtM hnxtNE.1.2 he60
      | succ t' =>
        have h1 := hrec.2.2 t' (by lia)
        have hidx : (swSciToFix nxt :: acc).length + t' = acc.length + (t' + 1) := by simp; lia
        have hr1 : r0 + 1 + t' = r0 + (t' + 1) := by lia
        rw [hidx, hr1] at h1; exact h1

/-- If `mBinEmpty b = true` and `SwBinFullValid si j b`, then `swBinPrimes si j` is empty. -/
theorem swBinPrimes_eq_empty_of_mBinEmpty {si j : ℕ} {b : SwBin18}
    (hv : SwBinFullValid si j b) (he : mBinEmpty b = true) :
    swBinPrimes si j = ∅ := by
  unfold mBinEmpty at he
  simp only [Bool.and_eq_true, List.isEmpty_iff, bleInt_eq, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hsm, _⟩, _⟩, hrc⟩ := he
  have hge := hv.restCount_ge
  rw [hsm, List.toFinset_nil, Finset.sdiff_empty] at hge
  have hval0 : b.restCountSci.val ≤ 0 := by
    unfold SwSci18.val
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hrc) (zpow_nonneg (by norm_num) _)
  have hcard0 : (swBinPrimes si j).card = 0 := by
    have : ((swBinPrimes si j).card : ℝ) ≤ 0 := hge.trans hval0
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  exact Finset.card_eq_zero.mp hcard0

/-- Soundness of tilted bin coefficients `mBinCoeffs` against `SwBinFullValid`. -/
theorem mBinCoeffs_sound {si j cap sn : ℕ} {b : SwBin18} {cs : List ℕ}
    (hsi : 0 < si) (hj : 1 ≤ j) (hsn : sn ≤ 4) (hcap : cap < 2048)
    (hv : SwBinFullValid si j b)
    (hbn_ex : b.exactCount ≤ 10 ^ 9) (hbn_sm : b.small.length ≤ 10 ^ 6)
    (hbn_rcN : SwSci18.Norm b.restCountSci) (hbn_rcE : b.restCountSci.exp10 < 10 ^ 6)
    (hrun : mBinCoeffs si j cap sn b = some cs) :
    let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
    let σ : ℝ := (sn : ℝ) / 4
    cs.length ≤ cap / j ∧
    ∀ r, 1 ≤ r → r ≤ cap / j →
      Real.exp (-β * ((r * j : ℕ) : ℝ)) *
          (∑ S ∈ (swBinPrimes si j).powersetCard r, ∏ ℓ ∈ S, (ℓ : ℝ) ^ (-σ)) ≤
        (cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ) := by
  intro β σ
  unfold mBinCoeffs at hrun
  set rMax := cap / j
  have hrMax_lt : rMax < 2048 := Nat.lt_of_le_of_lt (Nat.div_le_self cap j) hcap
  by_cases hrm0 : rMax = 0
  · simp only [hrm0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hrun
    subst hrun; exact ⟨Nat.zero_le _, fun r hr1 hrm => by lia⟩
  · simp only [beq_false_of_ne hrm0, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hsn0 : sn = 0
    · subst hsn0
      simp only [beq_self_eq_true, ↓reduceIte] at hrun
      have hβ : β = 1 / (si : ℝ) := by dsimp only [β]; have : (si : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsi.ne'; field_simp; ring
      have hσ : σ = 0 := by simp [σ]
      have hsum_choose : ∀ r,
          (∑ S ∈ (swBinPrimes si j).powersetCard r, ∏ ℓ ∈ S, (ℓ : ℝ) ^ (-σ)) =
            (Nat.choose (swBinPrimes si j).card r : ℝ) := by
        intro r; simp [hσ]
      have heNegS := expNegHiSci18_sound j hsi
      by_cases hex : 0 < b.exactCount
      · simp only [hex, ↓reduceIte, Option.some.injEq] at hrun
        subst hrun
        have hcard : (swBinPrimes si j).card = b.exactCount := hv.exactCount_eq hex
        set lim := min b.exactCount rMax
        have hcc := mCoeffCount_spec b.exactCount hbn_ex (Real.exp_pos _).le heNegS.1 heNegS.2.1 heNegS.2.2
          lim 1 SwSci18.one [] (Nat.le_refl 1) (by dsimp [lim]; lia)
          (by simpa using SwSci18.one_mem) SwSci18.one_norm (by decide)
        refine ⟨by rw [hcc.1]; simp [lim], fun r hr1 hrm => ?_⟩
        rw [hsum_choose r, hcard]
        by_cases hrlim : r ≤ lim
        · have h1 := hcc.2.2 (r - 1) (by lia)
          simp only [List.length_nil, Nat.zero_add, show 1 + (r - 1) = r by lia] at h1
          have hexp : Real.exp (-β * ((r * j : ℕ) : ℝ)) = Real.exp (-((j : ℝ) / (si : ℝ))) ^ r := by
            rw [← Real.exp_nat_mul, hβ]; congr 1; push_cast; ring
          rw [hexp, mul_comm]; exact h1
        · have hgt : b.exactCount < r := by dsimp [lim] at hrlim; lia
          rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
          exact div_nonneg (Nat.cast_nonneg _) (mone_pos_real.le)
      · simp only [hex, ↓reduceIte] at hrun
        set cnt := fastAdd (SwSci18.ofNat b.small.length) b.restCountSci
        have hsm_card : (b.small.toFinset.card : ℝ) ≤ (b.small.length : ℝ) := by
          exact_mod_cast List.toFinset_card_le b.small
        have hcard_le : ((swBinPrimes si j).card : ℝ) ≤
            (b.small.length : ℝ) + b.restCountSci.val := by
          have hsub : b.small.toFinset ⊆ swBinPrimes si j := fun p hp =>
            hv.binValid.small_sub p (List.mem_toFinset.mp hp)
          have hadd : (swBinPrimes si j).card =
              b.small.toFinset.card + ((swBinPrimes si j) \ b.small.toFinset).card := by
            rw [Finset.card_sdiff_of_subset hsub, Nat.add_sub_cancel' (Finset.card_le_card hsub)]
          rw [hadd, Nat.cast_add]; linarith [hsm_card, hv.restCount_ge]
        have hcnt_f := fastAdd_mem_norm_exp (SwSci18.ofNat_mem b.small.length)
          ⟨hv.restCount_nn, le_rfl⟩ (SwSci18.ofNat_norm_exp (by lia)).1 hbn_rcN
        have hcnt_mem : SwSci18.MemUpper ((swBinPrimes si j).card : ℝ) cnt :=
          ⟨hcnt_f.1.1, hcard_le.trans hcnt_f.1.2⟩
        have hcnt_exp : cnt.exp10 ≤ 10 ^ 6 + 1 := by
          have h1 := hcnt_f.2.2
          have h2 := (SwSci18.ofNat_norm_exp (n := b.small.length) (by lia)).2
          lia
        by_cases hcm0 : cnt.mant ≤ 0
        · simp only [bleInt_eq, decide_eq_true hcm0, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          refine ⟨Nat.zero_le _, fun r hr1 _ => ?_⟩
          rw [hsum_choose r]
          have hval0 : cnt.val ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hcm0) (zpow_nonneg (by norm_num) _)
          have hcard0 : (swBinPrimes si j).card = 0 := by
            have : ((swBinPrimes si j).card : ℝ) ≤ 0 := hcnt_mem.2.trans hval0
            exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
          rw [hcard0, Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero, mul_zero]
          exact div_nonneg (Nat.cast_nonneg _) (mone_pos_real.le)
        · simp only [bleInt_eq, decide_eq_false hcm0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          set cntT := cnt.mul (expNegHiSci18 j si)
          set vR : ℝ := ((swBinPrimes si j).card : ℝ) * Real.exp (-((j : ℝ) / (si : ℝ)))
          have hvM : SwSci18.MemUpper vR cntT :=
            SwSci18.mom_mul_mem (Nat.cast_nonneg _) (Real.exp_pos _).le hcnt_mem heNegS.1
          have hvNE := SwSci18.mul_norm_exp hcnt_f.2.1 heNegS.2.1
          have hvE : cntT.exp10 ≤ 2000000 := by
            have := hvNE.2; have := heNegS.2.2; lia
          have hcp := mCoeffPow_spec (by positivity) hvM hvNE.1 hvE rMax 1 SwSci18.one []
            (Nat.le_refl 1) (by lia) (by simpa using SwSci18.one_mem) SwSci18.one_norm (by decide)
          refine ⟨by rw [hcp.1]; simp, fun r hr1 hrm => ?_⟩
          rw [hsum_choose r]
          have h1 := hcp.2.2 (r - 1) (by lia)
          simp only [List.length_nil, Nat.zero_add, show 1 + (r - 1) = r by lia] at h1
          have hch_le : (Nat.choose (swBinPrimes si j).card r : ℝ) ≤
              ((swBinPrimes si j).card : ℝ) ^ r / (r.factorial : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))]
            have hnat : Nat.choose (swBinPrimes si j).card r * r.factorial ≤ (swBinPrimes si j).card ^ r := by
              rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow _ _
            exact_mod_cast hnat
          have hexp : Real.exp (-β * ((r * j : ℕ) : ℝ)) = Real.exp (-((j : ℝ) / (si : ℝ))) ^ r := by
            rw [← Real.exp_nat_mul, hβ]; congr 1; push_cast; ring
          calc Real.exp (-β * ((r * j : ℕ) : ℝ)) * (Nat.choose (swBinPrimes si j).card r : ℝ)
              ≤ Real.exp (-((j : ℝ) / (si : ℝ))) ^ r * (((swBinPrimes si j).card : ℝ) ^ r / (r.factorial : ℝ)) := by
                rw [hexp]; exact mul_le_mul_of_nonneg_left hch_le (by positivity)
            _ = vR ^ r / (r.factorial : ℝ) := by dsimp [vR]; rw [mul_pow]; ring
            _ ≤ ((mCoeffPow cntT rMax 1 SwSci18.one []).getD (r - 1) 0 : ℝ) / (MONE : ℝ) := h1
    · simp only [beq_false_of_ne hsn0, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hs : bgExactElemTail28Checked b.small rMax with
      | none => rw [hs] at hrun; cases hrun
      | some sTail =>
        rw [hs] at hrun
        simp only [Option.some.injEq] at hrun
        subst hrun
        have hs_eq : sTail = exactElemTail28 b.small rMax := bgExactElemTail28Checked_eq hs
        subst hs_eq
        have hconv_eq : bgConvolveElem28 (exactElemTail28 b.small rMax) (swBinElemCoeffs28 b.restMassHi28 rMax) rMax =
            convolveElem28 (exactElemTail28 b.small rMax) (swBinElemCoeffs28 b.restMassHi28 rMax) rMax := bgConvolveElem28_eq _ _ _
        have hconv_len : (convolveElem28 (exactElemTail28 b.small rMax) (swBinElemCoeffs28 b.restMassHi28 rMax) rMax).length ≤ rMax := by
          unfold convolveElem28
          simp only [beq_false_of_ne hrm0, Bool.false_eq_true, ↓reduceIte]
          split
          · exact List.length_take_le _ _
          · split
            · exact List.length_take_le _ _
            · simp
        refine ⟨by rw [List.length_map, hconv_eq]; exact hconv_len, fun r hr1 hrm => ?_⟩
        -- Key per-prime inequality: for ℓ ∈ swBinPrimes si j, exp(-β*j) * ℓ^(-σ) ≤ 1 / (ℓ - 1)!
        have hprime_le : ∀ ℓ ∈ swBinPrimes si j,
            Real.exp (-β * (j : ℝ)) * (ℓ : ℝ) ^ (-σ) ≤ 1 / ((ℓ : ℝ) - 1) := by
          intro ℓ hℓ
          have hmem := (Finset.mem_filter.mp hℓ)
          have hℓ3 : 3 ≤ ℓ := hmem.2.2.1
          have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by lia)
          have hℓ_le_exp : (ℓ : ℝ) ≤ Real.exp ((j : ℝ) / (si : ℝ)) := by
            have h1 : ℓ ≤ Nat.floor (Real.exp ((j : ℝ) / (si : ℝ))) := by
              have := Finset.mem_range.mp hmem.1; lia
            exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.exp_pos _).le)
          have h1mσ : 0 ≤ 1 - σ := by
            dsimp [σ]; have : (sn : ℝ) ≤ 4 := by exact_mod_cast hsn
            linarith
          have hβj : β * (j : ℝ) = (1 - σ) * ((j : ℝ) / (si : ℝ)) := by
            dsimp [β, σ]
            have h4sn : ((4 - sn : ℕ) : ℝ) = 4 - (sn : ℝ) := by rw [Nat.cast_sub hsn]; norm_num
            rw [h4sn]; field_simp
          have hpow_le : (ℓ : ℝ) ^ (1 - σ) ≤ Real.exp (β * (j : ℝ)) := by
            calc (ℓ : ℝ) ^ (1 - σ)
                ≤ (Real.exp ((j : ℝ) / (si : ℝ))) ^ (1 - σ) :=
                  Real.rpow_le_rpow hℓ_pos.le hℓ_le_exp h1mσ
              _ = Real.exp (((j : ℝ) / (si : ℝ)) * (1 - σ)) := (Real.exp_mul _ _).symm
              _ = Real.exp (β * (j : ℝ)) := by rw [hβj, mul_comm]
          have hneg : Real.exp (-β * (j : ℝ)) ≤ (ℓ : ℝ) ^ (-(1 - σ)) := by
            rw [show -β * (j : ℝ) = -(β * (j : ℝ)) by ring, Real.exp_neg, Real.rpow_neg hℓ_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hℓ_pos _) hpow_le
          have h1 : Real.exp (-β * (j : ℝ)) * (ℓ : ℝ) ^ (-σ) ≤ 1 / (ℓ : ℝ) := by
            calc Real.exp (-β * (j : ℝ)) * (ℓ : ℝ) ^ (-σ)
                ≤ (ℓ : ℝ) ^ (-(1 - σ)) * (ℓ : ℝ) ^ (-σ) :=
                  mul_le_mul_of_nonneg_right hneg (Real.rpow_nonneg hℓ_pos.le _)
              _ = (ℓ : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_add hℓ_pos]; congr 1; ring
              _ = 1 / (ℓ : ℝ) := by rw [Real.rpow_neg_one, one_div]
          have h2 : 1 / (ℓ : ℝ) ≤ 1 / ((ℓ : ℝ) - 1) := by
            have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
          exact h1.trans h2
        -- Split swBinPrimes si j into b.small ++ restList and apply convolveElem28_sound!
        let restList := ((swBinPrimes si j) \ b.small.toFinset).sort (· ≤ ·)
        let fullList := b.small ++ restList
        have hfull_nd : fullList.Nodup := by
          rw [List.nodup_append]
          refine ⟨hv.binValid.small_nodup, Finset.sort_nodup _ _, fun p hp1 q hp2 hpq => ?_⟩
          subst hpq
          have hp_r := (Finset.mem_sort (· ≤ ·)).mp hp2
          exact (Finset.mem_sdiff.mp hp_r).2 (List.mem_toFinset.mpr hp1)
        have hfull_fs : fullList.toFinset = swBinPrimes si j := by
          ext p; simp only [fullList, restList, List.toFinset_append, Finset.mem_union,
            List.mem_toFinset, Finset.mem_sort, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨h, _⟩); exact hv.binValid.small_sub p h; exact h
          · intro h; by_cases hs' : p ∈ b.small; exact Or.inl hs'; exact Or.inr ⟨h, hs'⟩
        have hsum_le_elem : Real.exp (-β * ((r * j : ℕ) : ℝ)) *
            (∑ S ∈ (swBinPrimes si j).powersetCard r, ∏ ℓ ∈ S, (ℓ : ℝ) ^ (-σ)) ≤
            elemSymReal (fun p => 1 / ((p : ℝ) - 1)) fullList r := by
          rw [elemSymReal_eq_sum_powersetCard fullList hfull_nd r, hfull_fs, Finset.mul_sum]
          apply Finset.sum_le_sum; intro S hS
          obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
          have hexp : Real.exp (-β * ((r * j : ℕ) : ℝ)) = ∏ _ℓ ∈ S, Real.exp (-β * (j : ℝ)) := by
            rw [Finset.prod_const, hS_card, ← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hexp, ← Finset.prod_mul_distrib]
          have hprod_le : ∀ (T : Finset ℕ), (∀ ℓ ∈ T, ℓ ∈ swBinPrimes si j) →
              ∏ ℓ ∈ T, Real.exp (-β * (j : ℝ)) * (ℓ : ℝ) ^ (-σ) ≤ ∏ ℓ ∈ T, 1 / ((ℓ : ℝ) - 1) := by
            intro T
            induction T using Finset.induction with
            | empty => intro _; simp
            | insert a T ha ih =>
              intro hT
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have ha' := hprime_le a (hT a (Finset.mem_insert_self a T))
              have hT' := ih fun ℓ hℓ => hT ℓ (Finset.mem_insert_of_mem hℓ)
              have hnn1 : 0 ≤ Real.exp (-β * (j : ℝ)) * (a : ℝ) ^ (-σ) :=
                mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              have hnn2 : 0 ≤ ∏ ℓ ∈ T, Real.exp (-β * (j : ℝ)) * (ℓ : ℝ) ^ (-σ) :=
                Finset.prod_nonneg fun ℓ _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              exact mul_le_mul ha' hT' hnn2 (hnn1.trans ha')
          exact hprod_le S hS_sub
        have hg_nn : ∀ p ∈ swBinPrimes si j, 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := fun p hp => by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
          exact div_nonneg zero_le_one (by linarith)
        have hs_snd := exactElemTail28_sound (ps := b.small) (fun p hp =>
          Nat.le_trans (by decide) (Finset.mem_filter.mp (hv.binValid.small_sub p hp)).2.2.1) rMax
        have hrest_sub : ∀ p ∈ restList, p ∈ swBinPrimes si j \ b.small.toFinset :=
          fun p hp => (Finset.mem_sort (· ≤ ·)).mp hp
        have hr_sum_eq : (restList.map fun (p : ℕ) => (1 : ℝ) / ((p : ℝ) - 1)).sum =
            ∑ p ∈ (swBinPrimes si j) \ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) := by
          rw [← List.sum_toFinset (fun (p : ℕ) => (1 : ℝ) / ((p : ℝ) - 1)) (Finset.sort_nodup _ _)]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p; simp
        have hrm_snd := swBinElemCoeffs28_sound
          (Finset.sum_nonneg fun p hp => hg_nn p (Finset.mem_sdiff.mp hp).1)
          hv.binValid.restMass_ge rMax
        have hconv := convolveElem28_sound (g := fun p => (1 : ℝ) / ((p : ℝ) - 1))
          (psS := b.small) (psR := restList)
          (fun p hp => hg_nn p (hv.binValid.small_sub p hp))
          (fun p hp => hg_nn p (Finset.mem_sdiff.mp (hrest_sub p hp)).1)
          hs_snd.1
          hs_snd.2
          (fun k hk1 hkm => by
            have h1 := elemSymReal_le_pow_div_factorial (g := fun p => (1 : ℝ) / ((p : ℝ) - 1)) restList
              (fun p hp => hg_nn p (Finset.mem_sdiff.mp (hrest_sub p hp)).1) k
            rw [hr_sum_eq] at h1
            by_cases hrmp : 0 < b.restMassHi28
            · obtain ⟨hlen, hbd⟩ := hrm_snd.2 (by lia) hrmp
              have hlt : k - 1 < (swBinElemCoeffs28 b.restMassHi28 rMax).length := by rw [hlen]; lia
              rw [dite_eq_left hlt]
              have h2 := hbd (k - 1) (by lia)
              rw [show k - 1 + 1 = k by lia] at h2
              exact h1.trans h2
            · have hmass0 : ∑ p ∈ (swBinPrimes si j) \ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) = 0 := by
                have hsw_nn : (0 : ℝ) ≤ (SW28 : ℝ) := by unfold SW28; norm_num
                have hle0 : (b.restMassHi28 : ℝ) / (SW28 : ℝ) ≤ 0 :=
                  div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show b.restMassHi28 ≤ 0 by lia)) hsw_nn
                exact le_antisymm (hv.binValid.restMass_ge.trans hle0)
                  (Finset.sum_nonneg fun p hp => hg_nn p (Finset.mem_sdiff.mp hp).1)
              have hzero : (∑ p ∈ (swBinPrimes si j) \ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1)) ^ k /
                  (k.factorial : ℝ) = 0 := by rw [hmass0, zero_pow (by lia), zero_div]
              rw [hzero] at h1
              have he_nil : swBinElemCoeffs28 b.restMassHi28 rMax = [] := hrm_snd.1 (Or.inr (by lia))
              rw [he_nil]; simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte]; exact h1)
          r hr1 hrm
        rw [hconv_eq]
        set conv := convolveElem28 (exactElemTail28 b.small rMax) (swBinElemCoeffs28 b.restMassHi28 rMax) rMax
        have helem_le : elemSymReal (fun p => 1 / ((p : ℝ) - 1)) fullList r ≤
            (if h : r - 1 < conv.length then (conv[r - 1] : ℝ) / (SW28 : ℝ) else 0) := hconv
        have htoFix : (if h : r - 1 < conv.length then (conv[r - 1] : ℝ) / (SW28 : ℝ) else 0) ≤
            ((conv.map e28ToFix).getD (r - 1) 0 : ℝ) / (MONE : ℝ) := by
          by_cases hlt : r - 1 < conv.length
          · rw [dite_eq_left hlt]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
              Option.map_some, Option.getD_some]
            unfold e28ToFix
            set e := conv[r - 1]
            by_cases he0 : e ≤ 0
            · simp only [bleInt_eq, decide_eq_true he0, ↓reduceIte, Nat.cast_zero, zero_div]
              have hsw_nn : (0 : ℝ) ≤ (SW28 : ℝ) := by unfold SW28; norm_num
              exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast he0) hsw_nn
            · simp only [bleInt_eq, decide_eq_false he0, Bool.false_eq_true, ↓reduceIte]
              have he_eq : (e.toNat : ℤ) = e := Int.toNat_of_nonneg (by lia)
              have he_R : (e.toNat : ℝ) = (e : ℝ) := by exact_mod_cast he_eq
              have hsw : (BG_SW28 : ℝ) = (SW28 : ℝ) := by unfold BG_SW28 SW28; norm_num
              have hbg_pos : 0 < BG_SW28 := by decide
              have hceil := ceilDivN_ge_real (e.toNat * MONE) BG_SW28 hbg_pos
              have h2p : (0 : ℝ) < (MONE : ℝ) := mone_pos_real
              calc (e : ℝ) / (SW28 : ℝ)
                  = (((e.toNat * MONE : ℕ) : ℝ) / (BG_SW28 : ℝ)) / (MONE : ℝ) := by
                    rw [Nat.cast_mul, he_R, hsw, div_right_comm, mul_div_cancel_right₀ _ h2p.ne']
                _ ≤ (ceilDivN (e.toNat * MONE) BG_SW28 : ℝ) / (MONE : ℝ) :=
                  div_le_div_of_nonneg_right hceil h2p.le
          · rw [dite_eq_right hlt]; exact div_nonneg (Nat.cast_nonneg _) (mone_pos_real.le)
        exact hsum_le_elem.trans (helem_le.trans htoFix)

/-! ### Initial Rows (`mPackRows_sound` & `mInitRows_sound`) -/

private theorem mPackRows_spec (f : ℕ → SwSci18 → ℕ × ℕ × ℕ × ℕ) {eStep : SwSci18} {eR : ℝ}
    (he0 : 0 ≤ eR) (heM : SwSci18.MemUpper eR eStep) (heN : SwSci18.Norm eStep) (heE : eStep.exp10 ≤ 128) :
    ∀ (n k0 : ℕ) (cur : SwSci18) (a0 a1 a2 a3 r0 r1 r2 r3 : ℕ),
      SwSci18.MemUpper (eR ^ k0) cur → SwSci18.Norm cur → cur.exp10 ≤ (k0 : ℤ) * 200 →
      MWF k0 a0 → MWF k0 a1 → MWF k0 a2 → MWF k0 a3 →
      mPackRows f eStep n k0 cur (a0, a1, a2, a3) = some (r0, r1, r2, r3) →
      MWF (k0 + n) r0 ∧ MWF (k0 + n) r1 ∧ MWF (k0 + n) r2 ∧ MWF (k0 + n) r3 ∧
      (∀ k < k0, mLaneRaw r0 k = mLaneRaw a0 k ∧ mLaneRaw r1 k = mLaneRaw a1 k ∧
                 mLaneRaw r2 k = mLaneRaw a2 k ∧ mLaneRaw r3 k = mLaneRaw a3 k) ∧
      ∀ t < n, ∃ c, SwSci18.MemUpper (eR ^ (k0 + t)) c ∧ SwSci18.Norm c ∧
        c.exp10 ≤ ((k0 + t : ℕ) : ℤ) * 200 ∧
        (mLaneRaw r0 (k0 + t), mLaneRaw r1 (k0 + t), mLaneRaw r2 (k0 + t), mLaneRaw r3 (k0 + t)) =
          f (k0 + t) c := by
  intro n; induction n with
  | zero =>
    intro k0 cur a0 a1 a2 a3 r0 r1 r2 r3 _ _ _ ha0 ha1 ha2 ha3 hrun
    simp only [mPackRows, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    simp only [Nat.add_zero]
    exact ⟨ha0, ha1, ha2, ha3, fun _ _ => ⟨trivial, trivial, trivial, trivial⟩, fun t ht => by cases ht⟩
  | succ n ih =>
    intro k0 cur a0 a1 a2 a3 r0 r1 r2 r3 hcurM hcurN hcurE ha0 ha1 ha2 ha3 hrun
    unfold mPackRows at hrun; dsimp only at hrun
    set v := f k0 cur
    by_cases hbig : (Nat.ble (1 <<< MH) v.1 || Nat.ble (1 <<< MH) v.2.1 ||
        Nat.ble (1 <<< MH) v.2.2.1 || Nat.ble (1 <<< MH) v.2.2.2) = true
    · rw [ite_eq_left hbig] at hrun; cases hrun
    · rw [ite_eq_right hbig] at hrun
      have hv_lt : v.1 < 2 ^ MH ∧ v.2.1 < 2 ^ MH ∧ v.2.2.1 < 2 ^ MH ∧ v.2.2.2 < 2 ^ MH := by
        rw [← m_one_shl]
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_cases h1 : 1 <<< MH ≤ v.1
          · exact absurd (by rw [Nat.ble_eq.mpr h1]; simp) hbig
          · exact Nat.lt_of_not_ge h1
        · by_cases h1 : 1 <<< MH ≤ v.2.1
          · exact absurd (by rw [Nat.ble_eq.mpr h1]; simp) hbig
          · exact Nat.lt_of_not_ge h1
        · by_cases h1 : 1 <<< MH ≤ v.2.2.1
          · exact absurd (by rw [Nat.ble_eq.mpr h1]; simp) hbig
          · exact Nat.lt_of_not_ge h1
        · by_cases h1 : 1 <<< MH ≤ v.2.2.2
          · exact absurd (by rw [Nat.ble_eq.mpr h1]; simp) hbig
          · exact Nat.lt_of_not_ge h1
      have hadd_lane : ∀ (a x : ℕ), MWF k0 a → x < 2 ^ MH →
          MWF (k0 + 1) (a + (x <<< (MW * k0))) ∧
          (∀ k < k0, mLaneRaw (a + (x <<< (MW * k0))) k = mLaneRaw a k) ∧
          mLaneRaw (a + (x <<< (MW * k0))) k0 = x := by
        intro a x ha hx
        have heq : a + (x <<< (MW * k0)) = mPackSum (fun k => if k < k0 then mLaneRaw a k else x) (k0 + 1) := by
          simp only [mPackSum, Nat.lt_irrefl, ↓reduceIte, Nat.shiftLeft_eq]
          congr 1
          conv => lhs; rw [eq_mPackSum k0 a ha.1]
          exact mPackSum_congr (fun k hk => (ite_eq_left hk).symm)
        have hlt_all : ∀ k < k0 + 1, (if k < k0 then mLaneRaw a k else x) < 2 ^ MW := fun k hk => by
          split
          · exact Nat.lt_trans (ha.2 k (by assumption)) (m_pow_lt m_mh_lt_w)
          · exact Nat.lt_trans hx (m_pow_lt m_mh_lt_w)
        refine ⟨⟨heq ▸ mPackSum_lt _ (k0 + 1) hlt_all, fun k hk => ?_⟩, fun k hk => ?_, ?_⟩
        · rw [heq, mLaneRaw_mPackSum _ (k0 + 1) hlt_all k, ite_eq_left hk]
          split; exact ha.2 k (by assumption); exact hx
        · rw [heq, mLaneRaw_mPackSum _ (k0 + 1) hlt_all k, ite_eq_left (Nat.lt_succ_of_lt hk), ite_eq_left hk]
        · rw [heq, mLaneRaw_mPackSum _ (k0 + 1) hlt_all k0, ite_eq_left (Nat.lt_succ_self k0), ite_eq_right (Nat.lt_irrefl k0)]
      have hl0 := hadd_lane a0 v.1 ha0 hv_lt.1
      have hl1 := hadd_lane a1 v.2.1 ha1 hv_lt.2.1
      have hl2 := hadd_lane a2 v.2.2.1 ha2 hv_lt.2.2.1
      have hl3 := hadd_lane a3 v.2.2.2 ha3 hv_lt.2.2.2
      have hcurM' : SwSci18.MemUpper (eR ^ (k0 + 1)) (cur.mul eStep) := by
        rw [pow_succ]; exact SwSci18.mom_mul_mem (by positivity) he0 hcurM heM
      have hcurNE' := SwSci18.mul_norm_exp hcurN heN
      have hcurE' : (cur.mul eStep).exp10 ≤ ((k0 + 1 : ℕ) : ℤ) * 200 := by
        have h1 := hcurNE'.2; push_cast
        have h2 : cur.exp10 + eStep.exp10 + 19 ≤ ((k0 : ℤ) + 1) * 200 := by
          have : cur.exp10 + eStep.exp10 + 19 ≤ (k0 : ℤ) * 200 + 128 + 19 := by
            exact Int.add_le_add_right (Int.add_le_add hcurE heE) 19
          have : (k0 : ℤ) * 200 + 128 + 19 ≤ ((k0 : ℤ) + 1) * 200 := by ring_nf; exact Int.add_le_add_right (by decide) _
          exact le_trans ‹_ ≤ (k0 : ℤ) * 200 + 128 + 19› ‹_›
        exact le_trans h1 (max_le (by positivity) h2)
      have hrec := ih (k0 + 1) (cur.mul eStep) _ _ _ _ r0 r1 r2 r3 hcurM' hcurNE'.1 hcurE'
        hl0.1 hl1.1 hl2.1 hl3.1 hrun
      have hkn : k0 + 1 + n = k0 + (n + 1) := Nat.add_right_comm k0 1 n
      rw [hkn] at hrec
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, fun k hk => ?_, fun t ht => ?_⟩
      · have h1 := hrec.2.2.2.2.1 k (Nat.lt_succ_of_lt hk)
        rw [hl0.2.1 k hk, hl1.2.1 k hk, hl2.2.1 k hk, hl3.2.1 k hk] at h1; exact h1
      · cases t with
        | zero =>
          have h1 := hrec.2.2.2.2.1 k0 (Nat.lt_succ_self k0)
          rw [hl0.2.2, hl1.2.2, hl2.2.2, hl3.2.2] at h1
          refine ⟨cur, by simpa using hcurM, hcurN, by simpa using hcurE, ?_⟩
          rw [Nat.add_zero, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
        | succ t' =>
          have h1 := hrec.2.2.2.2.2 t' (Nat.lt_of_succ_lt_succ ht)
          have hidx : k0 + 1 + t' = k0 + (t' + 1) := Nat.add_right_comm k0 1 t'
          rw [hidx] at h1; exact h1

private theorem mENegStep_sound {si sn : ℕ} (hsi : 0 < si) (hsn : sn ≤ 4) :
    let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
    SwSci18.MemUpper (Real.exp (-β)) (mENegStep si sn) ∧
    SwSci18.Norm (mENegStep si sn) ∧ (mENegStep si sn).exp10 ≤ 128 := by
  intro β
  unfold mENegStep
  by_cases h4 : sn = 4
  · subst h4; simp only [beq_self_eq_true, ↓reduceIte]
    have hβ : β = 0 := by simp [β]
    rw [hβ, neg_zero, Real.exp_zero]
    exact ⟨SwSci18.one_mem, SwSci18.one_norm, by decide⟩
  · simp only [beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
    have h := expNegHiSci18_sound (4 - sn) (den := 4 * si) (by lia)
    have hβ : -(((4 - sn : ℕ) : ℝ) / ((4 * si : ℕ) : ℝ)) = -β := by dsimp [β]; push_cast; ring
    rw [hβ] at h; exact h

theorem mInitRows_sound_fp0 {si sn cap : ℕ} {prim : Bool} {b0 b1 d0 d1 : ℕ}
    (hsi : 0 < si) (hsn : sn ≤ 4) (hcap : cap < 2048)
    (hrun : mInitRows si 0 prim sn (cap + 1) = some (b0, b1, d0, d1)) :
    let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
    MWF (cap + 1) b0 ∧ MWF (cap + 1) b1 ∧ MWF (cap + 1) d0 ∧ MWF (cap + 1) d1 ∧
    ∀ k ≤ cap,
      Real.exp (-β * (k : ℝ)) ≤ (mLaneRaw b0 k : ℝ) / (MONE : ℝ) ∧
      Real.exp (-β * (k : ℝ)) ≤ (mLaneRaw b1 k : ℝ) / (MONE : ℝ) ∧
      (0 : ℝ) ≤ (mLaneRaw d0 k : ℝ) / (MONE : ℝ) ∧
      (0 : ℝ) ≤ (mLaneRaw d1 k : ℝ) / (MONE : ℝ) := by
  intro β
  unfold mInitRows at hrun
  simp only [beq_self_eq_true, ↓reduceIte] at hrun
  have he := mENegStep_sound hsi hsn
  have hwf0 : MWF 0 0 := ⟨by simp, fun _ h => by cases h⟩
  have hpk := mPackRows_spec (fun _ cur => (swSciToFix cur, swSciToFix cur, 0, 0))
    (Real.exp_pos _).le he.1 he.2.1 he.2.2 (cap + 1) 0 SwSci18.one 0 0 0 0 b0 b1 d0 d1
    (by simpa using SwSci18.one_mem) SwSci18.one_norm (by decide) hwf0 hwf0 hwf0 hwf0 hrun
  simp only [Nat.zero_add] at hpk
  refine ⟨hpk.1, hpk.2.1, hpk.2.2.1, hpk.2.2.2.1, fun k hk => ?_⟩
  obtain ⟨c, hcM, hcN, hcE, hlanes⟩ := hpk.2.2.2.2.2 k (Nat.lt_succ_of_le hk)
  simp only [Prod.mk.injEq] at hlanes
  have hexp : Real.exp (-β * (k : ℝ)) = Real.exp (-β) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hcE60 : c.exp10 < 2 ^ 60 := by
    have hk2 : (k : ℤ) ≤ 2048 := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_le_of_lt hk hcap)
    have h1 : c.exp10 ≤ 2048 * 200 := le_trans hcE (Int.mul_le_mul_of_nonneg_right hk2 (by decide))
    exact lt_of_le_of_lt h1 (by decide)
  have hfix := swSciToFix_sound hcM hcN.2 hcE60
  rw [hlanes.1, hlanes.2.1, hexp]
  exact ⟨hfix, hfix, div_nonneg (Nat.cast_nonneg _) (mone_pos_real.le),
    div_nonneg (Nat.cast_nonneg _) (mone_pos_real.le)⟩

theorem headRowAtI_eq_headRowAt (rows : List (SwSci18 × SwSci18)) (k : ℕ) :
    headRowAtI rows k = headRowAt rows k := rfl

theorem mInitRows_sound_fp {si fp sn cap : ℕ} {prim : Bool} {sd : SwHeadSeed}
    {b0 b1 d0 d1 : ℕ}
    (hsi : 0 < si) (hfp : fp ≠ 0) (hsn : sn ≤ 4) (hcap : cap < 2048)
    (hsd : SwAuditData.getSwHeadSeed si fp prim sn cap = some sd)
    (hnorm : ∀ k ≤ cap,
      SwSci18.Norm (headRowAt sd.rows0 k).1 ∧ (headRowAt sd.rows0 k).1.exp10 < 10 ^ 6 ∧
      SwSci18.Norm (headRowAt sd.rows0 k).2 ∧ (headRowAt sd.rows0 k).2.exp10 < 10 ^ 6 ∧
      SwSci18.Norm (headRowAt sd.rows1 k).1 ∧ (headRowAt sd.rows1 k).1.exp10 < 10 ^ 6 ∧
      SwSci18.Norm (headRowAt sd.rows1 k).2 ∧ (headRowAt sd.rows1 k).2.exp10 < 10 ^ 6)
    (hrun : mInitRows si fp prim sn (cap + 1) = some (b0, b1, d0, d1)) :
    let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
    MWF (cap + 1) b0 ∧ MWF (cap + 1) b1 ∧ MWF (cap + 1) d0 ∧ MWF (cap + 1) d1 ∧
    ∀ k ≤ cap,
      Real.exp (-β * (k : ℝ)) * (headRowAt sd.rows0 k).1.val ≤ (mLaneRaw b0 k : ℝ) / (MONE : ℝ) ∧
      Real.exp (-β * (k : ℝ)) * (headRowAt sd.rows1 k).1.val ≤ (mLaneRaw b1 k : ℝ) / (MONE : ℝ) ∧
      Real.exp (-β * (k : ℝ)) * (headRowAt sd.rows0 k).2.val ≤ (mLaneRaw d0 k : ℝ) / (MONE : ℝ) ∧
      Real.exp (-β * (k : ℝ)) * (headRowAt sd.rows1 k).2.val ≤ (mLaneRaw d1 k : ℝ) / (MONE : ℝ) := by
  intro β
  unfold mInitRows at hrun
  simp only [beq_false_of_ne hfp, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hsd] at hrun
  have he := mENegStep_sound hsi hsn
  have hwf0 : MWF 0 0 := ⟨by simp, fun _ h => by cases h⟩
  have hpk := mPackRows_spec (fun k cur =>
    let r0 := headRowAtI sd.rows0 k; let r1 := headRowAtI sd.rows1 k
    (swSciToFix (r0.1.mul cur), swSciToFix (r1.1.mul cur),
     swSciToFix (r0.2.mul cur), swSciToFix (r1.2.mul cur)))
    (Real.exp_pos _).le he.1 he.2.1 he.2.2 (cap + 1) 0 SwSci18.one 0 0 0 0 b0 b1 d0 d1
    (by simpa using SwSci18.one_mem) SwSci18.one_norm (by decide) hwf0 hwf0 hwf0 hwf0 hrun
  simp only [Nat.zero_add] at hpk
  refine ⟨hpk.1, hpk.2.1, hpk.2.2.1, hpk.2.2.2.1, fun k hk => ?_⟩
  obtain ⟨c, hcM, hcN, hcE, hlanes⟩ := hpk.2.2.2.2.2 k (Nat.lt_succ_of_le hk)
  simp only [Prod.mk.injEq, headRowAtI_eq_headRowAt] at hlanes
  have hexp : Real.exp (-β * (k : ℝ)) = Real.exp (-β) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hk_bd : (k : ℤ) ≤ 2048 := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_le_of_lt hk hcap)
  have hcell : ∀ (a : SwSci18), SwSci18.Norm a → a.exp10 < 10 ^ 6 →
      Real.exp (-β * (k : ℝ)) * a.val ≤ (swSciToFix (a.mul c) : ℝ) / (MONE : ℝ) := fun a haN haE => by
    have hm := SwSci18.mom_mul_mem (SwSci18.val_nonneg haN.1) (by positivity) ⟨haN.1, le_rfl⟩ hcM
    have hne := SwSci18.mul_norm_exp haN hcN
    have hcE' : c.exp10 ≤ 2048 * 200 := le_trans hcE (Int.mul_le_mul_of_nonneg_right hk_bd (by decide))
    have he60 : (a.mul c).exp10 < 2 ^ 60 := by
      have h1 : (a.mul c).exp10 ≤ 10 ^ 6 + 2048 * 200 + 19 :=
        le_trans hne.2 (max_le (by decide) (Int.add_le_add_right (Int.add_le_add (Int.le_of_lt haE) hcE') 19))
      exact lt_of_le_of_lt h1 (by decide)
    rw [hexp, mul_comm]; exact swSciToFix_sound hm hne.1.2 he60
  have hn := hnorm k hk
  rw [hlanes.1, hlanes.2.1, hlanes.2.2.1, hlanes.2.2.2]
  exact ⟨hcell _ hn.1 hn.2.1, hcell _ hn.2.2.2.2.1 hn.2.2.2.2.2.1,
         hcell _ hn.2.2.1 hn.2.2.2.1, hcell _ hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2⟩

/-! ## 4. Final Per-Group Untilt + Subtraction + Scaling Soundness (`momCheck_sound`, `momEvalPowAt_sound`) -/

theorem momEvalPowAt_sound {si fp sn cap b0 d0 : ℕ} {prim : Bool} {tgt : SciHi × SciHi}
    {M D P : ℝ}
    (hsi : 0 < si)
    (hb0 : mLaneRaw b0 cap < 2 ^ MH) (hd0 : mLaneRaw d0 cap < 2 ^ MH)
    (hM0 : 0 ≤ M) (hD0 : 0 ≤ D)
    (hprinc_nn : 0 ≤ momPrincLo si fp prim sn cap)
    (hprinc_le : (momPrincLo si fp prim sn cap : ℝ) / (SW18 : ℝ) ≤ P)
    (hB : let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
          Real.exp (-β * (cap : ℝ)) * M ≤ (mLaneRaw b0 cap : ℝ) / (MONE : ℝ))
    (hD : let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
          Real.exp (-β * (cap : ℝ)) * D ≤ (mLaneRaw d0 cap : ℝ) / (MONE : ℝ))
    (hchk1 : (momEvalPowAt si fp prim sn cap b0 d0).1.leSciHi tgt.1 = true)
    (hchk2 : (momEvalPowAt si fp prim sn cap b0 d0).2.leSciHi tgt.2 = true) :
    SciHi.MemUpper (M - P) tgt.1 ∧ SciHi.MemUpper (D / (si : ℝ)) tgt.2 := by
  set β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
  unfold momEvalPowAt at hchk1 hchk2
  dsimp only at hchk1 hchk2
  have huntilt := mEPosPow_sound (sn := sn) hsi cap
  have hfixB := fixToSwSci18_sound hb0
  have hfixD := fixToSwSci18_sound hd0
  have hM_mem : SwSci18.MemUpper M ((fixToSwSci18 (mLaneRaw b0 cap)).mul (mEPosPow si sn cap)) := by
    have hmul := SwSci18.mom_mul_mem (mul_nonneg (Real.exp_pos _).le hM0) (Real.exp_pos _).le
      ⟨hfixB.1.1, hB.trans hfixB.1.2⟩ huntilt.1
    have hcan : Real.exp (-β * (cap : ℝ)) * M * Real.exp (β * (cap : ℝ)) = M := by
      rw [mul_comm (Real.exp (-β * (cap : ℝ))) M, mul_assoc, ← Real.exp_add]; simp
    rwa [hcan] at hmul
  have hM_norm := (SwSci18.mul_norm_exp hfixB.2 huntilt.2).1
  have hD_mem : SwSci18.MemUpper D ((fixToSwSci18 (mLaneRaw d0 cap)).mul (mEPosPow si sn cap)) := by
    have hmul := SwSci18.mom_mul_mem (mul_nonneg (Real.exp_pos _).le hD0) (Real.exp_pos _).le
      ⟨hfixD.1.1, hD.trans hfixD.1.2⟩ huntilt.1
    have hcan : Real.exp (-β * (cap : ℝ)) * D * Real.exp (β * (cap : ℝ)) = D := by
      rw [mul_comm (Real.exp (-β * (cap : ℝ))) D, mul_assoc, ← Real.exp_add]; simp
    rwa [hcan] at hmul
  have hsub := SwSci18.sub18Lo_mem hM_mem hM_norm.2 hprinc_nn
  have hMsub : SwSci18.MemUpper (M - P)
      (((fixToSwSci18 (mLaneRaw b0 cap)).mul (mEPosPow si sn cap)).sub18Lo (momPrincLo si fp prim sn cap)) :=
    ⟨hsub.1, (by linarith : M - P ≤ M - (momPrincLo si fp prim sn cap : ℝ) / (SW18 : ℝ)).trans hsub.2⟩
  have hDdiv := SwSci18.mom_divNatCeil_mem hsi hD_mem
  exact ⟨SwSci18.memUpper_to_sciHi hMsub hchk1, SwSci18.memUpper_to_sciHi hDdiv hchk2⟩

theorem momCheck_sound {si fp sn cap b0 d0 : ℕ} {prim : Bool} {tgt : SciHi × SciHi}
    {M D P : ℝ}
    (hsi : 0 < si) (hsn : sn ≤ 4) (hcap : cap < 2048)
    (hb0 : mLaneRaw b0 cap < 2 ^ MH) (hd0 : mLaneRaw d0 cap < 2 ^ MH)
    (hM0 : 0 ≤ M) (hD0 : 0 ≤ D)
    (hprinc_nn : 0 ≤ momPrincLo si fp prim sn cap)
    (hprinc_le : (momPrincLo si fp prim sn cap : ℝ) / (SW18 : ℝ) ≤ P)
    (hB : let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
          Real.exp (-β * (cap : ℝ)) * M ≤ (mLaneRaw b0 cap : ℝ) / (MONE : ℝ))
    (hD : let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
          Real.exp (-β * (cap : ℝ)) * D ≤ (mLaneRaw d0 cap : ℝ) / (MONE : ℝ))
    (hchk : momCheck si fp prim sn cap b0 d0 tgt = true) :
    SciHi.MemUpper (M - P) tgt.1 ∧ SciHi.MemUpper (D / (si : ℝ)) tgt.2 := by
  set β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
  unfold momCheck momEvalAt at hchk
  simp only [Bool.and_eq_true] at hchk
  set untilt := if sn == 4 then SwSci18.one else expPosHiSci18 ((4 - sn) * cap) (4 * si)
  have huntilt : SwSci18.MemUpper (Real.exp (β * (cap : ℝ))) untilt ∧ SwSci18.Norm untilt := by
    dsimp only [untilt]
    by_cases h4 : sn = 4
    · subst h4; simp only [beq_self_eq_true, ↓reduceIte]
      have hβ : β = 0 := by simp [β]
      rw [hβ, zero_mul, Real.exp_zero]
      exact ⟨SwSci18.one_mem, SwSci18.one_norm⟩
    · simp only [beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
      have hsm := sw_exp_small_bound (sn := sn) hsi hcap
      have h := mom_expPosHiSci18_sound (num := (4 - sn) * cap) (den := 4 * si) (by lia) hsm
      have harg : (((4 - sn) * cap : ℕ) : ℝ) / ((4 * si : ℕ) : ℝ) = β * (cap : ℝ) := by
        dsimp [β]; push_cast; ring
      rw [harg] at h; exact h
  have hfixB := fixToSwSci18_sound hb0
  have hfixD := fixToSwSci18_sound hd0
  have hM_mem : SwSci18.MemUpper M ((fixToSwSci18 (mLaneRaw b0 cap)).mul untilt) := by
    have hmul := SwSci18.mom_mul_mem (mul_nonneg (Real.exp_pos _).le hM0) (Real.exp_pos _).le
      ⟨hfixB.1.1, hB.trans hfixB.1.2⟩ huntilt.1
    have hcan : Real.exp (-β * (cap : ℝ)) * M * Real.exp (β * (cap : ℝ)) = M := by
      rw [mul_comm (Real.exp (-β * (cap : ℝ))) M, mul_assoc, ← Real.exp_add]
      simp
    rwa [hcan] at hmul
  have hM_norm := (SwSci18.mul_norm_exp hfixB.2 huntilt.2).1
  have hD_mem : SwSci18.MemUpper D ((fixToSwSci18 (mLaneRaw d0 cap)).mul untilt) := by
    have hmul := SwSci18.mom_mul_mem (mul_nonneg (Real.exp_pos _).le hD0) (Real.exp_pos _).le
      ⟨hfixD.1.1, hD.trans hfixD.1.2⟩ huntilt.1
    have hcan : Real.exp (-β * (cap : ℝ)) * D * Real.exp (β * (cap : ℝ)) = D := by
      rw [mul_comm (Real.exp (-β * (cap : ℝ))) D, mul_assoc, ← Real.exp_add]
      simp
    rwa [hcan] at hmul
  have hsub := SwSci18.sub18Lo_mem hM_mem hM_norm.2 hprinc_nn
  have hMsub : SwSci18.MemUpper (M - P) (((fixToSwSci18 (mLaneRaw b0 cap)).mul untilt).sub18Lo
      (momPrincLo si fp prim sn cap)) :=
    ⟨hsub.1, (by linarith : M - P ≤ M - (momPrincLo si fp prim sn cap : ℝ) / (SW18 : ℝ)).trans hsub.2⟩
  have hDdiv := SwSci18.mom_divNatCeil_mem hsi hD_mem
  exact ⟨SwSci18.memUpper_to_sciHi hMsub hchk.1, SwSci18.memUpper_to_sciHi hDdiv hchk.2⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
