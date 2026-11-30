import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18SmallCheck
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18GrhCheck
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18U19Check

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Certified Pure-GRH Validity of All 900 High-Precision Prime Bins (`Bins18Sound.lean`)

Proves `bins18Valid_of_grh` for all `900` entries of `bins18For` (`si ∈ {16, 8, 4, 2, 1}`):
1. **Regime 1 (`u ≤ 9` + 4 mixed bins at `u = 9`, `215` bins)**: exact bitmask prime extraction
   from `segPrimeMask 1 11013` via `Bins18SmallCheck` + `segPrimeMask_spec`.
2. **Regime 2 (`9 < u ≤ 19`, `146` bins)**: count & survival from `allShardSummaries`
   (`certElemBin_valid`), and `P36 = 10^36` mass from `Bins18MassS01..S12` + `Bins18U19Check`
   using `scanExactTree` (`j16 ≤ 245`) and wide-SWAR `wideMom16` + `foldK` + 4-term left-endpoint
   Taylor `sumChunksTree` (`j16 ∈ [246, 304]`).
3. **Regime 3 (`u > 19`, `539` bins)**: Schoenfeld explicit-formula bounds (`199/5000`) from
   `PureGRHSchoenfeld.abs_chebyshev_psi_sub_le_schoenfeld_of_grh` + `PrimeGridMidSound` +
   `Bins18GrhCheck` (`M36` scientific `Sci36` tracking + 13-term alternating `log(1 + 1/k)`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small
open BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
open BuchstabSwitchingK2.FiniteSlabs.Bins18U19
open BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

/-! ## Section 0: Basic Integer/Real & Prime-Bin Helpers -/

private lemma le_ceilDivNat_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ ceilDivNat a b * b := by
    unfold ceilDivNat
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    lia
  exact_mod_cast hnat

private lemma le_ceilDiv36_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv36 a b : ℝ) :=
  le_ceilDivNat_real a b hb

private lemma nat_div_real_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma int_ediv_real_le (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h1 : (a / b) * b ≤ a := by
    have hdm := Int.mul_ediv_add_emod a b
    have hnn := Int.emod_nonneg a (ne_of_gt hb)
    lia
  exact_mod_cast h1

private lemma checkSciCount18_sound {c : ℕ} {h : SciHi18}
    (hok : checkSciCount18 c h = true) :
    SciHi18.MemUpper (c : ℝ) h := by
  unfold checkSciCount18 at hok
  by_cases hm : 0 ≤ h.mant
  · have hmb : bleInt 0 h.mant = true := by rw [bleInt_eq]; exact decide_eq_true hm
    rw [hmb] at hok
    simp only [↓reduceIte] at hok
    refine ⟨hm, ?_⟩
    unfold SciHi18.val
    have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    have htoNat : ((h.mant.toNat : ℕ) : ℝ) = (h.mant : ℝ) := by
      have : (h.mant.toNat : ℤ) = h.mant := Int.toNat_of_nonneg hm
      exact_mod_cast this
    by_cases he : 0 ≤ h.exp10
    · have heb : bleInt 0 h.exp10 = true := by rw [bleInt_eq]; exact decide_eq_true he
      rw [heb] at hok
      simp only [↓reduceIte, Nat.ble_eq] at hok
      have hR : (c : ℝ) ≤ ((h.mant.toNat : ℕ) : ℝ) * (10 : ℝ) ^ h.exp10.toNat := by
        exact_mod_cast hok
      have he_eq : (h.exp10.toNat : ℤ) = h.exp10 := Int.toNat_of_nonneg he
      rw [htoNat, ← zpow_natCast, he_eq] at hR
      exact hR
    · have heb : bleInt 0 h.exp10 = false := by rw [bleInt_eq]; exact decide_eq_false he
      rw [heb] at hok
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hok
      have hR : (c : ℝ) * (10 : ℝ) ^ (-h.exp10).toNat ≤ ((h.mant.toNat : ℕ) : ℝ) := by
        exact_mod_cast hok
      have hneg : ((-h.exp10).toNat : ℤ) = -h.exp10 := Int.toNat_of_nonneg (by lia)
      have hpow : (10 : ℝ) ^ h.exp10 = ((10 : ℝ) ^ (-h.exp10).toNat)⁻¹ := by
        calc (10 : ℝ) ^ h.exp10 = (10 : ℝ) ^ (-((-h.exp10).toNat : ℤ)) := by congr 1; linarith [hneg]
          _ = ((10 : ℝ) ^ (-h.exp10).toNat)⁻¹ := by rw [zpow_neg, zpow_natCast]
      rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h10 _)]
      rwa [htoNat] at hR
  · have hmb : bleInt 0 h.mant = false := by rw [bleInt_eq]; exact decide_eq_false hm
    rw [hmb] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok

private lemma bin_eps16_eq {stepInv stride j : ℕ} (hs : 0 < stepInv)
    (hprod : stepInv * stride = 16) (hj : j * stride ≤ 304) :
    oddPrimesInBin (binLo stepInv j) (binHi stepInv j) =
      oddPrimesIoc (eps16 ((j - 1) * stride)) (eps16 (j * stride)) := by
  have hsR : (stepInv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hpR : (stepInv : ℝ) * (stride : ℝ) = 16 := by exact_mod_cast hprod
  have hstR : (stride : ℝ) ≠ 0 := by intro h; rw [h, mul_zero] at hpR; norm_num at hpR
  have hj_sub : (j - 1) * stride ≤ 304 :=
    (Nat.mul_le_mul_right stride (Nat.sub_le j 1)).trans hj
  have hA : Nat.floor (Real.exp (binLo stepInv j)) = eps16 ((j - 1) * stride) := by
    rw [eps16_eq_floor_exp hj_sub]
    congr 2
    unfold binLo
    rw [Nat.cast_mul, ← hpR]
    field_simp [hsR, hstR]
  have hB : Nat.floor (Real.exp (binHi stepInv j)) = eps16 (j * stride) := by
    rw [eps16_eq_floor_exp hj]
    congr 2
    unfold binHi
    rw [Nat.cast_mul, ← hpR]
    field_simp [hsR, hstR]
  unfold oddPrimesInBin
  rw [hA, hB]

private lemma oddPrimesIoc_eq_image_idx {A B : ℕ} (hA : 1 ≤ A) :
    oddPrimesIoc A B = (oddPrimesIdx ((A + 1) / 2) ((B + 1) / 2)).image (fun i => 2 * i + 1) := by
  ext p
  simp only [oddPrimesIoc, oddPrimesIdx, Finset.mem_filter, Finset.mem_Ioc,
    Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hpA, hpB⟩, hp, hp2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · lia
      · exact h
    refine ⟨p / 2, ⟨⟨by lia, by lia⟩, by rwa [show 2 * (p / 2) + 1 = p by lia]⟩, by lia⟩
  · rintro ⟨i, ⟨⟨h1, h2⟩, hp⟩, rfl⟩
    exact ⟨⟨by lia, by lia⟩, hp, by lia⟩

private lemma oddPrimesIoc_union_disj {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) :
    oddPrimesIoc A C = oddPrimesIoc A B ∪ oddPrimesIoc B C ∧
      Disjoint (oddPrimesIoc A B) (oddPrimesIoc B C) := by
  constructor
  · ext p
    simp only [oddPrimesIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ B
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hBC⟩, hp⟩
      · exact ⟨⟨lt_of_le_of_lt hAB h1, h2⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    lia

private lemma oddPrimesIdx_union_disj {L0 L1 L2 : ℕ} (h1 : L0 ≤ L1) (h2 : L1 ≤ L2) :
    oddPrimesIdx L0 L2 = oddPrimesIdx L0 L1 ∪ oddPrimesIdx L1 L2 ∧
      Disjoint (oddPrimesIdx L0 L1) (oddPrimesIdx L1 L2) := by
  constructor
  · ext i
    simp only [oddPrimesIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨ha, hb⟩, hp⟩
      by_cases hlt : i < L1
      · exact Or.inl ⟨⟨ha, hlt⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, hb⟩, hp⟩
    · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
      · exact ⟨⟨ha, lt_of_lt_of_le hb h2⟩, hp⟩
      · exact ⟨⟨h1.trans ha, hb⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico] at hi1 hi2
    lia

private lemma eps16_ge_one {j : ℕ} (hj : j ≤ 304) : 1 ≤ eps16 j := by
  rw [eps16_eq_floor_exp hj]
  exact Nat.le_floor (Real.one_le_exp (by positivity))

private lemma eps16_mono_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 304) : eps16 a ≤ eps16 b := by
  rw [eps16_eq_floor_exp (hab.trans hb), eps16_eq_floor_exp hb]
  exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)))

/-! ## Section 1: Regime 1 Soundness (`Bins18SmallCheck`, `215` bins) -/

private lemma extractPrimesGo_spec {pm : ℕ}
    (hpm : ∀ k < SMALL_MASK_W, pm.testBit k = decide (2 * (1 + k) + 1).Prime) :
    ∀ (n i : ℕ), 1 ≤ i → i + n ≤ SMALL_MASK_W + 1 →
      (extractPrimesGo pm i n).Pairwise (· < ·) ∧
      (∀ p, p ∈ extractPrimesGo pm i n ↔
        ∃ t, i ≤ t ∧ t < i + n ∧ (2 * t + 1).Prime ∧ p = 2 * t + 1)
  | 0, i, _, _ => by
    refine ⟨List.Pairwise.nil, fun p => ?_⟩
    simp only [extractPrimesGo, List.not_mem_nil, false_iff]
    rintro ⟨t, ht1, ht2, _⟩
    lia
  | n + 1, i, hi1, hbd => by
    have ih := extractPrimesGo_spec hpm n (i + 1) (by lia) (by lia)
    have hbit : pm.testBit (i - 1) = decide (2 * i + 1).Prime := by
      have h1 := hpm (i - 1) (by lia)
      rwa [show 1 + (i - 1) = i by lia] at h1
    unfold extractPrimesGo
    rw [hbit]
    by_cases hpr : (2 * i + 1).Prime
    · simp only [decide_eq_true hpr, ↓reduceIte]
      constructor
      · refine List.Pairwise.cons (fun q hq => ?_) ih.1
        rcases (ih.2 q).mp hq with ⟨t, ht1, _, _, rfl⟩
        lia
      · intro p
        simp only [List.mem_cons, ih.2]
        constructor
        · rintro (rfl | ⟨t, ht1, ht2, hpt, rfl⟩)
          · exact ⟨i, le_rfl, by lia, hpr, rfl⟩
          · exact ⟨t, by lia, by lia, hpt, rfl⟩
        · rintro ⟨t, ht1, ht2, hpt, rfl⟩
          rcases eq_or_lt_of_le ht1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨t, by lia, by lia, hpt, rfl⟩
    · simp only [decide_eq_false hpr, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, fun p => ?_⟩
      rw [ih.2]
      constructor
      · rintro ⟨t, ht1, ht2, hpt, rfl⟩
        exact ⟨t, by lia, by lia, hpt, rfl⟩
      · rintro ⟨t, ht1, ht2, hpt, rfl⟩
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exact False.elim (hpr hpt)
        · exact ⟨t, by lia, by lia, hpt, rfl⟩

private lemma extractPrimes_spec {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (hB : B ≤ 22026) :
    let ps := extractPrimes (segPrimeMask 1 SMALL_MASK_W) ((A + 1) / 2) ((B + 1) / 2)
    ps.Nodup ∧ ps.toFinset = oddPrimesIoc A B := by
  have hmask := segPrimeMask_spec (L0 := 1) (W := SMALL_MASK_W) le_rfl (by unfold SMALL_MASK_W; decide)
  set L0 := (A + 1) / 2
  set L1 := (B + 1) / 2
  have hL0 : 1 ≤ L0 := by dsimp [L0]; lia
  have hL01 : L0 ≤ L1 := Nat.div_le_div_right (by lia)
  have hL1_bd : L1 ≤ SMALL_MASK_W + 1 := by dsimp [L1, SMALL_MASK_W]; lia
  have hgo := extractPrimesGo_spec hmask.2 (L1 - L0) L0 hL0 (by lia)
  refine ⟨List.Pairwise.imp (fun h => ne_of_lt h) hgo.1, ?_⟩
  rw [oddPrimesIoc_eq_image_idx hA]
  ext p
  simp only [extractPrimes, List.mem_toFinset, hgo.2, Finset.mem_image, oddPrimesIdx,
    Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨t, ht1, ht2, hpr, rfl⟩
    exact ⟨t, ⟨⟨ht1, by lia⟩, hpr⟩, rfl⟩
  · rintro ⟨t, ⟨⟨ht1, ht2⟩, hpr⟩, rfl⟩
    exact ⟨t, ht1, by lia, hpr, rfl⟩

private lemma restMass28Loop_sound :
    ∀ (ps : List ℕ) (acc : ℕ), ps.Nodup → (∀ p ∈ ps, 1 < p) →
      (acc : ℝ) / (S28 : ℝ) + ∑ p ∈ ps.toFinset, (1 : ℝ) / ((p : ℝ) - 1) ≤
        (restMass28Loop ps acc : ℝ) / (S28 : ℝ)
  | [], acc, _, _ => by simp [restMass28Loop]
  | p :: ps, acc, hnd, hgt => by
    rw [List.nodup_cons] at hnd
    have hp1 : 1 < p := hgt p List.mem_cons_self
    have hps_gt : ∀ q ∈ ps, 1 < q := fun q hq => hgt q (List.mem_cons_of_mem p hq)
    have hS28_eq : ((S28Nat : ℕ) : ℝ) = (S28 : ℝ) := by unfold S28Nat S28; norm_num
    have hS28_pos : (0 : ℝ) < (S28 : ℝ) := S28_real_pos
    have hterm : (1 : ℝ) / ((p : ℝ) - 1) ≤ (ceilDivNat S28Nat (p - 1) : ℝ) / (S28 : ℝ) := by
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hcd := le_ceilDivNat_real S28Nat (p - 1) (by lia)
      rw [hp_sub, hS28_eq] at hcd
      have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
        linarith
      rw [div_le_div_iff₀ hp_pos hS28_pos, one_mul]
      rwa [div_le_iff₀ hp_pos] at hcd
    have hih := restMass28Loop_sound ps (acc + ceilDivNat S28Nat (p - 1)) hnd.2 hps_gt
    have hmem : p ∉ ps.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.sum_insert hmem]
    unfold restMass28Loop
    have hadd : ((acc + ceilDivNat S28Nat (p - 1) : ℕ) : ℝ) / (S28 : ℝ) =
        (acc : ℝ) / (S28 : ℝ) + (ceilDivNat S28Nat (p - 1) : ℝ) / (S28 : ℝ) := by
      push_cast; ring
    linarith

private lemma surv28Loop_sound :
    ∀ (ps : List ℕ) (acc : ℕ), ps.Nodup → (∀ p ∈ ps, 3 ≤ p) →
      (surv28Loop ps acc : ℝ) / (S28 : ℝ) ≤
        ((acc : ℝ) / (S28 : ℝ)) * ∏ p ∈ ps.toFinset, (1 - (1 : ℝ) / ((p : ℝ) - 1))
  | [], acc, _, _ => by simp [surv28Loop]
  | p :: ps, acc, hnd, h3 => by
    rw [List.nodup_cons] at hnd
    have hp3 : 3 ≤ p := h3 p List.mem_cons_self
    have hps3 : ∀ q ∈ ps, 3 ≤ q := fun q hq => h3 q (List.mem_cons_of_mem p hq)
    have hS28_pos : (0 : ℝ) < (S28 : ℝ) := S28_real_pos
    have hfac_eq : 1 - (1 : ℝ) / ((p : ℝ) - 1) = ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hp2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by lia)]; norm_num
      have hpos : (p : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      rw [hp1, hp2]; field_simp [hpos]; ring
    have hstep : (((acc * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S28 : ℝ) ≤
        ((acc : ℝ) / (S28 : ℝ)) * (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [hfac_eq]
      have hd := nat_div_real_le (acc * (p - 2)) (p - 1) (by lia)
      have hmul : (((acc * (p - 2) : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) / (S28 : ℝ) =
          ((acc : ℝ) / (S28 : ℝ)) * (((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
        push_cast; ring
      calc (((acc * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S28 : ℝ)
          ≤ (((acc * (p - 2) : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) / (S28 : ℝ) :=
            div_le_div_of_nonneg_right hd hS28_pos.le
        _ = _ := hmul
    have hprod_nn : 0 ≤ ∏ q ∈ ps.toFinset, (1 - (1 : ℝ) / ((q : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun q hq => ?_
      have hq3 : 3 ≤ q := hps3 q (List.mem_toFinset.mp hq)
      have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have : (1 : ℝ) / ((q : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hih := surv28Loop_sound ps ((acc * (p - 2)) / (p - 1)) hnd.2 hps3
    have hmem : p ∉ ps.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.prod_insert hmem]
    unfold surv28Loop
    calc (surv28Loop ps ((acc * (p - 2)) / (p - 1)) : ℝ) / (S28 : ℝ)
        ≤ ((((acc * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S28 : ℝ)) *
            ∏ q ∈ ps.toFinset, (1 - (1 : ℝ) / ((q : ℝ) - 1)) := hih
      _ ≤ (((acc : ℝ) / (S28 : ℝ)) * (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
            ∏ q ∈ ps.toFinset, (1 - (1 : ℝ) / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hstep hprod_nn
      _ = _ := by ring

private lemma checkSmallBin_sound {stepInv stride j : ℕ} {b : PrimeBin18}
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16)
    (hj160 : j * stride ≤ 160)
    (hchk : checkSmallBin (segPrimeMask 1 SMALL_MASK_W) stride j b = true) :
    PrimeBin18Valid stepInv j b := by
  have hj304 : j * stride ≤ 304 := by lia
  have hbin := bin_eps16_eq hs hprod hj304
  set A := eps16 ((j - 1) * stride)
  set B := eps16 (j * stride)
  have hjm : (j - 1) * stride ≤ j * stride := Nat.mul_le_mul_right stride (Nat.sub_le j 1)
  have hA1 : 1 ≤ A := eps16_ge_one (hjm.trans hj304)
  have hAB : A ≤ B := eps16_mono_le hjm hj304
  have hB22 : B ≤ 22026 := by
    have := eps16_mono_le hj160 (by decide : 160 ≤ 304)
    rwa [eps16_160_eq] at this
  have hps := extractPrimes_spec hA1 hAB hB22
  set ps := extractPrimes (segPrimeMask 1 SMALL_MASK_W) ((A + 1) / 2) ((B + 1) / 2)
  set smallP := ps.filter (fun p => Nat.ble p 8191)
  set restP := ps.filter (fun p => Nat.blt 8191 p)
  unfold checkSmallBin at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hsmall_eq, hcnt⟩, hmassNN⟩, hmass⟩, hsurvPos⟩, hsurv⟩
  have hsmall_nd : smallP.Nodup := hps.1.filter _
  have hrest_nd : restP.Nodup := hps.1.filter _
  have hsdiff : oddPrimesIoc A B \ b.smallPrimes.toFinset = restP.toFinset := by
    rw [hsmall_eq, ← hps.2]
    ext p
    simp only [Finset.mem_sdiff, List.mem_toFinset, restP, List.mem_filter,
      Nat.ble_eq, Nat.blt]
    constructor
    · rintro ⟨hp, hnot⟩
      refine ⟨hp, ?_⟩
      by_contra hle
      exact hnot ⟨hp, by lia⟩
    · rintro ⟨hp, hgt⟩
      exact ⟨hp, fun h => by lia⟩
  have hall3 : ∀ p ∈ ps, 3 ≤ p := by
    intro p hp
    have hm : p ∈ oddPrimesIoc A B := by rw [← hps.2]; exact List.mem_toFinset.mpr hp
    simp only [oddPrimesIoc, Finset.mem_filter] at hm
    lia
  have hrest3 : ∀ p ∈ restP, 1 < p := fun p hp => by
    have := hall3 p (List.mem_of_mem_filter hp); lia
  refine ⟨?_, ?_, ?_, ?_, hmassNN, by lia, ?_⟩
  · rw [hsmall_eq]; exact hsmall_nd
  · intro p hp
    rw [hbin, ← hps.2, List.mem_toFinset]
    rw [hsmall_eq] at hp
    exact List.mem_of_mem_filter hp
  · rw [hbin, hsdiff, List.toFinset_card_of_nodup hrest_nd]
    exact checkSciCount18_sound hcnt
  · rw [hbin, hsdiff]
    have hrm := restMass28Loop_sound restP 0 hrest_nd hrest3
    simp only [Nat.cast_zero, zero_div, zero_add] at hrm
    have hmR : ((restMass28Loop restP 0 : ℕ) : ℝ) ≤ (b.restMassHi : ℝ) := by exact_mod_cast hmass
    exact hrm.trans (div_le_div_of_nonneg_right hmR S28_real_pos.le)
  · unfold oddPrimeBinSurvival
    rw [hbin, ← hps.2]
    have hsv := surv28Loop_sound ps S28Nat hps.1 hall3
    have hS28_eq : ((S28Nat : ℕ) : ℝ) = (S28 : ℝ) := by unfold S28Nat S28; norm_num
    rw [hS28_eq, div_self S28_real_pos.ne', one_mul] at hsv
    have hsR : (b.survLo18 : ℝ) ≤ ((surv28Loop ps S28Nat : ℕ) : ℝ) := by exact_mod_cast hsurv
    exact (div_le_div_of_nonneg_right hsR S28_real_pos.le).trans hsv

private lemma bins18_small_valid_of_range {stepInv stride n : ℕ}
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16) (hn : n * stride ≤ 160)
    (hchk : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) stepInv stride n 1 = true) :
    ∀ j, 1 ≤ j → j ≤ n → PrimeBin18Valid stepInv j (bins18For stepInv j) := by
  intro j hj1 hjn
  have hb := checkSmallRange_spec (segPrimeMask 1 SMALL_MASK_W) stepInv stride n 1 hchk j hj1 (by lia)
  exact checkSmallBin_sound hs hprod (by nlinarith) hb

/-! ## Section 2: Regime 2 Soundness (`Bins18MassCore` + `Bins18U19Check`, `146` bins) -/

/-! ### 2A: Exact Binary-Tree Scanner Soundness (`j16 ≤ 245`) -/

private lemma scanExactTree_sound :
    ∀ (d L pm acc : ℕ), 1 ≤ L → pm < 2 ^ (2 ^ d) →
      (acc : ℝ) / (P36 : ℝ) +
        ∑ k ∈ (Finset.range (2 ^ d)).filter (fun k => pm.testBit k),
          (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) ≤
      (scanExactTree d L pm acc : ℝ) / (P36 : ℝ)
  | 0, L, pm, acc, hL1, hpm => by
    have hP36_pos : (0 : ℝ) < (P36 : ℝ) := by unfold P36; norm_num
    unfold scanExactTree
    by_cases h0 : pm = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true,
        Finset.filter_false, Finset.sum_empty, add_zero, le_refl]
    · have hpm1 : pm = 1 := by norm_num at hpm; lia
      subst hpm1
      simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        pow_zero, Finset.range_one]
      have hflt : ({0} : Finset ℕ).filter (fun k => (1 : ℕ).testBit k) = {0} := by decide
      rw [hflt, Finset.sum_singleton, Nat.add_zero]
      have hcd := le_ceilDivNat_real P36 (2 * L) (by lia)
      have h2L_pos : (0 : ℝ) < 2 * (L : ℝ) := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        linarith
      have hterm : (1 : ℝ) / (2 * (L : ℝ)) ≤ (ceilDivNat P36 (2 * L) : ℝ) / (P36 : ℝ) := by
        rw [div_le_div_iff₀ h2L_pos hP36_pos, one_mul]
        rw [div_le_iff₀ (by exact_mod_cast h2L_pos)] at hcd
        push_cast at hcd
        linarith
      have hadd : ((acc + ceilDivNat P36 (2 * L) : ℕ) : ℝ) / (P36 : ℝ) =
          (acc : ℝ) / (P36 : ℝ) + (ceilDivNat P36 (2 * L) : ℝ) / (P36 : ℝ) := by
        push_cast; ring
      linarith
  | d + 1, L, pm, acc, hL1, hpm => by
    unfold scanExactTree
    by_cases h0 : pm = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true,
        Finset.filter_false, Finset.sum_empty, add_zero, le_refl]
    · have h0b : (pm == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      set half := 1 <<< d
      have hhalf : half = 2 ^ d := by dsimp [half]; rw [Nat.shiftLeft_eq, one_mul]
      set mask := (1 <<< half) - 1
      have hmask : mask = 2 ^ half - 1 := by dsimp [mask]; rw [Nat.shiftLeft_eq, one_mul]
      have hlo_lt : pm &&& mask < 2 ^ (2 ^ d) := by
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod, hhalf]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hhi_lt : pm >>> half < 2 ^ (2 ^ d) := by
        rw [Nat.shiftRight_eq_div_pow, hhalf]
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, ← two_mul, ← pow_succ']
        exact hpm
      have h1 := scanExactTree_sound d L (pm &&& mask) acc hL1 hlo_lt
      have h2 := scanExactTree_sound d (L + half) (pm >>> half)
        (scanExactTree d L (pm &&& mask) acc) (by lia) hhi_lt
      have hsplit :
          ∑ k ∈ (Finset.range (2 ^ (d + 1))).filter (fun k => pm.testBit k),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) =
          (∑ k ∈ (Finset.range (2 ^ d)).filter (fun k => (pm &&& mask).testBit k),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ))) +
          (∑ k ∈ (Finset.range (2 ^ d)).filter (fun k => (pm >>> half).testBit k),
            (1 : ℝ) / (2 * (((L + half) + k : ℕ) : ℝ))) := by
        simp only [Finset.sum_filter]
        rw [pow_succ', two_mul, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkd : k < 2 ^ d := Finset.mem_range.mp hk
          rw [Nat.testBit_and, hmask, Nat.testBit_two_pow_sub_one, hhalf,
            decide_eq_true hkd, Bool.and_true]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.testBit_shiftRight, hhalf, Nat.add_assoc]
      linarith

private lemma evalExactMassSeg_sound {L0 W : ℕ}
    (hL0 : 1 ≤ L0) (hW : W ≤ SEG_W_EXACT18) (hhi : 2 * (L0 + W) ≤ 13368 * 13368) :
    ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / (2 * (i : ℝ)) ≤
      (evalExactMassSeg L0 W : ℝ) / (P36 : ℝ) := by
  have hmask := segPrimeMask_spec hL0 hhi
  have hW16 : W ≤ 2 ^ 16 := by unfold SEG_W_EXACT18 at hW; lia
  have hlt : segPrimeMask L0 W < 2 ^ (2 ^ 16) :=
    lt_of_lt_of_le hmask.1 (Nat.pow_le_pow_right (by decide) hW16)
  have hscan := scanExactTree_sound 16 L0 (segPrimeMask L0 W) 0 hL0 hlt
  simp only [Nat.cast_zero, zero_div, zero_add] at hscan
  have heq : ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / (2 * (i : ℝ)) =
      ∑ k ∈ (Finset.range (2 ^ 16)).filter (fun k => (segPrimeMask L0 W).testBit k),
        (1 : ℝ) / (2 * ((L0 + k : ℕ) : ℝ)) := by
    have himg : oddPrimesIdx L0 (L0 + W) =
        ((Finset.range (2 ^ 16)).filter (fun k => (segPrimeMask L0 W).testBit k)).image (L0 + ·) := by
      ext i
      simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hi1, hi2⟩, hpr⟩
        refine ⟨i - L0, ⟨by lia, ?_⟩, by lia⟩
        rw [hmask.2 (i - L0) (by lia), show L0 + (i - L0) = i by lia]
        exact decide_eq_true hpr
      · rintro ⟨k, ⟨hk16, htb⟩, rfl⟩
        have hkW : k < W := by
          by_contra hge
          have hzero : (segPrimeMask L0 W).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask.1 (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [hzero] at htb; cases htb
        rw [hmask.2 k hkW, decide_eq_true_eq] at htb
        exact ⟨⟨by lia, by lia⟩, htb⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h => by lia)]
  rw [heq]; exact hscan

private lemma runExactMassSegs_sound :
    ∀ (fuel L L1 acc : ℕ), 1 ≤ L → 2 * L1 ≤ 13368 * 13368 →
      (L1 - L) ≤ fuel * SEG_W_EXACT18 →
      (acc : ℝ) / (P36 : ℝ) + ∑ i ∈ oddPrimesIdx L L1, (1 : ℝ) / (2 * (i : ℝ)) ≤
        (runExactMassSegs fuel L L1 acc : ℝ) / (P36 : ℝ)
  | 0, L, L1, acc, _, _, hfuel => by
    have hle : L1 ≤ L := by lia
    have hemp : oddPrimesIdx L L1 = ∅ := by
      ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
    simp [runExactMassSegs, hemp]
  | fuel + 1, L, L1, acc, hL1, hhi, hfuel => by
    unfold runExactMassSegs
    by_cases hle : L1 ≤ L
    · simp only [hle, ↓reduceIte]
      have hemp : oddPrimesIdx L L1 = ∅ := by
        ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
      simp [hemp]
    · simp only [hle, ↓reduceIte]
      set W := min SEG_W_EXACT18 (L1 - L)
      have hW_le : W ≤ SEG_W_EXACT18 := Nat.min_le_left _ _
      have hW_sub : W ≤ L1 - L := Nat.min_le_right _ _
      have hLW_le : L + W ≤ L1 := by lia
      have hseg := evalExactMassSeg_sound hL1 hW_le (by lia)
      have hfuel' : L1 - (L + W) ≤ fuel * SEG_W_EXACT18 := by
        dsimp only [W]
        by_cases hmin : SEG_W_EXACT18 ≤ L1 - L
        · rw [Nat.min_eq_left hmin, Nat.sub_add_eq]
          rw [Nat.succ_mul] at hfuel
          exact Nat.sub_le_of_le_add hfuel
        · rw [Nat.min_eq_right (Nat.le_of_not_ge hmin),
            Nat.add_sub_of_le (Nat.le_of_not_ge hle), Nat.sub_self]
          exact Nat.zero_le _
      have hih := runExactMassSegs_sound fuel (L + W) L1 (acc + evalExactMassSeg L W)
        (hL1.trans (Nat.le_add_right L W)) hhi hfuel'
      have hu := oddPrimesIdx_union_disj (Nat.le_add_right L W) hLW_le
      rw [hu.1, Finset.sum_union hu.2]
      have hadd : ((acc + evalExactMassSeg L W : ℕ) : ℝ) / (P36 : ℝ) =
          (acc : ℝ) / (P36 : ℝ) + (evalExactMassSeg L W : ℝ) / (P36 : ℝ) := by
        push_cast; ring
      linarith

/-! ### 2B: Wide-SWAR Lane Packing, `pop16Wide`, `wideMom16`, `foldK`, and `sumChunksTree` -/

private def packLanes (w n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range n, f ℓ * 2 ^ (w * ℓ)

private lemma packLanes_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ ℓ < n, f ℓ < 2 ^ w) :
    packLanes w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [packLanes]
  | succ n ih =>
    unfold packLanes
    rw [Finset.sum_range_succ]
    have h1 : packLanes w n f < 2 ^ (w * n) := ih (fun ℓ hℓ => hf ℓ (Nat.lt_succ_of_lt hℓ))
    have h2 : f n ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt (hf n (Nat.lt_succ_self n))
    have h3 : (2 ^ w - 1) * 2 ^ (w * n) + 2 ^ (w * n) = 2 ^ (w * (n + 1)) := by
      have hpos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
      calc (2 ^ w - 1) * 2 ^ (w * n) + 2 ^ (w * n)
          = (2 ^ w - 1 + 1) * 2 ^ (w * n) := by rw [Nat.add_mul, one_mul]
        _ = 2 ^ w * 2 ^ (w * n) := by rw [Nat.sub_add_cancel hpos]
        _ = 2 ^ (w * (n + 1)) := by rw [← pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h4 : f n * 2 ^ (w * n) ≤ (2 ^ w - 1) * 2 ^ (w * n) := Nat.mul_le_mul_right _ h2
    unfold packLanes at h1
    lia

private lemma packLanes_testBit {w n : ℕ} {f : ℕ → ℕ} (hw : 0 < w)
    (hf : ∀ ℓ < n, f ℓ < 2 ^ w) (k : ℕ) :
    (packLanes w n f).testBit k = if k / w < n then (f (k / w)).testBit (k % w) else false := by
  induction n generalizing k with
  | zero => simp [packLanes]
  | succ n ih =>
    have hf' : ∀ ℓ < n, f ℓ < 2 ^ w := fun ℓ hℓ => hf ℓ (Nat.lt_succ_of_lt hℓ)
    have hlow : packLanes w n f < 2 ^ (w * n) := packLanes_lt hf'
    have hsum : packLanes w (n + 1) f = packLanes w n f + f n * 2 ^ (w * n) := by
      unfold packLanes; rw [Finset.sum_range_succ]
    rw [hsum, add_comm, mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlow]
    by_cases hlt : k < w * n
    · have hdiv : k / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
      have hdiv1 : k / w < n + 1 := Nat.lt_succ_of_lt hdiv
      simp only [hlt, ↓reduceIte]
      rw [ih hf' k]
      simp only [hdiv, hdiv1, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      have hge : n ≤ k / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm]; lia)
      by_cases heq : k / w = n
      · rw [heq]
        simp only [Nat.lt_succ_self, ↓reduceIte]
        have hrem : k - w * n = k % w := by
          have := Nat.div_add_mod k w
          rw [heq] at this; lia
        rw [hrem]
      · have hnot : ¬ (k / w < n + 1) := by lia
        simp only [hnot, ↓reduceIte]
        have hge2 : w ≤ k - w * n := by
          have h1 : n + 1 ≤ k / w := by lia
          have h2 := (Nat.le_div_iff_mul_le hw).mp h1
          rw [Nat.succ_mul] at h2; lia
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (hf n (Nat.lt_succ_self n)) (Nat.pow_le_pow_right (by decide) hge2))

private lemma packLanes_eq_self {w n x : ℕ} (hw : 0 < w) (hx : x < 2 ^ (w * n)) :
    x = packLanes w n (fun ℓ => (x >>> (w * ℓ)) % 2 ^ w) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [packLanes_testBit hw (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos w))]
  by_cases hlt : k / w < n
  · simp only [hlt, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have hrem : k % w < w := Nat.mod_lt k hw
    simp only [decide_eq_true hrem, Bool.true_and]
    rw [Nat.div_add_mod k w]
  · simp only [hlt, ↓reduceIte]
    have hge : w * n ≤ k := by
      have : n ≤ k / w := Nat.le_of_not_lt hlt
      have := (Nat.le_div_iff_mul_le hw).mp this
      rw [mul_comm] at this; exact this
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))

private lemma repW_eq_packLanes {w n pat : ℕ} (hw : 0 < w) :
    repW w n pat = packLanes w n (fun _ => pat) := by
  unfold repW packLanes
  dsimp only
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul, ← Finset.mul_sum]
  congr 1
  have hgeom : (2 ^ w - 1) * (∑ ℓ ∈ Finset.range n, 2 ^ (w * ℓ)) = 2 ^ (w * n) - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      have h1 : (2 ^ w - 1) * 2 ^ (w * n) = 2 ^ (w * (n + 1)) - 2 ^ (w * n) := by
        rw [Nat.sub_mul, one_mul, Nat.mul_add, Nat.mul_one, pow_add, mul_comm (2 ^ (w * n))]
      rw [h1]
      have hpos1 : 1 ≤ 2 ^ (w * n) := Nat.two_pow_pos _
      have hpos2 : 2 ^ (w * n) ≤ 2 ^ (w * (n + 1)) :=
        Nat.pow_le_pow_right (by decide) (by lia)
      lia
  have hpos : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := Nat.le_self_pow hw.ne' 2
    lia
  rw [← hgeom, Nat.mul_div_cancel_left _ hpos]

private lemma packLanes_add (w n : ℕ) (f g : ℕ → ℕ) :
    packLanes w n f + packLanes w n g = packLanes w n (fun ℓ => f ℓ + g ℓ) := by
  unfold packLanes; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => by rw [Nat.add_mul]

private lemma packLanes_mul_const (w n c : ℕ) (f : ℕ → ℕ) :
    c * packLanes w n f = packLanes w n (fun ℓ => c * f ℓ) := by
  unfold packLanes; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => by rw [Nat.mul_assoc]

private lemma packLanes_sub {w n : ℕ} {f g : ℕ → ℕ} (hle : ∀ ℓ < n, g ℓ ≤ f ℓ) :
    packLanes w n f - packLanes w n g = packLanes w n (fun ℓ => f ℓ - g ℓ) := by
  apply Nat.sub_eq_of_eq_add
  rw [packLanes_add]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  dsimp only
  rw [Nat.sub_add_cancel (hle ℓ (Finset.mem_range.mp hℓ))]

private lemma packLanes_land {w n : ℕ} {f g : ℕ → ℕ} (hw : 0 < w)
    (hf : ∀ ℓ < n, f ℓ < 2 ^ w) (hg : ∀ ℓ < n, g ℓ < 2 ^ w) :
    packLanes w n f &&& packLanes w n g = packLanes w n (fun ℓ => f ℓ &&& g ℓ) := by
  have hfg : ∀ ℓ < n, f ℓ &&& g ℓ < 2 ^ w := fun ℓ hℓ =>
    Nat.and_lt_two_pow (f ℓ) (hg ℓ hℓ)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, packLanes_testBit hw hf, packLanes_testBit hw hg, packLanes_testBit hw hfg]
  by_cases hlt : k / w < n
  · simp only [hlt, ↓reduceIte, Nat.testBit_and]
  · simp only [hlt, ↓reduceIte, Bool.and_self]

private lemma packLanes_shift_eq {w n s : ℕ} {f : ℕ → ℕ}
    (hs0 : 0 < s) (hsw : s < w) (hf : ∀ ℓ < n, f ℓ < 2 ^ w) :
    packLanes w n f >>> s =
      packLanes w n (fun ℓ => f ℓ / 2 ^ s + if ℓ + 1 < n then (f (ℓ + 1) % 2 ^ s) * 2 ^ (w - s) else 0) := by
  set g : ℕ → ℕ := fun ℓ => f ℓ / 2 ^ s + if ℓ + 1 < n then (f (ℓ + 1) % 2 ^ s) * 2 ^ (w - s) else 0
  have hg : ∀ ℓ < n, g ℓ < 2 ^ w := by
    intro ℓ hℓ
    dsimp [g]
    have h1 : f ℓ / 2 ^ s < 2 ^ (w - s) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← pow_add, Nat.sub_add_cancel hsw.le]
      exact hf ℓ hℓ
    split_ifs with hlt
    · have h2 : f (ℓ + 1) % 2 ^ s ≤ 2 ^ s - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos s))
      have h3 : (2 ^ s - 1) * 2 ^ (w - s) + 2 ^ (w - s) = 2 ^ w := by
        calc (2 ^ s - 1) * 2 ^ (w - s) + 2 ^ (w - s)
            = (2 ^ s - 1 + 1) * 2 ^ (w - s) := by rw [Nat.add_mul, one_mul]
          _ = 2 ^ s * 2 ^ (w - s) := by rw [Nat.sub_add_cancel (Nat.two_pow_pos s)]
          _ = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le hsw.le]
      have h4 : (f (ℓ + 1) % 2 ^ s) * 2 ^ (w - s) ≤ (2 ^ s - 1) * 2 ^ (w - s) :=
        Nat.mul_le_mul_right _ h2
      lia
    · exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by lia))
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, packLanes_testBit (by lia) hf, packLanes_testBit (by lia) hg]
  set ℓ := k / w
  set r := k % w
  have hr : r < w := Nat.mod_lt k (by lia)
  have hk_eq : w * ℓ + r = k := by
    dsimp [ℓ, r]; exact Nat.div_add_mod k w
  by_cases hlt : ℓ < n
  · simp only [hlt, ↓reduceIte]
    by_cases hrs : r + s < w
    · have hdiv : (s + k) / w = ℓ := by
        rw [← hk_eq, show s + (w * ℓ + r) = w * ℓ + (r + s) by lia]
        rw [Nat.mul_add_div (by lia), Nat.div_eq_of_lt hrs, Nat.add_zero]
      have hmod : (s + k) % w = r + s := by
        rw [← hk_eq, show s + (w * ℓ + r) = w * ℓ + (r + s) by lia]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrs]
      rw [hdiv, hmod]
      simp only [hlt, ↓reduceIte]
      have h1 : f ℓ / 2 ^ s < 2 ^ (w - s) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← pow_add, Nat.sub_add_cancel hsw.le]
        exact hf ℓ hlt
      dsimp [g]
      split_ifs with hlt2
      · rw [add_comm (f ℓ / 2 ^ s), mul_comm (f (ℓ + 1) % 2 ^ s) (2 ^ (w - s)),
          Nat.testBit_two_pow_mul_add _ h1]
        simp only [show r < w - s by lia, ↓reduceIte, Nat.testBit_div_two_pow]
      · rw [Nat.add_zero, Nat.testBit_div_two_pow]
    · have hdiv : (s + k) / w = ℓ + 1 := by
        rw [← hk_eq, show s + (w * ℓ + r) = w * (ℓ + 1) + (r + s - w) by rw [Nat.mul_add, Nat.mul_one]; lia]
        rw [Nat.mul_add_div (by lia), Nat.div_eq_of_lt (by lia : r + s - w < w), Nat.add_zero]
      have hmod : (s + k) % w = r + s - w := by
        rw [← hk_eq, show s + (w * ℓ + r) = w * (ℓ + 1) + (r + s - w) by rw [Nat.mul_add, Nat.mul_one]; lia]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by lia : r + s - w < w)]
      rw [hdiv, hmod]
      have h1 : f ℓ / 2 ^ s < 2 ^ (w - s) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← pow_add, Nat.sub_add_cancel hsw.le]
        exact hf ℓ hlt
      dsimp [g]
      by_cases hlt2 : ℓ + 1 < n
      · simp only [hlt2, ↓reduceIte]
        rw [add_comm (f ℓ / 2 ^ s), mul_comm (f (ℓ + 1) % 2 ^ s) (2 ^ (w - s)),
          Nat.testBit_two_pow_mul_add _ h1]
        simp only [show ¬ (r < w - s) by lia, ↓reduceIte, Nat.testBit_mod_two_pow,
          decide_eq_true (by lia : r - (w - s) < s), Bool.true_and]
        congr 1; lia
      · simp only [hlt2, ↓reduceIte, Nat.add_zero]
        exact (Nat.testBit_lt_two_pow
          (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by lia : w - s ≤ r)))).symm
  · simp only [hlt, ↓reduceIte]
    have hnot : ¬ ((s + k) / w < n) := by
      have h1 : k / w ≤ (s + k) / w := Nat.div_le_div_right (by lia)
      lia
    simp only [hnot, ↓reduceIte]

private def pop16Local (x : ℕ) : ℕ :=
  let x1 := x - ((x >>> 1) &&& 0x5555)
  let x2 := (x1 &&& 0x3333) + ((x1 >>> 2) &&& 0x3333)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0f0f
  (x3 + (x3 >>> 8)) &&& 0x00ff

private def pop4Local (z : ℕ) : ℕ :=
  let z1 := z - ((z >>> 1) &&& 0x5)
  (z1 &&& 0x3) + ((z1 >>> 2) &&& 0x3)

private lemma pop4Local_eq : ∀ z < 16, pop4Local z = bitCount 4 z := by
  decide

private lemma pop16Local_eq {x : ℕ} (hx : x < 2 ^ 16) : pop16Local x = bitCount 16 x := by
  set a0 := x % 16
  set a1 := (x / 16) % 16
  set a2 := (x / 256) % 16
  set a3 := (x / 4096) % 16
  have hx_eq : x = a0 + 16 * a1 + 256 * a2 + 4096 * a3 := by dsimp [a0, a1, a2, a3]; lia
  have hlt0 : a0 < 16 := Nat.mod_lt _ (by decide)
  have hlt1 : a1 < 16 := Nat.mod_lt _ (by decide)
  have hlt2 : a2 < 16 := Nat.mod_lt _ (by decide)
  have hlt3 : a3 < 16 := Nat.mod_lt _ (by decide)
  have hpack : x = packLanes 4 4 (fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) := by
    unfold packLanes
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num; lia
  have hf4 : ∀ ℓ < 4, (match ℓ with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) < 2 ^ 4 := by
    intro ℓ hℓ; rcases (by lia : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl <;> simpa
  have h55 : (0x5555 : ℕ) = packLanes 4 4 (fun _ => 0x5) := by decide
  have h33 : (0x3333 : ℕ) = packLanes 4 4 (fun _ => 0x3) := by decide
  -- Compute x1, x2 in 4-bit lanes directly via packLanes 4 4!
  set f : ℕ → ℕ := fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
  have hx1_lane : x - ((x >>> 1) &&& 0x5555) =
      packLanes 4 4 (fun ℓ => f ℓ - ((f ℓ >>> 1) &&& 0x5)) := by
    rw [hpack, packLanes_shift_eq (by decide) (by decide) hf4, h55]
    rw [packLanes_land (by decide) (fun ℓ hℓ => by
      have h1 := hf4 ℓ hℓ
      split_ifs with hlt
      · have h2 := hf4 (ℓ + 1) hlt; lia
      · lia) (fun _ _ => by decide)]
    have hland_eq : (fun ℓ =>
        (f ℓ / 2 ^ 1 + if ℓ + 1 < 4 then f (ℓ + 1) % 2 ^ 1 * 2 ^ (4 - 1) else 0) &&& 0x5) =
        (fun ℓ => (f ℓ >>> 1) &&& 0x5) := by
      funext ℓ
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hk : (0x5 : ℕ).testBit k = true
      · have hk3 : k < 3 := by
          by_contra hge
          have : (0x5 : ℕ).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x5 < 2 ^ 3)
              (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [this] at hk; cases hk
        rw [hk, Bool.and_true, Bool.and_true]
        by_cases hlt : ℓ < 4
        · have h1 : f ℓ / 2 ^ 1 < 2 ^ 3 := by have := hf4 ℓ hlt; lia
          split_ifs
          · rw [add_comm (f ℓ / 2 ^ 1), mul_comm _ (2 ^ 3), Nat.testBit_two_pow_mul_add _ h1]
            simp only [hk3, ↓reduceIte, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
          · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
        · have hf0 : f ℓ = a3 := by dsimp [f]; rcases ℓ with _ | _ | _ | _ | _ <;> simp at hlt ⊢
          have h1 : f ℓ / 2 ^ 1 < 2 ^ 3 := by rw [hf0]; lia
          split_ifs
          · lia
          · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
      · have hkf : (0x5 : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
        rw [hkf, Bool.and_false, Bool.and_false]
    rw [hland_eq]
    refine packLanes_sub fun ℓ hℓ => ?_
    have : ∀ z < 16, (z >>> 1) &&& 0x5 ≤ z := by decide
    exact this (f ℓ) (hf4 ℓ hℓ)
  set g : ℕ → ℕ := fun ℓ => f ℓ - ((f ℓ >>> 1) &&& 0x5)
  have hg4 : ∀ ℓ < 4, g ℓ < 2 ^ 4 := fun ℓ hℓ => lt_of_le_of_lt (Nat.sub_le _ _) (hf4 ℓ hℓ)
  have hx2_lane : ((x - ((x >>> 1) &&& 0x5555)) &&& 0x3333) +
      (((x - ((x >>> 1) &&& 0x5555)) >>> 2) &&& 0x3333) =
      packLanes 4 4 (fun ℓ => pop4Local (f ℓ)) := by
    rw [hx1_lane, h33, packLanes_land (by decide) hg4 (fun _ _ => by decide),
      packLanes_shift_eq (by decide) (by decide) hg4,
      packLanes_land (by decide) (fun ℓ hℓ => by
        have h1 := hg4 ℓ hℓ
        split_ifs with hlt
        · have h2 := hg4 (ℓ + 1) hlt; lia
        · lia) (fun _ _ => by decide),
      packLanes_add]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    dsimp only
    congr 1
    have hℓ4 : ℓ < 4 := Finset.mem_range.mp hℓ
    unfold pop4Local
    change (g ℓ &&& 0x3) + _ = (g ℓ &&& 0x3) + ((g ℓ >>> 2) &&& 0x3)
    congr 1
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : (0x3 : ℕ).testBit k = true
    · have hk2 : k < 2 := by
        by_contra hge
        have : (0x3 : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x3 < 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by lia)))
        rw [this] at hk; cases hk
      rw [hk, Bool.and_true, Bool.and_true]
      have h1 : g ℓ / 2 ^ 2 < 2 ^ 2 := by have := hg4 ℓ hℓ4; lia
      split_ifs
      · rw [add_comm (g ℓ / 2 ^ 2), mul_comm _ (2 ^ 2), Nat.testBit_two_pow_mul_add _ h1]
        simp only [hk2, ↓reduceIte, Nat.testBit_div_two_pow, show 2 + k = k + 2 by lia]
      · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 2 + k = k + 2 by lia]
    · have hkf : (0x3 : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
      rw [hkf, Bool.and_false, Bool.and_false]
  -- Finish steps 3 & 4 directly on the 4 nibbles p0, p1, p2, p3 <= 4!
  have hp4_le : ∀ z < 16, pop4Local z ≤ 4 := by decide
  set p0 := pop4Local a0; set p1 := pop4Local a1; set p2 := pop4Local a2; set p3 := pop4Local a3
  have hp0 : p0 ≤ 4 := hp4_le a0 hlt0
  have hp1 : p1 ≤ 4 := hp4_le a1 hlt1
  have hp2 : p2 ≤ 4 := hp4_le a2 hlt2
  have hp3 : p3 ≤ 4 := hp4_le a3 hlt3
  have hx2_val : ((x - ((x >>> 1) &&& 0x5555)) &&& 0x3333) +
      (((x - ((x >>> 1) &&& 0x5555)) >>> 2) &&& 0x3333) =
      p0 + 16 * p1 + 256 * p2 + 4096 * p3 := by
    rw [hx2_lane]; unfold packLanes
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp [f, p0, p1, p2, p3]; ring
  have hstep34 : ∀ q0 q1 q2 q3 : ℕ, q0 ≤ 4 → q1 ≤ 4 → q2 ≤ 4 → q3 ≤ 4 →
      let y := q0 + 16 * q1 + 256 * q2 + 4096 * q3
      let z := (y + (y >>> 4)) &&& 0x0f0f
      (z + (z >>> 8)) &&& 0x00ff = q0 + q1 + q2 + q3 := by
    intro q0 q1 q2 q3 h0 h1 h2 h3
    dsimp only
    have hy4 : (q0 + 16 * q1 + 256 * q2 + 4096 * q3) >>> 4 = q1 + 16 * q2 + 256 * q3 := by
      rw [Nat.shiftRight_eq_div_pow]; lia
    rw [hy4]
    have hsum1 : (q0 + 16 * q1 + 256 * q2 + 4096 * q3) + (q1 + 16 * q2 + 256 * q3) =
        packLanes 4 4 (fun i => match i with | 0 => q0 + q1 | 1 => q1 + q2 | 2 => q2 + q3 | _ => q3) := by
      unfold packLanes
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num; lia
    have h0f : (0x0f0f : ℕ) = packLanes 4 4 (fun i => match i with | 0 => 0xf | 1 => 0 | 2 => 0xf | _ => 0) := by
      decide
    rw [hsum1, h0f, packLanes_land (by decide) (fun ℓ hℓ => by
      rcases (by lia : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl <;> lia)
      (fun ℓ hℓ => by rcases (by lia : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl <;> decide)]
    have hz_val : packLanes 4 4 (fun ℓ =>
        (match ℓ with | 0 => q0 + q1 | 1 => q1 + q2 | 2 => q2 + q3 | _ => q3) &&&
        (match ℓ with | 0 => 0xf | 1 => 0 | 2 => 0xf | _ => 0)) =
        (q0 + q1) + 256 * (q2 + q3) := by
      unfold packLanes
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have ha : (q0 + q1) &&& 0xf = q0 + q1 := by
        rw [show (0xf : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by lia)]
      have hc : (q2 + q3) &&& 0xf = q2 + q3 := by
        rw [show (0xf : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by lia)]
      simp only [Nat.and_zero, ha, hc]
      ring
    rw [hz_val]
    have hz8 : ((q0 + q1) + 256 * (q2 + q3)) >>> 8 = q2 + q3 := by
      rw [Nat.shiftRight_eq_div_pow]; lia
    rw [hz8, show (0x00ff : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have : ((q0 + q1) + 256 * (q2 + q3) + (q2 + q3)) % 2 ^ 8 = q0 + q1 + q2 + q3 := by
      rw [show (q0 + q1) + 256 * (q2 + q3) + (q2 + q3) = (q0 + q1 + q2 + q3) + 2 ^ 8 * (q2 + q3) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]
    exact this
  have hpop_eq : pop16Local x = p0 + p1 + p2 + p3 := by
    unfold pop16Local; dsimp only; rw [hx2_val]; exact hstep34 p0 p1 p2 p3 hp0 hp1 hp2 hp3
  rw [hpop_eq]
  dsimp [p0, p1, p2, p3]
  rw [pop4Local_eq a0 hlt0, pop4Local_eq a1 hlt1, pop4Local_eq a2 hlt2, pop4Local_eq a3 hlt3]
  have hbc : bitCount 16 x = bitCount 4 a0 + bitCount 4 a1 + bitCount 4 a2 + bitCount 4 a3 := by
    unfold bitCount
    have hsplit : ∀ k < 16, x.testBit k =
        if k < 4 then a0.testBit k
        else if k < 8 then a1.testBit (k - 4)
        else if k < 12 then a2.testBit (k - 8)
        else a3.testBit (k - 12) := by
      intro k hk
      rw [hpack, packLanes_testBit (by decide) hf4 k]
      have hk4 : k / 4 < 4 := by lia
      simp only [hk4, ↓reduceIte]
      by_cases h0 : k < 4
      · have hd : k / 4 = 0 := by lia
        have hm : k % 4 = k := by lia
        simp only [h0, ↓reduceIte, hd, hm]
      · by_cases h1 : k < 8
        · have hd : k / 4 = 1 := by lia
          have hm : k % 4 = k - 4 := by lia
          simp only [h0, h1, ↓reduceIte, hd, hm]
        · by_cases h2 : k < 12
          · have hd : k / 4 = 2 := by lia
            have hm : k % 4 = k - 8 := by lia
            simp only [h0, h1, h2, ↓reduceIte, hd, hm]
          · have hd : k / 4 = 3 := by lia
            have hm : k % 4 = k - 12 := by lia
            simp only [h0, h1, h2, ↓reduceIte, hd, hm]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    repeat rw [hsplit _ (by decide)]
    simp only [show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide,
      show (2 : ℕ) < 4 by decide, show (3 : ℕ) < 4 by decide,
      show ¬ ((4 : ℕ) < 4) by decide, show (4 : ℕ) < 8 by decide,
      show ¬ ((5 : ℕ) < 4) by decide, show (5 : ℕ) < 8 by decide,
      show ¬ ((6 : ℕ) < 4) by decide, show (6 : ℕ) < 8 by decide,
      show ¬ ((7 : ℕ) < 4) by decide, show (7 : ℕ) < 8 by decide,
      show ¬ ((8 : ℕ) < 4) by decide, show ¬ ((8 : ℕ) < 8) by decide, show (8 : ℕ) < 12 by decide,
      show ¬ ((9 : ℕ) < 4) by decide, show ¬ ((9 : ℕ) < 8) by decide, show (9 : ℕ) < 12 by decide,
      show ¬ ((10 : ℕ) < 4) by decide, show ¬ ((10 : ℕ) < 8) by decide, show (10 : ℕ) < 12 by decide,
      show ¬ ((11 : ℕ) < 4) by decide, show ¬ ((11 : ℕ) < 8) by decide, show (11 : ℕ) < 12 by decide,
      show ¬ ((12 : ℕ) < 4) by decide, show ¬ ((12 : ℕ) < 8) by decide, show ¬ ((12 : ℕ) < 12) by decide,
      show ¬ ((13 : ℕ) < 4) by decide, show ¬ ((13 : ℕ) < 8) by decide, show ¬ ((13 : ℕ) < 12) by decide,
      show ¬ ((14 : ℕ) < 4) by decide, show ¬ ((14 : ℕ) < 8) by decide, show ¬ ((14 : ℕ) < 12) by decide,
      show ¬ ((15 : ℕ) < 4) by decide, show ¬ ((15 : ℕ) < 8) by decide, show ¬ ((15 : ℕ) < 12) by decide,
      ↓reduceIte]
    ring
  rw [hbc]

private lemma pop16Wide_packLanes {n : ℕ} {f : ℕ → ℕ} (hf : ∀ ℓ < n, f ℓ < 2 ^ 16) :
    pop16Wide (repW 16 n 0x5555) (repW 16 n 0x3333) (repW 16 n 0x0f0f) (repW 16 n 0x00ff)
      (packLanes 16 n f) = packLanes 16 n (fun ℓ => pop16Local (f ℓ)) := by
  have hm55 : repW 16 n 0x5555 = packLanes 16 n (fun _ => 0x5555) := repW_eq_packLanes (by decide)
  have hm33 : repW 16 n 0x3333 = packLanes 16 n (fun _ => 0x3333) := repW_eq_packLanes (by decide)
  have hm0f : repW 16 n 0x0f0f = packLanes 16 n (fun _ => 0x0f0f) := repW_eq_packLanes (by decide)
  have hm00ff : repW 16 n 0x00ff = packLanes 16 n (fun _ => 0x00ff) := repW_eq_packLanes (by decide)
  unfold pop16Wide
  dsimp only
  rw [hm55, hm33, hm0f, hm00ff]
  -- Step 1: x1 = x - ((x >>> 1) &&& m55)
  have hs1 : packLanes 16 n f - ((packLanes 16 n f >>> 1) &&& packLanes 16 n (fun _ => 0x5555)) =
      packLanes 16 n (fun ℓ => f ℓ - ((f ℓ >>> 1) &&& 0x5555)) := by
    rw [packLanes_shift_eq (by decide) (by decide) hf]
    rw [packLanes_land (by decide) (fun ℓ hℓ => by
      have h1 := hf ℓ hℓ
      split_ifs with hlt
      · have h2 := hf (ℓ + 1) hlt; lia
      · lia) (fun _ _ => by decide)]
    have hstep1_and : ∀ ℓ < n,
        (f ℓ / 2 ^ 1 + if ℓ + 1 < n then f (ℓ + 1) % 2 ^ 1 * 2 ^ (16 - 1) else 0) &&& 0x5555 =
        (f ℓ >>> 1) &&& 0x5555 := by
      intro ℓ hℓ
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hk : (0x5555 : ℕ).testBit k = true
      · have hk15 : k < 15 := by
          by_contra hge
          have : (0x5555 : ℕ).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x5555 < 2 ^ 15)
              (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [this] at hk; cases hk
        rw [hk, Bool.and_true, Bool.and_true]
        have h1 : f ℓ / 2 ^ 1 < 2 ^ 15 := by have := hf ℓ hℓ; lia
        split_ifs
        · rw [add_comm (f ℓ / 2 ^ 1), mul_comm _ (2 ^ 15), Nat.testBit_two_pow_mul_add _ h1]
          simp only [hk15, ↓reduceIte, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
        · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
      · have hkf : (0x5555 : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
        rw [hkf, Bool.and_false, Bool.and_false]
    have hland : packLanes 16 n (fun ℓ =>
        (f ℓ / 2 ^ 1 + if ℓ + 1 < n then f (ℓ + 1) % 2 ^ 1 * 2 ^ (16 - 1) else 0) &&& 0x5555) =
        packLanes 16 n (fun ℓ => (f ℓ >>> 1) &&& 0x5555) :=
      Finset.sum_congr rfl fun ℓ hℓ => by dsimp only; rw [hstep1_and ℓ (Finset.mem_range.mp hℓ)]
    rw [hland]
    refine packLanes_sub fun ℓ hℓ => ?_
    have hle1 : (f ℓ >>> 1) &&& 0x5555 ≤ f ℓ >>> 1 := Nat.and_le_left
    have hle2 : f ℓ >>> 1 ≤ f ℓ := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    exact hle1.trans hle2
  rw [hs1]
  set f1 : ℕ → ℕ := fun ℓ => f ℓ - ((f ℓ >>> 1) &&& 0x5555)
  have hf1 : ∀ ℓ < n, f1 ℓ < 2 ^ 16 := fun ℓ hℓ => lt_of_le_of_lt (Nat.sub_le _ _) (hf ℓ hℓ)
  -- Step 2: x2 = (x1 &&& m33) + ((x1 >>> 2) &&& m33)
  have hs2 : (packLanes 16 n f1 &&& packLanes 16 n (fun _ => 0x3333)) +
      ((packLanes 16 n f1 >>> 2) &&& packLanes 16 n (fun _ => 0x3333)) =
      packLanes 16 n (fun ℓ => (f1 ℓ &&& 0x3333) + ((f1 ℓ >>> 2) &&& 0x3333)) := by
    rw [packLanes_land (by decide) hf1 (fun _ _ => by decide),
      packLanes_shift_eq (by decide) (by decide) hf1,
      packLanes_land (by decide) (fun ℓ hℓ => by
        have h1 := hf1 ℓ hℓ
        split_ifs with hlt
        · have h2 := hf1 (ℓ + 1) hlt; lia
        · lia) (fun _ _ => by decide),
      packLanes_add]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓn : ℓ < n := Finset.mem_range.mp hℓ
    dsimp only
    congr 1; congr 1
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : (0x3333 : ℕ).testBit k = true
    · have hk14 : k < 14 := by
        by_contra hge
        have : (0x3333 : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x3333 < 2 ^ 14)
            (Nat.pow_le_pow_right (by decide) (by lia)))
        rw [this] at hk; cases hk
      rw [hk, Bool.and_true, Bool.and_true]
      have h1 : f1 ℓ / 2 ^ 2 < 2 ^ 14 := by have := hf1 ℓ hℓn; lia
      split_ifs
      · rw [add_comm (f1 ℓ / 2 ^ 2), mul_comm _ (2 ^ 14), Nat.testBit_two_pow_mul_add _ h1]
        simp only [hk14, ↓reduceIte, Nat.testBit_div_two_pow, show 2 + k = k + 2 by lia]
      · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 2 + k = k + 2 by lia]
    · have hkf : (0x3333 : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
      rw [hkf, Bool.and_false, Bool.and_false]
  rw [hs2]
  set f2 : ℕ → ℕ := fun ℓ => (f1 ℓ &&& 0x3333) + ((f1 ℓ >>> 2) &&& 0x3333)
  -- Each nibble of f2 ℓ is <= 6 (since x &&& 0x3333 has every nibble <= 3), so zero carry out of bit 15!
  have hf2_bd : ∀ ℓ < n, f2 ℓ ≤ 0x6666 ∧ f2 ℓ % 16 ≤ 6 := by
    intro ℓ _
    have h1 : f1 ℓ &&& 0x3333 ≤ 0x3333 := Nat.and_le_right
    have h2 : (f1 ℓ >>> 2) &&& 0x3333 ≤ 0x3333 := Nat.and_le_right
    have hm1 : (f1 ℓ &&& 0x3333) % 16 ≤ 3 := by
      have : (f1 ℓ &&& 0x3333) % 16 = (f1 ℓ &&& 0x3333) &&& 0xf := by
        rw [show (0xf : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      rw [this, Nat.and_assoc, show (0x3333 &&& 0xf : ℕ) = 3 by decide]
      exact Nat.and_le_right
    have hm2 : ((f1 ℓ >>> 2) &&& 0x3333) % 16 ≤ 3 := by
      have : ((f1 ℓ >>> 2) &&& 0x3333) % 16 = ((f1 ℓ >>> 2) &&& 0x3333) &&& 0xf := by
        rw [show (0xf : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      rw [this, Nat.and_assoc, show (0x3333 &&& 0xf : ℕ) = 3 by decide]
      exact Nat.and_le_right
    dsimp [f2]
    exact ⟨by lia, by lia⟩
  have hf2_lt : ∀ ℓ < n, f2 ℓ < 2 ^ 16 := fun ℓ hℓ => by have := (hf2_bd ℓ hℓ).1; lia
  -- Step 3: x3 = (x2 + (x2 >>> 4)) &&& m0f
  have hs3 : (packLanes 16 n f2 + (packLanes 16 n f2 >>> 4)) &&& packLanes 16 n (fun _ => 0x0f0f) =
      packLanes 16 n (fun ℓ => (f2 ℓ + (f2 ℓ >>> 4)) &&& 0x0f0f) := by
    rw [packLanes_shift_eq (by decide) (by decide) hf2_lt, packLanes_add]
    rw [packLanes_land (by decide) (fun ℓ hℓ => by
      have h1 := (hf2_bd ℓ hℓ).1
      split_ifs with hlt
      · have h2 := (hf2_bd (ℓ + 1) hlt).2; lia
      · lia) (fun _ _ => by decide)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    dsimp only
    congr 1
    have h0f_lt : (0x0f0f : ℕ) < 2 ^ 12 := by decide
    have hmod_and : ∀ a b : ℕ, (a + b * 2 ^ 12) &&& 0x0f0f = a &&& 0x0f0f := by
      intro a b
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      by_cases hk : (0x0f0f : ℕ).testBit k = true
      · have hk12 : k < 12 := by
          by_contra hge
          have : (0x0f0f : ℕ).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h0f_lt (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [this] at hk; cases hk
        rw [hk, Bool.and_true, Bool.and_true]
        have h1 : (a + b * 2 ^ 12) % 2 ^ 12 = a % 2 ^ 12 := by
          rw [mul_comm, Nat.add_mul_mod_self_left]
        have h2 : ((a + b * 2 ^ 12) % 2 ^ 12).testBit k = (a % 2 ^ 12).testBit k := by rw [h1]
        simpa only [Nat.testBit_mod_two_pow, decide_eq_true hk12, Bool.true_and] using h2
      · have hkf : (0x0f0f : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
        rw [hkf, Bool.and_false, Bool.and_false]
    split_ifs
    · rw [← Nat.add_assoc, show 16 - 4 = 12 by decide, hmod_and, Nat.shiftRight_eq_div_pow]
    · rw [Nat.add_zero, Nat.shiftRight_eq_div_pow]
  rw [hs3]
  set f3 : ℕ → ℕ := fun ℓ => (f2 ℓ + (f2 ℓ >>> 4)) &&& 0x0f0f
  have hf3_bd : ∀ ℓ < n, f3 ℓ ≤ 0x0f0f ∧ f3 ℓ % 256 ≤ 15 := by
    intro ℓ _
    have h1 : f3 ℓ ≤ 0x0f0f := Nat.and_le_right
    have hm : f3 ℓ % 256 ≤ 15 := by
      have : f3 ℓ % 256 = f3 ℓ &&& 0xff := by
        rw [show (0xff : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [f3] at this ⊢
      rw [this, Nat.and_assoc, show (0x0f0f &&& 0xff : ℕ) = 15 by decide]
      exact Nat.and_le_right
    exact ⟨h1, hm⟩
  have hf3_lt : ∀ ℓ < n, f3 ℓ < 2 ^ 16 := fun ℓ hℓ => by have := (hf3_bd ℓ hℓ).1; lia
  -- Step 4: (x3 + (x3 >>> 8)) &&& m00ff
  rw [packLanes_shift_eq (by decide) (by decide) hf3_lt, packLanes_add]
  rw [packLanes_land (by decide) (fun ℓ hℓ => by
    have h1 := (hf3_bd ℓ hℓ).1
    split_ifs with hlt
    · have h2 := (hf3_bd (ℓ + 1) hlt).2; lia
    · lia) (fun _ _ => by decide)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  dsimp only
  congr 1
  have hmod_and8 : ∀ a b : ℕ, (a + b * 2 ^ 8) &&& 0x00ff = a &&& 0x00ff := by
    intro a b
    rw [show (0x00ff : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, mul_comm, Nat.add_mul_mod_self_left]
  split_ifs
  · rw [← Nat.add_assoc, show 16 - 8 = 8 by decide, hmod_and8, show f3 ℓ / 2 ^ 8 = f3 ℓ >>> 8 by rw [Nat.shiftRight_eq_div_pow]]
    rfl
  · rw [Nat.add_zero, show f3 ℓ / 2 ^ 8 = f3 ℓ >>> 8 by rw [Nat.shiftRight_eq_div_pow]]
    rfl

private def momBit (r w pm ℓ : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w, i ^ r * (if pm.testBit (w * ℓ + i) then 1 else 0)

private lemma momBit_le_pow {r w pm ℓ : ℕ} (hw : 1 ≤ w) :
    momBit r w pm ℓ ≤ w * (w - 1) ^ r := by
  unfold momBit
  calc ∑ i ∈ Finset.range w, i ^ r * (if pm.testBit (w * ℓ + i) then 1 else 0)
      ≤ ∑ _i ∈ Finset.range w, (w - 1) ^ r := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiw : i ≤ w - 1 := by have := Finset.mem_range.mp hi; lia
        split_ifs
        · rw [mul_one]; exact Nat.pow_le_pow_left hiw r
        · rw [mul_zero]; exact Nat.zero_le _
    _ = w * (w - 1) ^ r := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma momBit_lt_two_pow {r k pm ℓ : ℕ} (hr : r ≤ 3) :
    momBit r (16 * 2 ^ k) pm ℓ < 2 ^ (16 * 2 ^ k) := by
  set w := 16 * 2 ^ k
  have hw1 : 1 ≤ w := by dsimp [w]; have := Nat.two_pow_pos k; lia
  have h1 := momBit_le_pow (r := r) (pm := pm) (ℓ := ℓ) hw1
  have h2 : (w - 1) ^ r ≤ (w - 1) ^ 3 := Nat.pow_le_pow_right (by dsimp [w]; have := Nat.two_pow_pos k; lia) hr
  have h3 : w * (w - 1) ^ 3 < w ^ 4 := by
    have hlt : (w - 1) ^ 3 < w ^ 3 := Nat.pow_lt_pow_left (by lia) (by decide)
    calc w * (w - 1) ^ 3 < w * w ^ 3 := Nat.mul_lt_mul_of_pos_left hlt (by lia)
      _ = w ^ 4 := by ring
  have h4 : w ^ 4 = 2 ^ (16 + 4 * k) := by
    dsimp [w]
    rw [mul_pow, show (16 : ℕ) ^ 4 = 2 ^ 16 by decide, ← pow_mul, ← pow_add, mul_comm k 4]
  have h5_all : ∀ m : ℕ, 16 + 4 * m ≤ 16 * 2 ^ m := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      have hp : 1 ≤ 2 ^ m := Nat.two_pow_pos m
      have h2 : 16 * 2 ^ (m + 1) = 32 * 2 ^ m := by rw [pow_succ]; ring
      lia
  have h5 : 16 + 4 * k ≤ 16 * 2 ^ k := h5_all k
  have h6 : 2 ^ (16 + 4 * k) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h5
  have hmul : w * (w - 1) ^ r ≤ w * (w - 1) ^ 3 := Nat.mul_le_mul_left w h2
  lia

private lemma local_mom16_identities (y : ℕ) :
    let b0 := bitCount 16 (y &&& 0xaaaa)
    let b1 := bitCount 16 (y &&& 0xcccc)
    let b2 := bitCount 16 (y &&& 0xf0f0)
    let b3 := bitCount 16 (y &&& 0xff00)
    let p01 := bitCount 16 ((y &&& 0xaaaa) &&& (y &&& 0xcccc))
    let p02 := bitCount 16 ((y &&& 0xaaaa) &&& (y &&& 0xf0f0))
    let p03 := bitCount 16 ((y &&& 0xaaaa) &&& (y &&& 0xff00))
    let p12 := bitCount 16 ((y &&& 0xcccc) &&& (y &&& 0xf0f0))
    let p13 := bitCount 16 ((y &&& 0xcccc) &&& (y &&& 0xff00))
    let p23 := bitCount 16 ((y &&& 0xf0f0) &&& (y &&& 0xff00))
    let t012 := bitCount 16 (((y &&& 0xaaaa) &&& (y &&& 0xcccc)) &&& (y &&& 0xf0f0))
    let t013 := bitCount 16 (((y &&& 0xaaaa) &&& (y &&& 0xcccc)) &&& (y &&& 0xff00))
    let t023 := bitCount 16 (((y &&& 0xaaaa) &&& (y &&& 0xf0f0)) &&& (y &&& 0xff00))
    let t123 := bitCount 16 (((y &&& 0xcccc) &&& (y &&& 0xf0f0)) &&& (y &&& 0xff00))
    b0 + 2 * b1 + 4 * b2 + 8 * b3 =
      (∑ i ∈ Finset.range 16, i ^ 1 * (if y.testBit i then 1 else 0)) ∧
    b0 + 4 * b1 + 16 * b2 + 64 * b3 + 4 * p01 + 8 * p02 + 16 * p03 + 16 * p12 + 32 * p13 + 64 * p23 =
      (∑ i ∈ Finset.range 16, i ^ 2 * (if y.testBit i then 1 else 0)) ∧
    b0 + 8 * b1 + 64 * b2 + 512 * b3 + 18 * p01 + 60 * p02 + 216 * p03 + 144 * p12 + 480 * p13 + 1152 * p23
      + 48 * t012 + 96 * t013 + 192 * t023 + 384 * t123 =
      (∑ i ∈ Finset.range 16, i ^ 3 * (if y.testBit i then 1 else 0)) := by
  dsimp only
  have hbit_and : ∀ (m : ℕ) (i : ℕ),
      (if (y &&& m).testBit i then 1 else 0) =
      (if m.testBit i then 1 else 0) * (if y.testBit i then 1 else 0) := by
    intro m i
    rw [Nat.testBit_and]
    cases y.testBit i <;> cases m.testBit i <;> rfl
  have hbit2 : ∀ (m1 m2 : ℕ) (i : ℕ),
      (if ((y &&& m1) &&& (y &&& m2)).testBit i then 1 else 0) =
      (if (m1 &&& m2).testBit i then 1 else 0) * (if y.testBit i then 1 else 0) := by
    intro m1 m2 i
    simp only [Nat.testBit_and]
    cases y.testBit i <;> cases m1.testBit i <;> cases m2.testBit i <;> rfl
  have hbit3 : ∀ (m1 m2 m3 : ℕ) (i : ℕ),
      (if (((y &&& m1) &&& (y &&& m2)) &&& (y &&& m3)).testBit i then 1 else 0) =
      (if (m1 &&& m2 &&& m3).testBit i then 1 else 0) * (if y.testBit i then 1 else 0) := by
    intro m1 m2 m3 i
    simp only [Nat.testBit_and]
    cases y.testBit i <;> cases m1.testBit i <;> cases m2.testBit i <;> cases m3.testBit i <;> rfl
  have hpt1 : ∀ i < 16,
      (if (0xaaaa : ℕ).testBit i then 1 else 0) +
      2 * (if (0xcccc : ℕ).testBit i then 1 else 0) +
      4 * (if (0xf0f0 : ℕ).testBit i then 1 else 0) +
      8 * (if (0xff00 : ℕ).testBit i then 1 else 0) = i ^ 1 := by decide
  have hpt2 : ∀ i < 16,
      (if (0xaaaa : ℕ).testBit i then 1 else 0) +
      4 * (if (0xcccc : ℕ).testBit i then 1 else 0) +
      16 * (if (0xf0f0 : ℕ).testBit i then 1 else 0) +
      64 * (if (0xff00 : ℕ).testBit i then 1 else 0) +
      4 * (if (0xaaaa &&& 0xcccc : ℕ).testBit i then 1 else 0) +
      8 * (if (0xaaaa &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      16 * (if (0xaaaa &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      16 * (if (0xcccc &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      32 * (if (0xcccc &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      64 * (if (0xf0f0 &&& 0xff00 : ℕ).testBit i then 1 else 0) = i ^ 2 := by decide
  have hpt3 : ∀ i < 16,
      (if (0xaaaa : ℕ).testBit i then 1 else 0) +
      8 * (if (0xcccc : ℕ).testBit i then 1 else 0) +
      64 * (if (0xf0f0 : ℕ).testBit i then 1 else 0) +
      512 * (if (0xff00 : ℕ).testBit i then 1 else 0) +
      18 * (if (0xaaaa &&& 0xcccc : ℕ).testBit i then 1 else 0) +
      60 * (if (0xaaaa &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      216 * (if (0xaaaa &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      144 * (if (0xcccc &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      480 * (if (0xcccc &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      1152 * (if (0xf0f0 &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      48 * (if (0xaaaa &&& 0xcccc &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      96 * (if (0xaaaa &&& 0xcccc &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      192 * (if (0xaaaa &&& 0xf0f0 &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      384 * (if (0xcccc &&& 0xf0f0 &&& 0xff00 : ℕ).testBit i then 1 else 0) = i ^ 3 := by decide
  unfold bitCount
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hbit_and]
    rw [← hpt1 i (Finset.mem_range.mp hi)]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hbit_and, hbit2]
    rw [← hpt2 i (Finset.mem_range.mp hi)]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hbit_and, hbit2, hbit3]
    rw [← hpt3 i (Finset.mem_range.mp hi)]
    ring

private lemma pop16Wide_bitCount {nLanes : ℕ} {g : ℕ → ℕ}
    (hg : ∀ ℓ < nLanes, g ℓ < 2 ^ 16) :
    pop16Wide (repW 16 nLanes 0x5555) (repW 16 nLanes 0x3333)
      (repW 16 nLanes 0x0f0f) (repW 16 nLanes 0x00ff) (packLanes 16 nLanes g) =
    packLanes 16 nLanes (fun ℓ => bitCount 16 (g ℓ)) := by
  rw [pop16Wide_packLanes hg]
  refine Finset.sum_congr rfl fun ℓ hℓ => by
    dsimp only; rw [pop16Local_eq (hg ℓ (Finset.mem_range.mp hℓ))]

private lemma wideMom16_combine {nLanes : ℕ} {y : ℕ → ℕ}
    {c0 b0 b1 b2 b3 p01 p02 p03 p12 p13 p23 t012 t013 t023 t123 : ℕ}
    (hc0 : c0 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ)))
    (hb0 : b0 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xaaaa)))
    (hb1 : b1 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xcccc)))
    (hb2 : b2 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xf0f0)))
    (hb3 : b3 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xff00)))
    (hp01 : p01 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc))))
    (hp02 : p02 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0))))
    (hp03 : p03 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xff00))))
    (hp12 : p12 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0))))
    (hp13 : p13 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xff00))))
    (hp23 : p23 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xf0f0) &&& (y ℓ &&& 0xff00))))
    (ht012 : t012 = packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) &&& (y ℓ &&& 0xf0f0))))
    (ht013 : t013 = packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) &&& (y ℓ &&& 0xff00))))
    (ht023 : t023 = packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0)) &&& (y ℓ &&& 0xff00))))
    (ht123 : t123 = packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0)) &&& (y ℓ &&& 0xff00)))) :
    c0 = packLanes 16 nLanes (fun ℓ => ∑ i ∈ Finset.range 16, i ^ 0 * (if (y ℓ).testBit i then 1 else 0)) ∧
    b0 + 2 * b1 + 4 * b2 + 8 * b3 =
      packLanes 16 nLanes (fun ℓ => ∑ i ∈ Finset.range 16, i ^ 1 * (if (y ℓ).testBit i then 1 else 0)) ∧
    b0 + 4 * b1 + 16 * b2 + 64 * b3 + 4 * p01 + 8 * p02 + 16 * p03 + 16 * p12 + 32 * p13 + 64 * p23 =
      packLanes 16 nLanes (fun ℓ => ∑ i ∈ Finset.range 16, i ^ 2 * (if (y ℓ).testBit i then 1 else 0)) ∧
    b0 + 8 * b1 + 64 * b2 + 512 * b3 + 18 * p01 + 60 * p02 + 216 * p03 + 144 * p12 + 480 * p13 + 1152 * p23
      + 48 * t012 + 96 * t013 + 192 * t023 + 384 * t123 =
      packLanes 16 nLanes (fun ℓ => ∑ i ∈ Finset.range 16, i ^ 3 * (if (y ℓ).testBit i then 1 else 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc0]; unfold packLanes
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    refine congrArg (· * 2 ^ (16 * ℓ)) ?_
    unfold bitCount; refine Finset.sum_congr rfl fun i _ => by simp
  · rw [hb0, hb1, hb2, hb3]; unfold packLanes
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← (local_mom16_identities (y ℓ)).1]
    simp only [← Nat.mul_assoc, ← Nat.add_mul]
  · rw [hb0, hb1, hb2, hb3, hp01, hp02, hp03, hp12, hp13, hp23]; unfold packLanes
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← (local_mom16_identities (y ℓ)).2.1]
    simp only [← Nat.mul_assoc, ← Nat.add_mul]
  · rw [hb0, hb1, hb2, hb3, hp01, hp02, hp03, hp12, hp13, hp23, ht012, ht013, ht023, ht123]; unfold packLanes
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← (local_mom16_identities (y ℓ)).2.2]
    simp only [← Nat.mul_assoc, ← Nat.add_mul]

private lemma wideMom16_spec {nLanes pm : ℕ} (hpm : pm < 2 ^ (16 * nLanes)) :
    let m := wideMom16 nLanes pm
    m.s0 = packLanes 16 nLanes (momBit 0 16 pm) ∧
    m.s1 = packLanes 16 nLanes (momBit 1 16 pm) ∧
    m.s2 = packLanes 16 nLanes (momBit 2 16 pm) ∧
    m.s3 = packLanes 16 nLanes (momBit 3 16 pm) := by
  have h16p : (0 : ℕ) < 16 := by norm_num
  have hma : (0xaaaa : ℕ) < 2 ^ 16 := by norm_num
  have hmc : (0xcccc : ℕ) < 2 ^ 16 := by norm_num
  have hmf : (0xf0f0 : ℕ) < 2 ^ 16 := by norm_num
  have hmff : (0xff00 : ℕ) < 2 ^ 16 := by norm_num
  set y : ℕ → ℕ := fun ℓ => (pm >>> (16 * ℓ)) % 2 ^ 16
  have hy : ∀ ℓ < nLanes, y ℓ < 2 ^ 16 := fun _ _ => Nat.mod_lt _ (by norm_num)
  have hpm_pack : pm = packLanes 16 nLanes y := packLanes_eq_self h16p hpm
  have hy_bit : ∀ ℓ i, i < 16 → (y ℓ).testBit i = pm.testBit (16 * ℓ + i) := by
    intro ℓ i hi
    dsimp only [y]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight]
  have hmom_y : ∀ r, (fun ℓ => ∑ i ∈ Finset.range 16, i ^ r * (if (y ℓ).testBit i then 1 else 0)) =
      momBit r 16 pm := by
    intro r; funext ℓ; unfold momBit
    refine Finset.sum_congr rfl fun i hi => by rw [hy_bit ℓ i (Finset.mem_range.mp hi)]
  have hlt1 : ∀ (m : ℕ), m < 2 ^ 16 → ∀ ℓ < nLanes, y ℓ &&& m < 2 ^ 16 :=
    fun _ hm _ _ => Nat.and_lt_two_pow _ hm
  have hlt2 : ∀ (m1 m2 : ℕ), m2 < 2 ^ 16 → ∀ ℓ < nLanes, (y ℓ &&& m1) &&& (y ℓ &&& m2) < 2 ^ 16 :=
    fun _ _ hm2 _ _ => Nat.and_lt_two_pow _ (Nat.and_lt_two_pow _ hm2)
  have hlt3 : ∀ (m1 m2 m3 : ℕ), m3 < 2 ^ 16 → ∀ ℓ < nLanes,
      ((y ℓ &&& m1) &&& (y ℓ &&& m2)) &&& (y ℓ &&& m3) < 2 ^ 16 :=
    fun _ _ _ hm3 _ _ => Nat.and_lt_two_pow _ (Nat.and_lt_two_pow _ hm3)
  have hland_m : ∀ (m : ℕ), m < 2 ^ 16 →
      pm &&& repW 16 nLanes m = packLanes 16 nLanes (fun ℓ => y ℓ &&& m) := fun m hm => by
    rw [hpm_pack, repW_eq_packLanes h16p, packLanes_land h16p hy (fun _ _ => hm)]
  have hw0 := hland_m 0xaaaa hma
  have hw1 := hland_m 0xcccc hmc
  have hw2 := hland_m 0xf0f0 hmf
  have hw3 := hland_m 0xff00 hmff
  have hw01 : (pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xcccc) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) := by
    rw [hw0, hw1, packLanes_land h16p (hlt1 _ hma) (hlt1 _ hmc)]
  have hw02 : (pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xf0f0) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0)) := by
    rw [hw0, hw2, packLanes_land h16p (hlt1 _ hma) (hlt1 _ hmf)]
  have hw03 : (pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xff00) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xff00)) := by
    rw [hw0, hw3, packLanes_land h16p (hlt1 _ hma) (hlt1 _ hmff)]
  have hw12 : (pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xf0f0) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0)) := by
    rw [hw1, hw2, packLanes_land h16p (hlt1 _ hmc) (hlt1 _ hmf)]
  have hw13 : (pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xff00) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xff00)) := by
    rw [hw1, hw3, packLanes_land h16p (hlt1 _ hmc) (hlt1 _ hmff)]
  have hw23 : (pm &&& repW 16 nLanes 0xf0f0) &&& (pm &&& repW 16 nLanes 0xff00) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xf0f0) &&& (y ℓ &&& 0xff00)) := by
    rw [hw2, hw3, packLanes_land h16p (hlt1 _ hmf) (hlt1 _ hmff)]
  let P := pop16Wide (repW 16 nLanes 0x5555) (repW 16 nLanes 0x3333)
    (repW 16 nLanes 0x0f0f) (repW 16 nLanes 0x00ff)
  have hc0 : P pm = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ)) := by
    dsimp only [P]; rw [hpm_pack]; exact pop16Wide_bitCount hy
  have hb0 : P (pm &&& repW 16 nLanes 0xaaaa) = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xaaaa)) := by
    dsimp only [P]; rw [hw0]; exact pop16Wide_bitCount (hlt1 _ hma)
  have hb1 : P (pm &&& repW 16 nLanes 0xcccc) = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xcccc)) := by
    dsimp only [P]; rw [hw1]; exact pop16Wide_bitCount (hlt1 _ hmc)
  have hb2 : P (pm &&& repW 16 nLanes 0xf0f0) = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xf0f0)) := by
    dsimp only [P]; rw [hw2]; exact pop16Wide_bitCount (hlt1 _ hmf)
  have hb3 : P (pm &&& repW 16 nLanes 0xff00) = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xff00)) := by
    dsimp only [P]; rw [hw3]; exact pop16Wide_bitCount (hlt1 _ hmff)
  have hp01 : P ((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xcccc)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc))) := by
    dsimp only [P]; rw [hw01]; exact pop16Wide_bitCount (hlt2 _ _ hmc)
  have hp02 : P ((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xf0f0)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0))) := by
    dsimp only [P]; rw [hw02]; exact pop16Wide_bitCount (hlt2 _ _ hmf)
  have hp03 : P ((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw03]; exact pop16Wide_bitCount (hlt2 _ _ hmff)
  have hp12 : P ((pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xf0f0)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0))) := by
    dsimp only [P]; rw [hw12]; exact pop16Wide_bitCount (hlt2 _ _ hmf)
  have hp13 : P ((pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw13]; exact pop16Wide_bitCount (hlt2 _ _ hmff)
  have hp23 : P ((pm &&& repW 16 nLanes 0xf0f0) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xf0f0) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw23]; exact pop16Wide_bitCount (hlt2 _ _ hmff)
  have ht012 : P (((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xcccc)) &&& (pm &&& repW 16 nLanes 0xf0f0)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) &&& (y ℓ &&& 0xf0f0))) := by
    dsimp only [P]; rw [hw01, hw2, packLanes_land h16p (hlt2 _ _ hmc) (hlt1 _ hmf)]; exact pop16Wide_bitCount (hlt3 _ _ _ hmf)
  have ht013 : P (((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xcccc)) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw01, hw3, packLanes_land h16p (hlt2 _ _ hmc) (hlt1 _ hmff)]; exact pop16Wide_bitCount (hlt3 _ _ _ hmff)
  have ht023 : P (((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xf0f0)) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0)) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw02, hw3, packLanes_land h16p (hlt2 _ _ hmf) (hlt1 _ hmff)]; exact pop16Wide_bitCount (hlt3 _ _ _ hmff)
  have ht123 : P (((pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xf0f0)) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0)) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw12, hw3, packLanes_land h16p (hlt2 _ _ hmf) (hlt1 _ hmff)]; exact pop16Wide_bitCount (hlt3 _ _ _ hmff)
  have hcomb := wideMom16_combine hc0 hb0 hb1 hb2 hb3 hp01 hp02 hp03 hp12 hp13 hp23 ht012 ht013 ht023 ht123
  rw [hmom_y 0, hmom_y 1, hmom_y 2, hmom_y 3] at hcomb
  exact hcomb

private lemma packLanes_pair_lo_hi {w nPairs : ℕ} {g : ℕ → ℕ} (hw : 0 < w)
    (hg : ∀ ℓ < 2 * nPairs, g ℓ < 2 ^ w) :
    let loMask := repW (2 * w) nPairs ((1 <<< w) - 1)
    (packLanes w (2 * nPairs) g &&& loMask = packLanes (2 * w) nPairs (fun c => g (2 * c))) ∧
    ((packLanes w (2 * nPairs) g >>> w) &&& loMask = packLanes (2 * w) nPairs (fun c => g (2 * c + 1))) := by
  set loMask := repW (2 * w) nPairs ((1 <<< w) - 1)
  have hmask_val : (1 <<< w) - 1 = 2 ^ w - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  have hloMask_pack : loMask = packLanes (2 * w) nPairs (fun _ => 2 ^ w - 1) := by
    dsimp [loMask]; rw [hmask_val, repW_eq_packLanes (by lia)]
  have hpair_all : ∀ m : ℕ, packLanes w (2 * m) g =
      packLanes (2 * w) m (fun c => g (2 * c) + g (2 * c + 1) * 2 ^ w) := by
    intro m; unfold packLanes
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have h1 : w * (2 * m) = 2 * w * m := by ring
      have h2 : w * (2 * m + 1) = w + 2 * w * m := by ring
      rw [h1, h2, pow_add, ← mul_assoc, add_assoc, ← Nat.add_mul]
  have hpair := hpair_all nPairs
  have h2w_id : (2 ^ w - 1) * 2 ^ w + 2 ^ w = 2 ^ (2 * w) := by
    calc (2 ^ w - 1) * 2 ^ w + 2 ^ w
        = (2 ^ w - 1 + 1) * 2 ^ w := by rw [Nat.add_mul, one_mul]
      _ = 2 ^ w * 2 ^ w := by rw [Nat.sub_add_cancel (Nat.two_pow_pos w)]
      _ = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
  have hpair_lt : ∀ c < nPairs, g (2 * c) + g (2 * c + 1) * 2 ^ w < 2 ^ (2 * w) := by
    intro c hc
    have h1 := hg (2 * c) (by lia)
    have h2 : g (2 * c + 1) ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt (hg (2 * c + 1) (by lia))
    have h4 : g (2 * c + 1) * 2 ^ w ≤ (2 ^ w - 1) * 2 ^ w := Nat.mul_le_mul_right _ h2
    lia
  have hmask_lt : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by lia)
    have := Nat.two_pow_pos w; lia
  constructor
  · rw [hpair, hloMask_pack, packLanes_land (by lia) hpair_lt (fun _ _ => hmask_lt)]
    refine Finset.sum_congr rfl fun c hc => ?_
    dsimp only; congr 1
    rw [Nat.and_two_pow_sub_one_eq_mod, mul_comm (g (2 * c + 1)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hg (2 * c) (by have := Finset.mem_range.mp hc; lia))]
  · rw [hpair, packLanes_shift_eq hw (by lia : w < 2 * w) hpair_lt, hloMask_pack]
    rw [packLanes_land (by lia) (fun c hc => by
      have hdiv : (g (2 * c) + g (2 * c + 1) * 2 ^ w) / 2 ^ w = g (2 * c + 1) := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
          Nat.div_eq_of_lt (hg (2 * c) (by lia)), zero_add]
      rw [hdiv, show 2 * w - w = w by lia]
      split_ifs with hlt
      · have h2 : (g (2 * (c + 1)) + g (2 * (c + 1) + 1) * 2 ^ w) % 2 ^ w ≤ 2 ^ w - 1 :=
          Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w))
        have h4 : _ * 2 ^ w ≤ (2 ^ w - 1) * 2 ^ w := Nat.mul_le_mul_right _ h2
        have h5 := hg (2 * c + 1) (by lia)
        lia
      · exact lt_of_lt_of_le (hg (2 * c + 1) (by lia)) (Nat.pow_le_pow_right (by decide) (by lia)))
      (fun _ _ => hmask_lt)]
    refine Finset.sum_congr rfl fun c hc => ?_
    dsimp only; congr 1
    have hcn : c < nPairs := Finset.mem_range.mp hc
    have hdiv : (g (2 * c) + g (2 * c + 1) * 2 ^ w) / 2 ^ w = g (2 * c + 1) := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt (hg (2 * c) (by lia)), zero_add]
    rw [hdiv, show 2 * w - w = w by lia, Nat.and_two_pow_sub_one_eq_mod]
    split_ifs
    · rw [mul_comm _ (2 ^ w), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg (2 * c + 1) (by lia))]
    · rw [Nat.add_zero, Nat.mod_eq_of_lt (hg (2 * c + 1) (by lia))]

private lemma momBit_double (w pm c : ℕ) :
    momBit 0 (2 * w) pm c = momBit 0 w pm (2 * c) + momBit 0 w pm (2 * c + 1) ∧
    momBit 1 (2 * w) pm c = momBit 1 w pm (2 * c) + momBit 1 w pm (2 * c + 1) +
      w * momBit 0 w pm (2 * c + 1) ∧
    momBit 2 (2 * w) pm c = momBit 2 w pm (2 * c) + momBit 2 w pm (2 * c + 1) +
      (2 * w) * momBit 1 w pm (2 * c + 1) + (w * w) * momBit 0 w pm (2 * c + 1) ∧
    momBit 3 (2 * w) pm c = momBit 3 w pm (2 * c) + momBit 3 w pm (2 * c + 1) +
      (3 * w) * momBit 2 w pm (2 * c + 1) + (3 * w * w) * momBit 1 w pm (2 * c + 1) +
      (w * w * w) * momBit 0 w pm (2 * c + 1) := by
  have hsplit : ∀ r, momBit r (2 * w) pm c =
      momBit r w pm (2 * c) +
      ∑ i ∈ Finset.range w, (w + i) ^ r * (if pm.testBit (w * (2 * c + 1) + i) then 1 else 0) := by
    intro r
    unfold momBit
    rw [two_mul, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [show (w + w) * c + i = w * (2 * c) + i by ring]
    · refine Finset.sum_congr rfl fun i _ => by rw [show (w + w) * c + (w + i) = w * (2 * c + 1) + i by ring]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsplit 0]; unfold momBit; simp
  · rw [hsplit 1]; unfold momBit
    rw [add_assoc]; congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [hsplit 2]; unfold momBit
    rw [add_assoc, add_assoc]; congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [hsplit 3]; unfold momBit
    rw [add_assoc, add_assoc, add_assoc]; congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma foldK_spec (pm : ℕ) :
    ∀ (k r nLanes : ℕ) (m : WideMom),
      2 ^ k ∣ nLanes →
      m.s0 = packLanes (16 * 2 ^ r) nLanes (momBit 0 (16 * 2 ^ r) pm) →
      m.s1 = packLanes (16 * 2 ^ r) nLanes (momBit 1 (16 * 2 ^ r) pm) →
      m.s2 = packLanes (16 * 2 ^ r) nLanes (momBit 2 (16 * 2 ^ r) pm) →
      m.s3 = packLanes (16 * 2 ^ r) nLanes (momBit 3 (16 * 2 ^ r) pm) →
      let mf := foldK k (16 * 2 ^ r) nLanes m
      let w' := 16 * 2 ^ (r + k)
      let n' := nLanes / 2 ^ k
      mf.s0 = packLanes w' n' (momBit 0 w' pm) ∧
      mf.s1 = packLanes w' n' (momBit 1 w' pm) ∧
      mf.s2 = packLanes w' n' (momBit 2 w' pm) ∧
      mf.s3 = packLanes w' n' (momBit 3 w' pm)
  | 0, r, nLanes, m, _, h0, h1, h2, h3 => by
    simp [foldK, h0, h1, h2, h3]
  | k + 1, r, nLanes, m, hdvd, h0, h1, h2, h3 => by
    set w := 16 * 2 ^ r
    have hw : 0 < w := by dsimp [w]; have := Nat.two_pow_pos r; lia
    have h2dvd : 2 ∣ nLanes := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hdvd
    set nPairs := nLanes / 2
    have hn_eq : nLanes = 2 * nPairs := (Nat.mul_div_cancel' h2dvd).symm
    have hdvd' : 2 ^ k ∣ nPairs := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      dsimp [nPairs]
      rw [hq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hn_eq] at h0 h1 h2 h3
    have hp0 := packLanes_pair_lo_hi hw (fun ℓ _ => momBit_lt_two_pow (r := 0) (k := r) (by decide)) (g := momBit 0 w pm) (nPairs := nPairs)
    have hp1 := packLanes_pair_lo_hi hw (fun ℓ _ => momBit_lt_two_pow (r := 1) (k := r) (by decide)) (g := momBit 1 w pm) (nPairs := nPairs)
    have hp2 := packLanes_pair_lo_hi hw (fun ℓ _ => momBit_lt_two_pow (r := 2) (k := r) (by decide)) (g := momBit 2 w pm) (nPairs := nPairs)
    have hp3 := packLanes_pair_lo_hi hw (fun ℓ _ => momBit_lt_two_pow (r := 3) (k := r) (by decide)) (g := momBit 3 w pm) (nPairs := nPairs)
    have hstep0 : (foldStep w nPairs m).s0 = packLanes (2 * w) nPairs (momBit 0 (2 * w) pm) := by
      unfold foldStep; dsimp only; rw [h0, hp0.1, hp0.2, packLanes_add]
      refine Finset.sum_congr rfl fun c _ => by rw [(momBit_double w pm c).1]
    have hstep1 : (foldStep w nPairs m).s1 = packLanes (2 * w) nPairs (momBit 1 (2 * w) pm) := by
      unfold foldStep; dsimp only; rw [h0, h1, hp0.2, hp1.1, hp1.2, packLanes_mul_const,
        packLanes_add, packLanes_add]
      refine Finset.sum_congr rfl fun c _ => by rw [(momBit_double w pm c).2.1]
    have hstep2 : (foldStep w nPairs m).s2 = packLanes (2 * w) nPairs (momBit 2 (2 * w) pm) := by
      unfold foldStep; dsimp only; rw [h0, h1, h2, hp0.2, hp1.2, hp2.1, hp2.2,
        packLanes_mul_const, packLanes_mul_const, packLanes_add, packLanes_add, packLanes_add]
      refine Finset.sum_congr rfl fun c _ => by rw [(momBit_double w pm c).2.2.1]
    have hstep3 : (foldStep w nPairs m).s3 = packLanes (2 * w) nPairs (momBit 3 (2 * w) pm) := by
      unfold foldStep; dsimp only; rw [h0, h1, h2, h3, hp0.2, hp1.2, hp2.2, hp3.1, hp3.2,
        packLanes_mul_const, packLanes_mul_const, packLanes_mul_const,
        packLanes_add, packLanes_add, packLanes_add, packLanes_add]
      refine Finset.sum_congr rfl fun c _ => by rw [(momBit_double w pm c).2.2.2]
    have hw2 : 2 * w = 16 * 2 ^ (r + 1) := by dsimp [w]; rw [pow_succ]; ring
    rw [hw2] at hstep0 hstep1 hstep2 hstep3
    have hih := foldK_spec pm k (r + 1) nPairs (foldStep w nPairs m) hdvd' hstep0 hstep1 hstep2 hstep3
    unfold foldK
    dsimp only
    rw [hw2]
    have hrk : r + 1 + k = r + (k + 1) := by lia
    have hdiv : nPairs / 2 ^ k = nLanes / 2 ^ (k + 1) := by
      dsimp [nPairs]; rw [Nat.div_div_eq_div_mul, pow_succ']
    rwa [hrk, hdiv] at hih

private lemma left_taylor_deg3_le {d0 ch t : ℕ} (hd0 : 0 < d0) (hch : 1 ≤ ch)
    (hdom : 2 * (ch - 1) ≤ d0) (ht : t < ch) :
    (1 : ℝ) / ((d0 : ℝ) + 2 * (t : ℝ)) ≤
      (1 : ℝ) / (d0 : ℝ) - (2 * (t : ℝ)) / ((d0 : ℝ) ^ 2) +
      (4 * ((t : ℝ) ^ 2)) / ((d0 : ℝ) ^ 3) -
      (8 * ((d0 - 2 * (ch - 1) : ℕ) : ℝ) * ((t : ℝ) ^ 3)) / ((d0 : ℝ) ^ 5) := by
  have hdR : (0 : ℝ) < (d0 : ℝ) := Nat.cast_pos.mpr hd0
  set δ : ℝ := 2 * (t : ℝ)
  set M : ℝ := 2 * ((ch - 1 : ℕ) : ℝ)
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδM : δ ≤ M := by
    dsimp [δ, M]
    have : (t : ℝ) ≤ ((ch - 1 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ ch - 1 by lia)
    linarith
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hsub : ((d0 - 2 * (ch - 1) : ℕ) : ℝ) = (d0 : ℝ) - M := by
    rw [Nat.cast_sub hdom]; dsimp [M]; push_cast; ring
  rw [hsub]
  have hdiff_nn : 0 ≤ (d0 : ℝ) * δ ^ 3 * (M - δ) + M * δ ^ 4 := by
    have h1 : 0 ≤ (d0 : ℝ) * δ ^ 3 * (M - δ) := mul_nonneg (mul_nonneg hdR.le (pow_nonneg hδ0 3)) (by linarith)
    have h2 : 0 ≤ M * δ ^ 4 := mul_nonneg hM0 (pow_nonneg hδ0 4)
    linarith
  have hden_pos : (0 : ℝ) < (d0 : ℝ) ^ 5 * ((d0 : ℝ) + δ) := by positivity
  have hcomb : ((1 : ℝ) / (d0 : ℝ) - (2 * (t : ℝ)) / ((d0 : ℝ) ^ 2) +
      (4 * ((t : ℝ) ^ 2)) / ((d0 : ℝ) ^ 3) -
      (8 * ((d0 : ℝ) - M) * ((t : ℝ) ^ 3)) / ((d0 : ℝ) ^ 5)) -
      (1 : ℝ) / ((d0 : ℝ) + 2 * (t : ℝ)) =
      ((d0 : ℝ) * δ ^ 3 * (M - δ) + M * δ ^ 4) / ((d0 : ℝ) ^ 5 * ((d0 : ℝ) + δ)) := by
    dsimp [δ]
    field_simp [hdR.ne', (show (d0 : ℝ) + 2 * (t : ℝ) ≠ 0 by positivity)]
    ring
  have hq_nn : 0 ≤ ((d0 : ℝ) * δ ^ 3 * (M - δ) + M * δ ^ 4) / ((d0 : ℝ) ^ 5 * ((d0 : ℝ) + δ)) :=
    div_nonneg hdiff_nn hden_pos.le
  linarith

private lemma packLanes_split_half {w d : ℕ} {f : ℕ → ℕ}
    (hf : ∀ c < 2 ^ (d + 1), f c < 2 ^ w) :
    let halfBits := w <<< d
    let halfMask := (1 <<< halfBits) - 1
    (packLanes w (2 ^ (d + 1)) f &&& halfMask = packLanes w (2 ^ d) f) ∧
    (packLanes w (2 ^ (d + 1)) f >>> halfBits = packLanes w (2 ^ d) (fun c => f (2 ^ d + c))) := by
  set halfBits := w <<< d
  have hhb : halfBits = w * 2 ^ d := by dsimp [halfBits]; rw [Nat.shiftLeft_eq]
  set halfMask := (1 <<< halfBits) - 1
  have hhm : halfMask = 2 ^ halfBits - 1 := by dsimp [halfMask]; rw [Nat.shiftLeft_eq, one_mul]
  have hsplit : packLanes w (2 ^ (d + 1)) f =
      packLanes w (2 ^ d) f + packLanes w (2 ^ d) (fun c => f (2 ^ d + c)) * 2 ^ halfBits := by
    unfold packLanes
    rw [pow_succ', two_mul, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, ← pow_add, hhb, show w * (2 ^ d + c) = w * c + w * 2 ^ d by ring]
  have hlo_lt : packLanes w (2 ^ d) f < 2 ^ halfBits := by
    rw [hhb]; exact packLanes_lt (fun c hc => hf c (by rw [pow_succ', two_mul]; lia))
  dsimp only
  constructor
  · change packLanes w (2 ^ (d + 1)) f &&& halfMask = _
    rw [hsplit, hhm, Nat.and_two_pow_sub_one_eq_mod, mul_comm _ (2 ^ halfBits),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
  · rw [hsplit, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo_lt, zero_add]

private lemma sumChunksTree_sound (kFold pm : ℕ) :
    ∀ (d L c0 : ℕ) (acc : MassPN),
      16 * 2 ^ kFold ≤ L →
      let ch := 16 * 2 ^ kFold
      let s0 := packLanes ch (2 ^ d) (fun c => momBit 0 ch pm (c0 + c))
      let s1 := packLanes ch (2 ^ d) (fun c => momBit 1 ch pm (c0 + c))
      let s2 := packLanes ch (2 ^ d) (fun c => momBit 2 ch pm (c0 + c))
      let s3 := packLanes ch (2 ^ d) (fun c => momBit 3 ch pm (c0 + c))
      let res := sumChunksTree ch d L s0 s1 s2 s3 acc
      ((acc.p : ℝ) - (acc.n : ℝ)) / (P36 : ℝ) +
        ∑ k ∈ (Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit (ch * c0 + k)),
          (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) ≤
        ((res.p : ℝ) - (res.n : ℝ)) / (P36 : ℝ) := by
  set ch := 16 * 2 ^ kFold
  have hch_pos : 1 ≤ ch := by dsimp [ch]; have := Nat.two_pow_pos kFold; lia
  have hP36_pos : (0 : ℝ) < (P36 : ℝ) := by unfold P36; norm_num
  intro d
  induction d with
  | zero =>
    intro L c0 acc hchL
    have hs_eq : ∀ r, packLanes ch (2 ^ 0) (fun c => momBit r ch pm (c0 + c)) = momBit r ch pm c0 := by
      intro r; simp [packLanes]
    dsimp only
    rw [hs_eq 0, hs_eq 1, hs_eq 2, hs_eq 3]
    unfold sumChunksTree
    by_cases h0 : momBit 0 ch pm c0 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      have hemp : (Finset.range ch).filter (fun k => pm.testBit (ch * c0 + k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk htb
        have hpos : 0 < momBit 0 ch pm c0 := by
          unfold momBit
          have hmem : k ∈ Finset.range ch := hk
          have hle := Finset.single_le_sum (f := fun i => i ^ 0 * if pm.testBit (ch * c0 + i) then 1 else 0)
            (fun _ _ => Nat.zero_le _) hmem
          simp only [htb, ↓reduceIte, pow_zero, mul_one] at hle
          lia
        lia
      rw [hemp, Finset.sum_empty, add_zero]
    · have h0b : (momBit 0 ch pm c0 == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]
      set s0 := momBit 0 ch pm c0
      set s1 := momBit 1 ch pm c0
      set s2 := momBit 2 ch pm c0
      set s3 := momBit 3 ch pm c0
      set d0 := 2 * L
      have hd0_pos : 0 < d0 := by dsimp [d0]; lia
      have hdom : 2 * (ch - 1) ≤ d0 := by dsimp [d0]; lia
      have hdR : (0 : ℝ) < (d0 : ℝ) := Nat.cast_pos.mpr hd0_pos
      have hsum_le :
          ∑ k ∈ (Finset.range ch).filter (fun k => pm.testBit (ch * c0 + k)),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) ≤
          (s0 : ℝ) / (d0 : ℝ) - (2 * (s1 : ℝ)) / ((d0 : ℝ) ^ 2) +
          (4 * (s2 : ℝ)) / ((d0 : ℝ) ^ 3) -
          (8 * ((d0 - 2 * (ch - 1) : ℕ) : ℝ) * (s3 : ℝ)) / ((d0 : ℝ) ^ 5) := by
        have h1 : ∑ k ∈ (Finset.range ch).filter (fun k => pm.testBit (ch * c0 + k)),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range ch,
              (if pm.testBit (ch * c0 + k) then (1 : ℝ) / ((d0 : ℝ) + 2 * (k : ℝ)) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs
          · congr 1; dsimp [d0]; push_cast; ring
          · rfl
        rw [h1]
        have hmomR : ∀ r, (momBit r ch pm c0 : ℝ) =
            ∑ k ∈ Finset.range ch,
              (if pm.testBit (ch * c0 + k) then ((k : ℝ) ^ r) else 0) := by
          intro r; unfold momBit; push_cast
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        dsimp [s0, s1, s2, s3]
        rw [hmomR 0, hmomR 1, hmomR 2, hmomR 3]
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        split_ifs
        · simpa using left_taylor_deg3_le hd0_pos hch_pos hdom (Finset.mem_range.mp hk)
        · simp
      have ht0 : (s0 : ℝ) / (d0 : ℝ) ≤ (ceilDivNat (s0 * P36) d0 : ℝ) / (P36 : ℝ) := by
        have hcd := le_ceilDivNat_real (s0 * P36) d0 hd0_pos
        rw [div_le_div_iff₀ hdR hP36_pos]
        rw [div_le_iff₀ hdR] at hcd
        push_cast at hcd; linarith
      have ht1 : (((2 * s1 * P36) / (d0 * d0) : ℕ) : ℝ) / (P36 : ℝ) ≤ (2 * (s1 : ℝ)) / ((d0 : ℝ) ^ 2) := by
        have hd := nat_div_real_le (2 * s1 * P36) (d0 * d0) (by positivity)
        rw [div_le_div_iff₀ hP36_pos (pow_pos hdR 2)]
        rw [le_div_iff₀ (by positivity)] at hd
        push_cast at hd; nlinarith only [hd]
      have ht2 : (4 * (s2 : ℝ)) / ((d0 : ℝ) ^ 3) ≤
          (ceilDivNat (4 * s2 * P36) (d0 * d0 * d0) : ℝ) / (P36 : ℝ) := by
        have hcd := le_ceilDivNat_real (4 * s2 * P36) (d0 * d0 * d0) (by positivity)
        rw [div_le_div_iff₀ (pow_pos hdR 3) hP36_pos]
        rw [div_le_iff₀ (by positivity)] at hcd
        push_cast at hcd; nlinarith only [hcd]
      have ht3 : (((8 * (d0 - 2 * (ch - 1)) * s3 * P36) / (d0 * d0 * d0 * (d0 * d0)) : ℕ) : ℝ) / (P36 : ℝ) ≤
          (8 * ((d0 - 2 * (ch - 1) : ℕ) : ℝ) * (s3 : ℝ)) / ((d0 : ℝ) ^ 5) := by
        have hd := nat_div_real_le (8 * (d0 - 2 * (ch - 1)) * s3 * P36) (d0 * d0 * d0 * (d0 * d0)) (by positivity)
        rw [div_le_div_iff₀ hP36_pos (pow_pos hdR 5)]
        rw [le_div_iff₀ (by positivity)] at hd
        push_cast at hd; nlinarith only [hd]
      have hcast :
          (((acc.p + ceilDivNat (s0 * P36) d0 + ceilDivNat (4 * s2 * P36) (d0 * d0 * d0) : ℕ) : ℝ) -
           ((acc.n + (2 * s1 * P36) / (d0 * d0) +
             (8 * (d0 - 2 * (ch - 1)) * s3 * P36) / (d0 * d0 * d0 * (d0 * d0)) : ℕ) : ℝ)) / (P36 : ℝ) =
          ((acc.p : ℝ) - (acc.n : ℝ)) / (P36 : ℝ) +
          (ceilDivNat (s0 * P36) d0 : ℝ) / (P36 : ℝ) -
          (((2 * s1 * P36) / (d0 * d0) : ℕ) : ℝ) / (P36 : ℝ) +
          (ceilDivNat (4 * s2 * P36) (d0 * d0 * d0) : ℝ) / (P36 : ℝ) -
          (((8 * (d0 - 2 * (ch - 1)) * s3 * P36) / (d0 * d0 * d0 * (d0 * d0)) : ℕ) : ℝ) / (P36 : ℝ) := by
        push_cast; ring
      rw [hcast]
      linarith
  | succ d ih =>
    intro L c0 acc hchL
    dsimp only
    unfold sumChunksTree
    set s0 := packLanes ch (2 ^ (d + 1)) (fun c => momBit 0 ch pm (c0 + c))
    by_cases h0 : s0 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      have hemp : (Finset.range (ch * 2 ^ (d + 1))).filter (fun k => pm.testBit (ch * c0 + k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk htb
        have hklt : k < ch * 2 ^ (d + 1) := Finset.mem_range.mp hk
        set c := k / ch
        set r := k % ch
        have hc_lt : c < 2 ^ (d + 1) := (Nat.div_lt_iff_lt_mul (by lia)).mpr (by rw [mul_comm]; exact hklt)
        have hr_lt : r < ch := Nat.mod_lt k (by lia)
        have hkr : ch * c + r = k := Nat.div_add_mod k ch
        have hmom_pos : 0 < momBit 0 ch pm (c0 + c) := by
          unfold momBit
          have hle := Finset.single_le_sum
            (f := fun i => i ^ 0 * if pm.testBit (ch * (c0 + c) + i) then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr_lt)
          have heq : ch * (c0 + c) + r = ch * c0 + k := by rw [Nat.mul_add, Nat.add_assoc, hkr]
          rw [heq, htb] at hle
          simp only [↓reduceIte, pow_zero, mul_one] at hle; lia
        have hs0_pos : 0 < s0 := by
          dsimp [s0]; unfold packLanes
          have hle := Finset.single_le_sum
            (f := fun ℓ => momBit 0 ch pm (c0 + ℓ) * 2 ^ (ch * ℓ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hc_lt)
          have hpow : 1 ≤ 2 ^ (ch * c) := Nat.two_pow_pos _
          nlinarith only [hle, hmom_pos, hpow]
        lia
      rw [hemp, Finset.sum_empty, add_zero]
    · have h0b : (s0 == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hsp0 := packLanes_split_half (d := d) (w := ch)
        (fun c _ => momBit_lt_two_pow (r := 0) (k := kFold) (by decide)) (f := fun c => momBit 0 ch pm (c0 + c))
      have hsp1 := packLanes_split_half (d := d) (w := ch)
        (fun c _ => momBit_lt_two_pow (r := 1) (k := kFold) (by decide)) (f := fun c => momBit 1 ch pm (c0 + c))
      have hsp2 := packLanes_split_half (d := d) (w := ch)
        (fun c _ => momBit_lt_two_pow (r := 2) (k := kFold) (by decide)) (f := fun c => momBit 2 ch pm (c0 + c))
      have hsp3 := packLanes_split_half (d := d) (w := ch)
        (fun c _ => momBit_lt_two_pow (r := 3) (k := kFold) (by decide)) (f := fun c => momBit 3 ch pm (c0 + c))
      rw [hsp0.1, hsp0.2, hsp1.1, hsp1.2, hsp2.1, hsp2.2, hsp3.1, hsp3.2]
      have hadd_fn : ∀ r, (fun c => momBit r ch pm (c0 + (2 ^ d + c))) =
          (fun c => momBit r ch pm (c0 + 2 ^ d + c)) := fun r => by
        funext c; rw [Nat.add_assoc]
      rw [hadd_fn 0, hadd_fn 1, hadd_fn 2, hadd_fn 3]
      have hhb : ch <<< d = ch * 2 ^ d := Nat.shiftLeft_eq ch d
      rw [hhb]
      have h1 := ih L c0 acc hchL
      have h2 := ih (L + ch * 2 ^ d) (c0 + 2 ^ d)
        (sumChunksTree ch d L
          (packLanes ch (2 ^ d) (fun c => momBit 0 ch pm (c0 + c)))
          (packLanes ch (2 ^ d) (fun c => momBit 1 ch pm (c0 + c)))
          (packLanes ch (2 ^ d) (fun c => momBit 2 ch pm (c0 + c)))
          (packLanes ch (2 ^ d) (fun c => momBit 3 ch pm (c0 + c))) acc)
        (by lia)
      have hsum_split :
          ∑ k ∈ (Finset.range (ch * 2 ^ (d + 1))).filter (fun k => pm.testBit (ch * c0 + k)),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) =
          (∑ k ∈ (Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit (ch * c0 + k)),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ))) +
          (∑ k ∈ (Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit (ch * (c0 + 2 ^ d) + k)),
            (1 : ℝ) / (2 * (((L + ch * 2 ^ d) + k : ℕ) : ℝ))) := by
        simp only [Finset.sum_filter]
        rw [pow_succ', two_mul, Nat.mul_add, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show ch * c0 + (ch * 2 ^ d + k) = ch * (c0 + 2 ^ d) + k by ring, Nat.add_assoc]
      linarith

private lemma evalWideMassSeg_sound {kFold logW L0 W : ℕ}
    (hlog : 4 + kFold ≤ logW) (hW : W ≤ 2 ^ logW)
    (hL0 : 16 * 2 ^ kFold ≤ L0) (hhi : 2 * (L0 + W) ≤ 13368 * 13368) :
    let res := evalWideMassSeg kFold logW L0 W
    ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / (2 * (i : ℝ)) ≤
      ((res.p : ℝ) - (res.n : ℝ)) / (P36 : ℝ) := by
  have hL0_pos : 1 ≤ L0 := (Nat.mul_pos (by decide : 0 < 16) (Nat.two_pow_pos kFold)).trans_le hL0
  have hmask := segPrimeMask_spec hL0_pos hhi
  set pm := segPrimeMask L0 W
  set ch := 16 * 2 ^ kFold
  set nLanes16 := 2 ^ (logW - 4)
  set d := logW - 4 - kFold
  have h16n : 16 * nLanes16 = 2 ^ logW := by
    dsimp [nLanes16]; rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le (by lia)]
  have hpm_lt : pm < 2 ^ (16 * nLanes16) := by
    rw [h16n]; exact lt_of_lt_of_le hmask.1 (Nat.pow_le_pow_right (by decide) hW)
  have hm0 := wideMom16_spec hpm_lt
  have hdvd : 2 ^ kFold ∣ nLanes16 := by
    dsimp [nLanes16]; exact Nat.pow_dvd_pow 2 (by lia)
  have hmf := foldK_spec pm kFold 0 nLanes16 (wideMom16 nLanes16 pm) hdvd
    (by simpa using hm0.1) (by simpa using hm0.2.1) (by simpa using hm0.2.2.1) (by simpa using hm0.2.2.2)
  have hdiv_eq : nLanes16 / 2 ^ kFold = 2 ^ d := by
    dsimp [nLanes16, d]; rw [Nat.pow_div (by lia) (by decide)]
  have hsum := sumChunksTree_sound kFold pm d L0 0 emptyMassPN hL0
  simp only [emptyMassPN, Nat.cast_zero, sub_self, zero_div, zero_add, Nat.mul_zero] at hsum
  have heval_eq : evalWideMassSeg kFold logW L0 W =
      sumChunksTree ch d L0
        (packLanes ch (2 ^ d) (momBit 0 ch pm))
        (packLanes ch (2 ^ d) (momBit 1 ch pm))
        (packLanes ch (2 ^ d) (momBit 2 ch pm))
        (packLanes ch (2 ^ d) (momBit 3 ch pm)) emptyMassPN := by
    unfold evalWideMassSeg
    have hch_eq : 16 <<< kFold = ch := by dsimp [ch]; rw [Nat.shiftLeft_eq]
    have hn_eq : 1 <<< (logW - 4) = nLanes16 := by dsimp [nLanes16]; rw [Nat.shiftLeft_eq, one_mul]
    dsimp only
    rw [hch_eq, hn_eq]
    have h0' : (foldK kFold 16 nLanes16 (wideMom16 nLanes16 pm)).s0 =
        packLanes ch (2 ^ d) (momBit 0 ch pm) := by simpa [ch, hdiv_eq] using hmf.1
    have h1' : (foldK kFold 16 nLanes16 (wideMom16 nLanes16 pm)).s1 =
        packLanes ch (2 ^ d) (momBit 1 ch pm) := by simpa [ch, hdiv_eq] using hmf.2.1
    have h2' : (foldK kFold 16 nLanes16 (wideMom16 nLanes16 pm)).s2 =
        packLanes ch (2 ^ d) (momBit 2 ch pm) := by simpa [ch, hdiv_eq] using hmf.2.2.1
    have h3' : (foldK kFold 16 nLanes16 (wideMom16 nLanes16 pm)).s3 =
        packLanes ch (2 ^ d) (momBit 3 ch pm) := by simpa [ch, hdiv_eq] using hmf.2.2.2
    rw [h0', h1', h2', h3']
  have hch2d : ch * 2 ^ d = 2 ^ logW := by
    dsimp [ch, d]
    rw [show (16 : ℕ) = 2 ^ 4 by decide, mul_assoc, ← pow_add, ← pow_add,
      Nat.add_sub_of_le (by lia), Nat.add_sub_of_le (by lia)]
  have himg_sum :
      ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / (2 * (i : ℝ)) =
      ∑ k ∈ (Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit k),
        (1 : ℝ) / (2 * ((L0 + k : ℕ) : ℝ)) := by
    have himg : oddPrimesIdx L0 (L0 + W) =
        ((Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit k)).image (L0 + ·) := by
      ext i
      simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hi1, hi2⟩, hpr⟩
        refine ⟨i - L0, ⟨by rw [hch2d]; lia, ?_⟩, by lia⟩
        rw [hmask.2 (i - L0) (by lia), show L0 + (i - L0) = i by lia]
        exact decide_eq_true hpr
      · rintro ⟨k, ⟨hk1, htb⟩, rfl⟩
        have hkW : k < W := by
          by_contra hge
          have hzero : pm.testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask.1 (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [hzero] at htb; cases htb
        rw [hmask.2 k hkW, decide_eq_true_eq] at htb
        exact ⟨⟨by lia, by lia⟩, htb⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h => by lia)]
  dsimp only
  rw [heval_eq, himg_sum]
  exact hsum

private lemma runWideMassSegs_sound (kFold logW : ℕ) (hlog : 4 + kFold ≤ logW) :
    ∀ (fuel L L1 : ℕ) (acc : MassPN),
      16 * 2 ^ kFold ≤ L → 2 * L1 ≤ 13368 * 13368 →
      (L1 - L) ≤ fuel * (2 ^ logW) →
      let res := runWideMassSegs kFold logW fuel L L1 acc
      ((acc.p : ℝ) - (acc.n : ℝ)) / (P36 : ℝ) +
        ∑ i ∈ oddPrimesIdx L L1, (1 : ℝ) / (2 * (i : ℝ)) ≤
      ((res.p : ℝ) - (res.n : ℝ)) / (P36 : ℝ)
  | 0, L, L1, acc, _, _, hfuel => by
    have hle : L1 ≤ L := by lia
    have hemp : oddPrimesIdx L L1 = ∅ := by
      ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
    simp [runWideMassSegs, hemp]
  | fuel + 1, L, L1, acc, hL0, hhi, hfuel => by
    dsimp only
    unfold runWideMassSegs
    by_cases hle : L1 ≤ L
    · simp only [hle, ↓reduceIte]
      have hemp : oddPrimesIdx L L1 = ∅ := by
        ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
      simp [hemp]
    · simp only [hle, ↓reduceIte]
      have hsegW : 1 <<< logW = 2 ^ logW := by rw [Nat.shiftLeft_eq, one_mul]
      set W := min (1 <<< logW) (L1 - L)
      have hW_le : W ≤ 2 ^ logW := by dsimp [W]; rw [← hsegW]; exact Nat.min_le_left _ _
      have hLW_le : L + W ≤ L1 := by dsimp [W]; lia
      have hseg := evalWideMassSeg_sound hlog hW_le hL0 (by lia)
      have hfuel' : L1 - (L + W) ≤ fuel * 2 ^ logW := by
        dsimp [W]; rw [hsegW]
        by_cases hmin : 2 ^ logW ≤ L1 - L
        · rw [Nat.min_eq_left hmin]; lia
        · rw [Nat.min_eq_right (by lia)]; lia
      have hih := runWideMassSegs_sound kFold logW hlog fuel (L + W) L1
        (addMassPN acc (evalWideMassSeg kFold logW L W)) (by lia) hhi hfuel'
      have hu := oddPrimesIdx_union_disj (by lia : L ≤ L + W) hLW_le
      rw [hu.1, Finset.sum_union hu.2]
      have hadd :
          (((addMassPN acc (evalWideMassSeg kFold logW L W)).p : ℝ) -
           ((addMassPN acc (evalWideMassSeg kFold logW L W)).n : ℝ)) / (P36 : ℝ) =
          ((acc.p : ℝ) - (acc.n : ℝ)) / (P36 : ℝ) +
          (((evalWideMassSeg kFold logW L W).p : ℝ) -
           ((evalWideMassSeg kFold logW L W).n : ℝ)) / (P36 : ℝ) := by
        unfold addMassPN; push_cast; ring
      dsimp only at hseg hih
      linarith

private lemma eps16_245_ge : 4000000 ≤ eps16 245 := by decide +kernel

private lemma certMass36_valid {j : ℕ} (hj147 : 147 ≤ j) (hj304 : j ≤ 304) :
    ∑ p ∈ oddPrimesIoc (eps16 (j - 1)) (eps16 j), (1 : ℝ) / ((p : ℝ) - 1) ≤
      (certMass36 j : ℝ) / (P36 : ℝ) := by
  set A := eps16 (j - 1)
  set B := eps16 j
  have hA1 : 1 ≤ A := eps16_ge_one (by lia)
  have hB_le : B ≤ 178482300 := by
    have := eps16_mono_le hj304 le_rfl
    rwa [eps16_304_eq] at this
  set L0 := (A + 1) / 2
  set L1 := (B + 1) / 2
  have hL0_pos : 1 ≤ L0 := by dsimp [L0]; lia
  have hL1_hi : 2 * L1 ≤ 13368 * 13368 := by dsimp [L1]; lia
  have himg := oddPrimesIoc_eq_image_idx (B := B) hA1
  have hcast : ∀ i : ℕ, (((2 * i + 1 : ℕ) : ℝ) - 1) = 2 * (i : ℝ) := fun i => by push_cast; ring
  have hsum_eq : ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1) =
      ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / (2 * (i : ℝ)) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ h => by lia)]
    refine Finset.sum_congr rfl fun i _ => by rw [hcast]
  rw [hsum_eq]
  unfold certMass36
  dsimp only
  change _ ≤ ((if L1 ≤ L0 then 0 else if j ≤ 245 then
      runExactMassSegs ((L1 - L0) / SEG_W_EXACT18 + 2) L0 L1 0
    else
      (runWideMassSegs (kFoldForBin18 j) (logWForBin18 j)
        ((L1 - L0) / (1 <<< logWForBin18 j) + 2) L0 L1 emptyMassPN).p -
      (runWideMassSegs (kFoldForBin18 j) (logWForBin18 j)
        ((L1 - L0) / (1 <<< logWForBin18 j) + 2) L0 L1 emptyMassPN).n : ℕ) : ℝ) / (P36 : ℝ)
  by_cases hle : L1 ≤ L0
  · simp only [hle, ↓reduceIte]
    have hemp : oddPrimesIdx L0 L1 = ∅ := by
      ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
    simp [hemp]
  · simp only [hle, ↓reduceIte]
    by_cases hj245 : j ≤ 245
    · simp only [hj245, ↓reduceIte]
      have hfuel : L1 - L0 ≤ ((L1 - L0) / SEG_W_EXACT18 + 2) * SEG_W_EXACT18 := by
        have hdm := Nat.div_add_mod (L1 - L0) SEG_W_EXACT18
        have hlt := Nat.mod_lt (L1 - L0) (show 0 < SEG_W_EXACT18 by decide)
        unfold SEG_W_EXACT18 at *
        lia
      have hrun := runExactMassSegs_sound ((L1 - L0) / SEG_W_EXACT18 + 2) L0 L1 0 hL0_pos hL1_hi hfuel
      simpa using hrun
    · simp only [hj245, ↓reduceIte]
      set kFold := kFoldForBin18 j
      set logW := logWForBin18 j
      have hparams : 4 + kFold ≤ logW ∧ 16 * 2 ^ kFold ≤ 16384 := by
        dsimp [kFold, logW, kFoldForBin18, logWForBin18]
        split_ifs <;> decide
      have hA_ge : 4000000 ≤ A := eps16_245_ge.trans (eps16_mono_le (by lia) (by lia))
      have hL0_big : 16 * 2 ^ kFold ≤ L0 := by dsimp [L0]; lia
      have hsegW : 1 <<< logW = 2 ^ logW := by rw [Nat.shiftLeft_eq, one_mul]
      have hfuel : L1 - L0 ≤ ((L1 - L0) / (1 <<< logW) + 2) * 2 ^ logW := by
        rw [hsegW]
        have hdm := Nat.div_add_mod (L1 - L0) (2 ^ logW)
        have hlt := Nat.mod_lt (L1 - L0) (Nat.two_pow_pos logW)
        have : 1 ≤ 2 ^ logW := Nat.two_pow_pos logW
        nlinarith only [hdm, hlt, this]
      have hrun := runWideMassSegs_sound kFold logW hparams.1
        ((L1 - L0) / (1 <<< logW) + 2) L0 L1 emptyMassPN hL0_big hL1_hi hfuel
      simp only [emptyMassPN, Nat.cast_zero, sub_self, zero_div, zero_add] at hrun
      set res := runWideMassSegs kFold logW ((L1 - L0) / (1 <<< logW) + 2) L0 L1 emptyMassPN
      have hsum_nn : 0 ≤ ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / (2 * (i : ℝ)) :=
        Finset.sum_nonneg fun i _ => by positivity
      have hP36_pos : (0 : ℝ) < (P36 : ℝ) := by unfold P36; norm_num
      have hpn_real : (0 : ℝ) ≤ ((res.p : ℝ) - (res.n : ℝ)) / (P36 : ℝ) := hsum_nn.trans hrun
      have hpn_le : res.n ≤ res.p := by
        have hsub_nn : (0 : ℝ) ≤ (res.p : ℝ) - (res.n : ℝ) := by
          have := mul_nonneg hpn_real hP36_pos.le
          rwa [div_mul_cancel₀ _ hP36_pos.ne'] at this
        have : (res.n : ℝ) ≤ (res.p : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hpn_le]
      exact hrun

/-! ### 2C: Merging `allShardSummaries` & `allMass36_147_304` (`Bins18U19Check`) -/

private lemma mergeSummary_cnt_sLo {A B C : ℕ} {a b : ElemSummary}
    (hAB : A ≤ B) (hBC : B ≤ C) (ha_nn : 0 ≤ a.sLo) (hb_nn : 0 ≤ b.sLo)
    (ha_cnt : a.cnt = (oddPrimesIoc A B).card) (hb_cnt : b.cnt = (oddPrimesIoc B C).card)
    (ha_sLo : (a.sLo : ℝ) / (PREC20 : ℝ) ≤ ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1)))
    (hb_sLo : (b.sLo : ℝ) / (PREC20 : ℝ) ≤ ∏ p ∈ oddPrimesIoc B C, (1 - (1 : ℝ) / ((p : ℝ) - 1))) :
    (mergeSummary a b).cnt = (oddPrimesIoc A C).card ∧
    0 ≤ (mergeSummary a b).sLo ∧
    ((mergeSummary a b).sLo : ℝ) / (PREC20 : ℝ) ≤
      ∏ p ∈ oddPrimesIoc A C, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
  have hu := oddPrimesIoc_union_disj hAB hBC
  have hP20_int : (0 : ℤ) < (PREC20 : ℤ) := by unfold PREC20; decide
  have hP20_pos : (0 : ℝ) < (PREC20 : ℝ) := by unfold PREC20; norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold mergeSummary; dsimp only; rw [ha_cnt, hb_cnt, hu.1, Finset.card_union_of_disjoint hu.2]
  · unfold mergeSummary floorDiv20; dsimp only
    rcases Int.eq_ofNat_of_zero_le (Int.mul_nonneg ha_nn hb_nn) with ⟨n, hn⟩
    rw [hn]; exact Int.natCast_nonneg _
  · unfold mergeSummary floorDiv20; dsimp only
    rw [hu.1, Finset.prod_union hu.2]
    rcases Int.eq_ofNat_of_zero_le (Int.mul_nonneg ha_nn hb_nn) with ⟨n, hn⟩
    rw [hn]
    have hnd := nat_div_real_le n PREC20 (by unfold PREC20; decide)
    have hnR : (n : ℝ) = (a.sLo : ℝ) * (b.sLo : ℝ) := by exact_mod_cast hn.symm
    have h1 : (((Int.ofNat (n / PREC20) : ℤ) : ℝ)) / (PREC20 : ℝ) ≤
        ((a.sLo : ℝ) / (PREC20 : ℝ)) * ((b.sLo : ℝ) / (PREC20 : ℝ)) := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]
      have hmul : ((n : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) =
          ((a.sLo : ℝ) / (PREC20 : ℝ)) * ((b.sLo : ℝ) / (PREC20 : ℝ)) := by rw [hnR]; ring
      exact (div_le_div_of_nonneg_right hnd hP20_pos.le).trans hmul.le
    exact h1.trans (mul_le_mul ha_sLo hb_sLo (div_nonneg (by exact_mod_cast hb_nn) hP20_pos.le)
      ((div_nonneg (by exact_mod_cast ha_nn) hP20_pos.le).trans ha_sLo))

private lemma takeMerge_bins18_sound :
    ∀ (k eStart cur : ℕ) (xs : List ElemSummary) (acc s : ElemSummary) (rest : List ElemSummary),
      eStart ≤ cur → cur + k ≤ 304 →
      (∀ t < xs.length, xs[t]? = some (certElemBin (cur + 1 + t))) →
      (∀ x ∈ xs, 0 ≤ x.sLo) →
      acc.cnt = (oddPrimesIoc (eps16 eStart) (eps16 cur)).card →
      0 ≤ acc.sLo →
      (acc.sLo : ℝ) / (PREC20 : ℝ) ≤
        ∏ p ∈ oddPrimesIoc (eps16 eStart) (eps16 cur), (1 - (1 : ℝ) / ((p : ℝ) - 1)) →
      takeMerge k xs acc = some (s, rest) →
      s.cnt = (oddPrimesIoc (eps16 eStart) (eps16 (cur + k))).card ∧
        0 ≤ s.sLo ∧
        ((s.sLo : ℝ) / (PREC20 : ℝ) ≤
          ∏ p ∈ oddPrimesIoc (eps16 eStart) (eps16 (cur + k)), (1 - (1 : ℝ) / ((p : ℝ) - 1))) ∧
        (∀ t < rest.length, rest[t]? = some (certElemBin (cur + k + 1 + t))) ∧
        (∀ x ∈ rest, 0 ≤ x.sLo)
  | 0, eStart, cur, xs, acc, s, rest, _, _, hxs, hnn, hcnt, hann, hsLo, htm => by
    unfold takeMerge at htm
    injection htm with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rw [Nat.add_zero]
    exact ⟨hcnt, hann, hsLo, hxs, hnn⟩
  | _ + 1, _, _, [], _, _, _, _, _, _, _, _, _, _, htm => by cases htm
  | k + 1, eStart, cur, x :: xs, acc, s, rest, hec, hk304, hxs, hnn, hcnt, hann, hsLo, htm => by
    unfold takeMerge at htm
    have hx_eq : x = certElemBin (cur + 1) := by
      have h0 := hxs 0 (Nat.zero_lt_succ _)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at h0
      exact h0
    have hxv0 := certElemBin_valid (j := cur + 1) (by lia) (by lia)
    have hxv : ElemSummaryValid (eps16 cur) (eps16 (cur + 1)) x := by
      rw [hx_eq]; simpa only [Nat.add_sub_cancel] using hxv0
    have hx_nn : 0 ≤ x.sLo := hnn x List.mem_cons_self
    have hm := mergeSummary_cnt_sLo
      (eps16_mono_le hec (by lia)) (eps16_mono_le (by lia) (by lia))
      hann hx_nn hcnt hxv.cnt_eq hsLo hxv.sLo_le
    have hxs' : ∀ t < xs.length, xs[t]? = some (certElemBin (cur + 1 + 1 + t)) := by
      intro t ht
      have h1 := hxs (t + 1) (Nat.succ_lt_succ ht)
      rw [List.getElem?_cons_succ, show cur + 1 + (t + 1) = cur + 1 + 1 + t by lia] at h1
      exact h1
    have hnn' : ∀ y ∈ xs, 0 ≤ y.sLo := fun y hy => hnn y (List.mem_cons_of_mem x hy)
    have hrec := takeMerge_bins18_sound k eStart (cur + 1) xs (mergeSummary acc x) s rest
      (by lia) (by lia) hxs' hnn' hm.1 hm.2.1 hm.2.2 htm
    have hck : cur + 1 + k = cur + (k + 1) := by lia
    rw [hck] at hrec
    exact hrec

private lemma takeSumMass_sound :
    ∀ (k eStart cur : ℕ) (ms : List ℕ) (acc : ℕ) (mr : MassRest),
      146 ≤ eStart → eStart ≤ cur → cur + k ≤ 304 →
      (∀ t < ms.length, ms[t]? = some (certMass36 (cur + 1 + t))) →
      ∑ p ∈ oddPrimesIoc (eps16 eStart) (eps16 cur), (1 : ℝ) / ((p : ℝ) - 1) ≤
        (acc : ℝ) / (P36 : ℝ) →
      takeSumMass k ms acc = some mr →
      (∑ p ∈ oddPrimesIoc (eps16 eStart) (eps16 (cur + k)), (1 : ℝ) / ((p : ℝ) - 1) ≤
        (mr.sum : ℝ) / (P36 : ℝ)) ∧
      (∀ t < mr.rest.length, mr.rest[t]? = some (certMass36 (cur + k + 1 + t)))
  | 0, eStart, cur, ms, acc, mr, _, _, _, hms, hacc, htm => by
    unfold takeSumMass at htm
    injection htm with hmr
    subst hmr
    rw [Nat.add_zero]
    exact ⟨hacc, hms⟩
  | _ + 1, _, _, [], _, _, _, _, _, _, _, htm => by cases htm
  | k + 1, eStart, cur, m :: ms, acc, mr, h146, hec, hk304, hms, hacc, htm => by
    unfold takeSumMass at htm
    have hm_eq : m = certMass36 (cur + 1) := by
      have h0 := hms 0 (Nat.zero_lt_succ _)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at h0
      exact h0
    have hmv0 := certMass36_valid (j := cur + 1) (by lia) (by lia)
    have hmv : ∑ p ∈ oddPrimesIoc (eps16 cur) (eps16 (cur + 1)), (1 : ℝ) / ((p : ℝ) - 1) ≤
        (m : ℝ) / (P36 : ℝ) := by
      rw [hm_eq]; simpa only [Nat.add_sub_cancel] using hmv0
    have hu := oddPrimesIoc_union_disj (eps16_mono_le hec (by lia)) (eps16_mono_le (Nat.le_succ cur) (by lia))
    have hacc' : ∑ p ∈ oddPrimesIoc (eps16 eStart) (eps16 (cur + 1)), (1 : ℝ) / ((p : ℝ) - 1) ≤
        ((acc + m : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hu.1, Finset.sum_union hu.2]
      have hadd : ((acc + m : ℕ) : ℝ) / (P36 : ℝ) = (acc : ℝ) / (P36 : ℝ) + (m : ℝ) / (P36 : ℝ) := by
        push_cast; ring
      linarith
    have hms' : ∀ t < ms.length, ms[t]? = some (certMass36 (cur + 1 + 1 + t)) := by
      intro t ht
      have h1 := hms (t + 1) (Nat.succ_lt_succ ht)
      rw [List.getElem?_cons_succ, show cur + 1 + (t + 1) = cur + 1 + 1 + t by lia] at h1
      exact h1
    have hrec := takeSumMass_sound k eStart (cur + 1) ms (acc + m) mr h146 (by lia) (by lia) hms' hacc' htm
    have hck : cur + 1 + k = cur + (k + 1) := by lia
    rw [hck] at hrec
    exact hrec

private lemma checkU19Box_sound {stepInv stride j : ℕ} {s : ElemSummary} {m36 : ℕ} {b : PrimeBin18}
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16) (hj : j * stride ≤ 304)
    (hcnt : s.cnt = (oddPrimesIoc (eps16 ((j - 1) * stride)) (eps16 (j * stride))).card)
    (hsLo : (s.sLo : ℝ) / (PREC20 : ℝ) ≤
      ∏ p ∈ oddPrimesIoc (eps16 ((j - 1) * stride)) (eps16 (j * stride)), (1 - (1 : ℝ) / ((p : ℝ) - 1)))
    (hm36 : ∑ p ∈ oddPrimesIoc (eps16 ((j - 1) * stride)) (eps16 (j * stride)), (1 : ℝ) / ((p : ℝ) - 1) ≤
      (m36 : ℝ) / (P36 : ℝ))
    (hchk : checkU19Box s m36 b = true) :
    PrimeBin18Valid stepInv j b := by
  have hbin := bin_eps16_eq hs hprod hj
  unfold checkU19Box at hchk
  simp only [Bool.and_eq_true, List.isEmpty_iff, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hempty, hokCnt⟩, hmassNN⟩, hokMass⟩, hsurvPos⟩, hokSurv⟩
  have hP36_eq : (P36 : ℝ) = (S28 : ℝ) * (100000000 : ℝ) := by unfold P36 S28; norm_num
  have hS28_eq : (S28 : ℝ) = (PREC20 : ℝ) * (100000000 : ℝ) := by unfold S28 PREC20; norm_num
  have hP20_pos : (0 : ℝ) < (PREC20 : ℝ) := by unfold PREC20; norm_num
  refine ⟨?_, ?_, ?_, ?_, hmassNN, by lia, ?_⟩
  · rw [hempty]; exact List.nodup_nil
  · intro p hp; rw [hempty] at hp; cases hp
  · rw [hempty, List.toFinset_nil, Finset.sdiff_empty, hbin, ← hcnt]
    exact checkSciCount18_sound hokCnt
  · rw [hempty, List.toFinset_nil, Finset.sdiff_empty, hbin]
    have hmR : (m36 : ℝ) ≤ (b.restMassHi : ℝ) * (100000000 : ℝ) := by exact_mod_cast hokMass
    have hdiv : (m36 : ℝ) / (P36 : ℝ) ≤ (b.restMassHi : ℝ) / (S28 : ℝ) := by
      rw [hP36_eq, div_le_div_iff₀ (mul_pos S28_real_pos (by norm_num)) S28_real_pos]
      nlinarith only [hmR, S28_real_pos]
    exact hm36.trans hdiv
  · unfold oddPrimeBinSurvival
    rw [hbin]
    have hsR : (b.survLo18 : ℝ) ≤ (s.sLo : ℝ) * (100000000 : ℝ) := by exact_mod_cast hokSurv
    have hdiv : (b.survLo18 : ℝ) / (S28 : ℝ) ≤ (s.sLo : ℝ) / (PREC20 : ℝ) := by
      rw [hS28_eq, div_le_div_iff₀ (by positivity) hP20_pos]
      nlinarith only [hsR, hP20_pos]
    exact hdiv.trans hsLo

private lemma checkU19Range_sound {stepInv stride : ℕ}
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16) :
    ∀ (n j0 : ℕ) (xs : List ElemSummary) (ms : List ℕ),
      1 ≤ j0 → 146 ≤ (j0 - 1) * stride → (j0 - 1 + n) * stride ≤ 304 →
      (∀ t < xs.length, xs[t]? = some (certElemBin ((j0 - 1) * stride + 1 + t))) →
      (∀ x ∈ xs, 0 ≤ x.sLo) →
      (∀ t < ms.length, ms[t]? = some (certMass36 ((j0 - 1) * stride + 1 + t))) →
      checkU19Range stepInv stride n j0 xs ms = true →
      ∀ j, j0 ≤ j → j < j0 + n → PrimeBin18Valid stepInv j (bins18For stepInv j)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hj1, hj2 => by lia
  | n + 1, j0, xs, ms, hj1, h146, h304, hxs, hnn, hms, hchk, j, hjj1, hjj2 => by
    unfold checkU19Range at hchk
    cases htm : takeMerge stride xs emptySummary with
    | none => rw [htm] at hchk; cases hchk
    | some sr =>
      rcases sr with ⟨s, rest⟩
      rw [htm] at hchk
      cases hts : takeSumMass stride ms 0 with
      | none => rw [hts] at hchk; cases hchk
      | some mr =>
        rw [hts] at hchk
        dsimp only at hchk
        split_ifs at hchk with hbox
        · have hemp_cnt : emptySummary.cnt = (oddPrimesIoc (eps16 ((j0 - 1) * stride)) (eps16 ((j0 - 1) * stride))).card := by
            simp [emptySummary, oddPrimesIoc]
          have hemp_sLo : (emptySummary.sLo : ℝ) / (PREC20 : ℝ) ≤
              ∏ p ∈ oddPrimesIoc (eps16 ((j0 - 1) * stride)) (eps16 ((j0 - 1) * stride)), (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
            have hP : (0 : ℝ) < (PREC20 : ℝ) := by unfold PREC20; norm_num
            simp [emptySummary, oddPrimesIoc, div_self hP.ne']
          have hcur_eq : (j0 - 1) * stride + stride = j0 * stride := by
            calc (j0 - 1) * stride + stride = (j0 - 1 + 1) * stride := by rw [Nat.add_mul, one_mul]
              _ = j0 * stride := by rw [Nat.sub_add_cancel hj1]
          have hj0_le304 : j0 * stride ≤ 304 := by
            have h1 : j0 ≤ j0 - 1 + (n + 1) := by lia
            exact (Nat.mul_le_mul_right stride h1).trans h304
          have htm_v := takeMerge_bins18_sound stride ((j0 - 1) * stride) ((j0 - 1) * stride) xs
            emptySummary s rest le_rfl (by rw [hcur_eq]; exact hj0_le304) hxs hnn hemp_cnt
            (by unfold emptySummary PREC20; decide) hemp_sLo htm
          have hts_v := takeSumMass_sound stride ((j0 - 1) * stride) ((j0 - 1) * stride) ms 0 mr
            h146 le_rfl (by rw [hcur_eq]; exact hj0_le304) hms (by simp [oddPrimesIoc]) hts
          rw [hcur_eq] at htm_v hts_v
          rcases eq_or_lt_of_le hjj1 with rfl | hlt
          · exact checkU19Box_sound hs hprod hj0_le304 htm_v.1 htm_v.2.2.1 hts_v.1 hbox
          · have hnext304 : (j0 + 1 - 1 + n) * stride ≤ 304 := by
              rw [show j0 + 1 - 1 + n = j0 - 1 + (n + 1) by lia]; exact h304
            have hnext146 : 146 ≤ (j0 + 1 - 1) * stride := by
              rw [Nat.add_sub_cancel]; exact h146.trans (Nat.mul_le_mul_right stride (Nat.sub_le j0 1))
            have hxs_next : ∀ t < rest.length, rest[t]? = some (certElemBin ((j0 + 1 - 1) * stride + 1 + t)) := by
              rw [Nat.add_sub_cancel]; exact htm_v.2.2.2.1
            have hms_next : ∀ t < mr.rest.length, mr.rest[t]? = some (certMass36 ((j0 + 1 - 1) * stride + 1 + t)) := by
              rw [Nat.add_sub_cancel]; exact hts_v.2
            exact checkU19Range_sound hs hprod n (j0 + 1) rest mr.rest
              (by lia) hnext146 hnext304 hxs_next htm_v.2.2.2.2 hms_next hchk j hlt (by lia)

private lemma evalShardRange_go_spec :
    ∀ (n cur : ℕ), (evalShardRange.go cur n).length = n ∧
      ∀ t < n, (evalShardRange.go cur n)[t]? = some (certElemBin (cur + t))
  | 0, cur => ⟨rfl, fun _ ht => by lia⟩
  | n + 1, cur => by
    have ih := evalShardRange_go_spec n (cur + 1)
    refine ⟨by simp [evalShardRange.go, ih.1], fun t ht => ?_⟩
    cases t with
    | zero => simp [evalShardRange.go]
    | succ t =>
      simp only [evalShardRange.go, List.getElem?_cons_succ]
      have h1 := ih.2 t (by lia)
      rwa [show cur + 1 + t = cur + (t + 1) by lia] at h1

private lemma evalMassShardRange_go_spec :
    ∀ (n cur : ℕ), (evalMassShardRange.go cur n).length = n ∧
      ∀ t < n, (evalMassShardRange.go cur n)[t]? = some (certMass36 (cur + t))
  | 0, cur => ⟨rfl, fun _ ht => by lia⟩
  | n + 1, cur => by
    have ih := evalMassShardRange_go_spec n (cur + 1)
    refine ⟨by simp [evalMassShardRange.go, ih.1], fun t ht => ?_⟩
    cases t with
    | zero => simp [evalMassShardRange.go]
    | succ t =>
      simp only [evalMassShardRange.go, List.getElem?_cons_succ]
      have h1 := ih.2 t (by lia)
      rwa [show cur + 1 + t = cur + (t + 1) by lia] at h1

private lemma drop_allShardSummaries_spec (d : ℕ) :
    (∀ t < (allShardSummaries.drop d).length,
      (allShardSummaries.drop d)[t]? = some (certElemBin (d + 1 + t))) ∧
    (∀ x ∈ allShardSummaries.drop d, 0 ≤ x.sLo) := by
  have hall : ∀ t < allShardSummaries.length, allShardSummaries[t]? = some (certElemBin (1 + t)) := by
    intro t ht
    rw [← evalShardRange_1_304] at ht ⊢
    unfold evalShardRange at ht ⊢
    simp only [show ¬ (304 < 1) by decide, ↓reduceIte] at ht ⊢
    have hsp := evalShardRange_go_spec (304 - 1 + 1) 1
    rw [hsp.1] at ht
    exact hsp.2 t ht
  constructor
  · intro t ht
    rw [List.getElem?_drop]
    have hlen : d + t < allShardSummaries.length := by
      rw [List.length_drop] at ht; lia
    have h1 := hall (d + t) hlen
    rwa [show 1 + (d + t) = d + 1 + t by lia] at h1
  · intro x hx
    have hm := List.mem_of_mem_drop hx
    have h := List.all_eq_true.mp allShardSummaries_sLo_nonneg x hm
    rw [bleInt_eq, decide_eq_true_eq] at h
    exact h

private lemma drop_allMass36_spec (d : ℕ) :
    ∀ t < (allMass36_147_304.drop d).length,
      (allMass36_147_304.drop d)[t]? = some (certMass36 (147 + d + t)) := by
  have hall : ∀ t < allMass36_147_304.length, allMass36_147_304[t]? = some (certMass36 (147 + t)) := by
    intro t ht
    rw [← evalMassShardRange_147_304] at ht ⊢
    unfold evalMassShardRange at ht ⊢
    simp only [show ¬ (304 < 147) by decide, ↓reduceIte] at ht ⊢
    have hsp := evalMassShardRange_go_spec (304 - 147 + 1) 147
    rw [hsp.1] at ht
    exact hsp.2 t ht
  intro t ht
  rw [List.getElem?_drop]
  have hlen : d + t < allMass36_147_304.length := by
    rw [List.length_drop] at ht; lia
  have h1 := hall (d + t) hlen
  rwa [show 147 + (d + t) = 147 + d + t by lia] at h1

private lemma bins18_u19_valid_8 :
    ∀ j, 74 ≤ j → j ≤ 152 → PrimeBin18Valid 8 j (bins18For 8 j) := by
  intro j hj1 hj2
  have hs := drop_allShardSummaries_spec 146
  have hm := drop_allMass36_spec 0
  exact checkU19Range_sound (by decide) (by decide) 79 74
    (allShardSummaries.drop 146) allMass36_147_304
    (by decide) (by decide) (by decide)
    (by simpa using hs.1) hs.2 (by simpa using hm) check_bins18_u19_8 j hj1 (by lia)

private lemma bins18_u19_valid_4 :
    ∀ j, 38 ≤ j → j ≤ 76 → PrimeBin18Valid 4 j (bins18For 4 j) := by
  intro j hj1 hj2
  have hs := drop_allShardSummaries_spec 148
  have hm := drop_allMass36_spec 2
  exact checkU19Range_sound (by decide) (by decide) 39 38
    (allShardSummaries.drop 148) (allMass36_147_304.drop 2)
    (by decide) (by decide) (by decide)
    (by simpa using hs.1) hs.2 (by simpa using hm) check_bins18_u19_4 j hj1 (by lia)

private lemma bins18_u19_valid_2 :
    ∀ j, 20 ≤ j → j ≤ 38 → PrimeBin18Valid 2 j (bins18For 2 j) := by
  intro j hj1 hj2
  have hs := drop_allShardSummaries_spec 152
  have hm := drop_allMass36_spec 6
  exact checkU19Range_sound (by decide) (by decide) 19 20
    (allShardSummaries.drop 152) (allMass36_147_304.drop 6)
    (by decide) (by decide) (by decide)
    (by simpa using hs.1) hs.2 (by simpa using hm) check_bins18_u19_2 j hj1 (by lia)

private lemma bins18_u19_valid_1 :
    ∀ j, 11 ≤ j → j ≤ 19 → PrimeBin18Valid 1 j (bins18For 1 j) := by
  intro j hj1 hj2
  have hs := drop_allShardSummaries_spec 160
  have hm := drop_allMass36_spec 14
  exact checkU19Range_sound (by decide) (by decide) 9 11
    (allShardSummaries.drop 160) (allMass36_147_304.drop 14)
    (by decide) (by decide) (by decide)
    (by simpa using hs.1) hs.2 (by simpa using hm) check_bins18_u19_1 j hj1 (by lia)

/-! ## Section 3: Regime 3 Soundness (`Bins18GrhCheck`, `539` bins, `u > 19`) -/

private lemma exp_1_16_bounds40 :
    (10644944589178594295633905946428896731007 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧
    Real.exp (1 / 16 : ℝ) ≤ (10644944589178594295633905946428896731008 : ℝ) / (10 ^ 40 : ℝ) := by
  have hlo := sum_pow_div_fact_le_exp (x := (1 / 16 : ℝ)) (by norm_num) 22
  have hhi := exp_le_sum_pow_div_fact_add (x := (1 / 16 : ℝ)) (by norm_num) (by norm_num) 22
  have hlo_num : (10644944589178594295633905946428896731007 : ℝ) / (10 ^ 40 : ℝ) ≤
      ∑ k ∈ Finset.range 22, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hhi_num : (∑ k ∈ Finset.range 22, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
      3 * (1 / 16 : ℝ) ^ 22 / (Nat.factorial 22 : ℝ) ≤
      (10644944589178594295633905946428896731008 : ℝ) / (10 ^ 40 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  exact ⟨hlo_num.trans hlo, hhi.trans hhi_num⟩

private lemma exp_sq_bounds40 {x a b c d : ℝ}
    (ha : 0 ≤ a) (hx : a ≤ Real.exp x ∧ Real.exp x ≤ b)
    (hlo : c ≤ a * a) (hhi : b * b ≤ d) :
    c ≤ Real.exp (2 * x) ∧ Real.exp (2 * x) ≤ d := by
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  rw [h2]
  exact ⟨hlo.trans (mul_le_mul hx.1 hx.1 ha (Real.exp_pos x).le),
    (mul_le_mul hx.2 hx.2 (Real.exp_pos x).le (ha.trans (hx.1.trans hx.2))).trans hhi⟩

private lemma exp_1_8_bounds40 :
    (11331484530668263168290072278117938725654 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 / 8 : ℝ) ∧
    Real.exp (1 / 8 : ℝ) ≤ (11331484530668263168290072278117938725657 : ℝ) / (10 ^ 40 : ℝ) := by
  rw [show (1 / 8 : ℝ) = 2 * (1 / 16 : ℝ) by norm_num]
  exact exp_sq_bounds40 (by norm_num) exp_1_16_bounds40 (by norm_num) (by norm_num)

private lemma exp_1_4_bounds40 :
    (12840254166877414840734205680624364583360 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧
    Real.exp (1 / 4 : ℝ) ≤ (12840254166877414840734205680624364583368 : ℝ) / (10 ^ 40 : ℝ) := by
  rw [show (1 / 4 : ℝ) = 2 * (1 / 8 : ℝ) by norm_num]
  exact exp_sq_bounds40 (by norm_num) exp_1_8_bounds40 (by norm_num) (by norm_num)

private lemma exp_1_2_bounds40 :
    (16487212707001281468486507878141635716530 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 / 2 : ℝ) ∧
    Real.exp (1 / 2 : ℝ) ≤ (16487212707001281468486507878141635716552 : ℝ) / (10 ^ 40 : ℝ) := by
  rw [show (1 / 2 : ℝ) = 2 * (1 / 4 : ℝ) by norm_num]
  exact exp_sq_bounds40 (by norm_num) exp_1_4_bounds40 (by norm_num) (by norm_num)

private lemma exp_1_bounds40 :
    (27182818284590452353602874713526624977546 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 : ℝ) ∧
    Real.exp (1 : ℝ) ≤ (27182818284590452353602874713526624977620 : ℝ) / (10 ^ 40 : ℝ) := by
  rw [show (1 : ℝ) = 2 * (1 / 2 : ℝ) by norm_num]
  exact exp_sq_bounds40 (by norm_num) exp_1_2_bounds40 (by norm_num) (by norm_num)

private structure GrhStepConsts36 (stepInv eHi omHi em2Hi em2Lo : ℕ) : Prop where
  hstep : 0 < stepInv
  hE    : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M36 : ℝ)
  hOM   : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M36 : ℝ)
  hEmHi : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ (em2Hi : ℝ) / (M36 : ℝ)
  hEmLo : (em2Lo : ℝ) / (M36 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ))))

private lemma mk_grhStepConsts36 {stepInv eHi omHi em2Hi em2Lo : ℕ} {a b c d : ℝ}
    (hs : 0 < stepInv)
    (h1 : a ≤ Real.exp (1 / (stepInv : ℝ)) ∧ Real.exp (1 / (stepInv : ℝ)) ≤ b)
    (h2 : c ≤ Real.exp (1 / (2 * (stepInv : ℝ))) ∧ Real.exp (1 / (2 * (stepInv : ℝ))) ≤ d)
    (hc : 0 < c)
    (hb : b ≤ (eHi : ℝ) / (M36 : ℝ))
    (hom : 1 - b⁻¹ ≤ (omHi : ℝ) / (M36 : ℝ))
    (hhi : c⁻¹ ≤ (em2Hi : ℝ) / (M36 : ℝ))
    (hlo : (em2Lo : ℝ) / (M36 : ℝ) ≤ d⁻¹) :
    GrhStepConsts36 stepInv eHi omHi em2Hi em2Lo := by
  refine ⟨hs, h1.2.trans hb, ?_, ?_, ?_⟩
  · rw [Real.exp_neg]
    have hinv : b⁻¹ ≤ (Real.exp (1 / (stepInv : ℝ)))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) h1.2
    linarith
  · rw [Real.exp_neg]
    exact (inv_anti₀ hc h2.1).trans hhi
  · rw [Real.exp_neg]
    exact hlo.trans (inv_anti₀ (Real.exp_pos _) h2.2)

private lemma consts36_1 : GrhStepConsts36 1 E1_HI36 OM1_HI36 EM2_1_HI36 EM2_1_LO36 := by
  refine mk_grhStepConsts36 (by decide)
    (by simpa only [Nat.cast_one, div_one] using exp_1_bounds40)
    (by simpa only [Nat.cast_one, mul_one] using exp_1_2_bounds40)
    (by norm_num) (by unfold E1_HI36 M36; norm_num) (by unfold OM1_HI36 M36; norm_num)
    (by unfold EM2_1_HI36 M36; norm_num) (by unfold EM2_1_LO36 M36; norm_num)

private lemma consts36_2 : GrhStepConsts36 2 E2_HI36 OM2_HI36 EM2_2_HI36 EM2_2_LO36 := by
  refine mk_grhStepConsts36 (by decide)
    (by simpa only [Nat.cast_ofNat] using exp_1_2_bounds40)
    (by rw [show (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num]; exact exp_1_4_bounds40)
    (by norm_num) (by unfold E2_HI36 M36; norm_num) (by unfold OM2_HI36 M36; norm_num)
    (by unfold EM2_2_HI36 M36; norm_num) (by unfold EM2_2_LO36 M36; norm_num)

private lemma consts36_4 : GrhStepConsts36 4 E4_HI36 OM4_HI36 EM2_4_HI36 EM2_4_LO36 := by
  refine mk_grhStepConsts36 (by decide)
    (by simpa only [Nat.cast_ofNat] using exp_1_4_bounds40)
    (by rw [show (1 : ℝ) / (2 * ((4 : ℕ) : ℝ)) = 1 / 8 by norm_num]; exact exp_1_8_bounds40)
    (by norm_num) (by unfold E4_HI36 M36; norm_num) (by unfold OM4_HI36 M36; norm_num)
    (by unfold EM2_4_HI36 M36; norm_num) (by unfold EM2_4_LO36 M36; norm_num)

private lemma consts36_8 : GrhStepConsts36 8 E8_HI36 OM8_HI36 EM2_8_HI36 EM2_8_LO36 := by
  refine mk_grhStepConsts36 (by decide)
    (by simpa only [Nat.cast_ofNat] using exp_1_8_bounds40)
    (by rw [show (1 : ℝ) / (2 * ((8 : ℕ) : ℝ)) = 1 / 16 by norm_num]; exact exp_1_16_bounds40)
    (by norm_num) (by unfold E8_HI36 M36; norm_num) (by unfold OM8_HI36 M36; norm_num)
    (by unfold EM2_8_HI36 M36; norm_num) (by unfold EM2_8_LO36 M36; norm_num)

private noncomputable def sci36Val (s : Sci36) : ℝ :=
  (s.mant : ℝ) * (10 : ℝ) ^ s.exp10

private lemma normSciUp36_ge (m : ℕ) (e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ sci36Val (normSciUp36 m e) := by
  unfold normSciUp36 sci36Val
  split_ifs
  · dsimp only
    have h10 : (10 : ℝ) ≠ 0 := by norm_num
    have hcd := le_ceilDiv36_real m 10 (by decide)
    rw [zpow_add_one₀ h10]
    have hpow : (0 : ℝ) ≤ (10 : ℝ) ^ e := zpow_nonneg (by norm_num) _
    have hmul : ((m : ℝ) / (10 : ℝ)) * ((10 : ℝ) ^ e * (10 : ℝ)) = (m : ℝ) * (10 : ℝ) ^ e := by
      field_simp [h10]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hcd (mul_nonneg hpow (by norm_num))
  · exact le_rfl

private lemma normSciDown36_ge (m : ℕ) (e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ sci36Val (normSciDown36 m e) := by
  unfold normSciDown36 sci36Val
  split_ifs
  · dsimp only
    have h10 : (10 : ℝ) ≠ 0 := by norm_num
    rw [zpow_sub_one₀ h10]
    push_cast
    have heq : (m : ℝ) * (10 : ℝ) * ((10 : ℝ) ^ e * (10 : ℝ)⁻¹) = (m : ℝ) * (10 : ℝ) ^ e := by
      field_simp [h10]
    rw [heq]
  · exact le_rfl

private lemma stepEv36_le {x y : ℝ} {eHi : ℕ} {ev : Sci36}
    (hx : Real.exp x ≤ sci36Val ev) (hy : Real.exp y ≤ (eHi : ℝ) / (M36 : ℝ)) :
    Real.exp (x + y) ≤ sci36Val (stepEv36 eHi ev) := by
  unfold stepEv36
  have hM36_nat : 0 < M36 := by unfold M36; decide
  have hM36_pos : (0 : ℝ) < (M36 : ℝ) := Nat.cast_pos.mpr hM36_nat
  have h1 : Real.exp (x + y) ≤ ((ev.mant * eHi : ℕ) : ℝ) / (M36 : ℝ) * (10 : ℝ) ^ ev.exp10 := by
    rw [Real.exp_add]
    have hm := mul_le_mul hx hy (Real.exp_pos y).le (by unfold sci36Val; positivity)
    unfold sci36Val at hm
    push_cast
    have hrw : (ev.mant : ℝ) * (10 : ℝ) ^ ev.exp10 * ((eHi : ℝ) / (M36 : ℝ)) =
        (ev.mant : ℝ) * (eHi : ℝ) / (M36 : ℝ) * (10 : ℝ) ^ ev.exp10 := by ring
    linarith
  have hcd := le_ceilDiv36_real (ev.mant * eHi) M36 hM36_nat
  have h2 := mul_le_mul_of_nonneg_right hcd (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) ev.exp10)
  exact (h1.trans h2).trans (normSciUp36_ge _ _)

private lemma stepEm36_le {x y : ℝ} {em2Hi : ℕ} {em : Sci36}
    (hx : Real.exp x ≤ sci36Val em) (hy : Real.exp y ≤ (em2Hi : ℝ) / (M36 : ℝ)) :
    Real.exp (x + y) ≤ sci36Val (stepEm36 em2Hi em) := by
  unfold stepEm36
  have hM36_nat : 0 < M36 := by unfold M36; decide
  have h1 : Real.exp (x + y) ≤ ((em.mant * em2Hi : ℕ) : ℝ) / (M36 : ℝ) * (10 : ℝ) ^ em.exp10 := by
    rw [Real.exp_add]
    have hm := mul_le_mul hx hy (Real.exp_pos y).le (by unfold sci36Val; positivity)
    unfold sci36Val at hm
    push_cast
    have hrw : (em.mant : ℝ) * (10 : ℝ) ^ em.exp10 * ((em2Hi : ℝ) / (M36 : ℝ)) =
        (em.mant : ℝ) * (em2Hi : ℝ) / (M36 : ℝ) * (10 : ℝ) ^ em.exp10 := by ring
    linarith
  have hcd := le_ceilDiv36_real (em.mant * em2Hi) M36 hM36_nat
  have h2 := mul_le_mul_of_nonneg_right hcd (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) em.exp10)
  exact (h1.trans h2).trans (normSciDown36_ge _ _)

private lemma log_one_add_le_deg13 {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤
      t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6 +
      t ^ 7 / 7 - t ^ 8 / 8 + t ^ 9 / 9 - t ^ 10 / 10 + t ^ 11 / 11 -
      t ^ 12 / 12 + t ^ 13 / 13 := by
  let F : ℝ → ℝ := fun u =>
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 - u ^ 6 / 6 +
    u ^ 7 / 7 - u ^ 8 / 8 + u ^ 9 / 9 - u ^ 10 / 10 + u ^ 11 / 11 -
    u ^ 12 / 12 + u ^ 13 / 13 - Real.log (1 + u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (u ^ 13 / (1 + u)) u := by
    intro u hu
    have hu1 : (1 : ℝ) + u ≠ 0 := by linarith [Set.mem_Ici.mp hu]
    have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u := by
      have h1 : HasDerivAt (fun x => (1 : ℝ) + x) 1 u := (hasDerivAt_id u).const_add 1
      simpa using h1.log hu1
    have hp : HasDerivAt (fun x =>
        x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6 +
        x ^ 7 / 7 - x ^ 8 / 8 + x ^ 9 / 9 - x ^ 10 / 10 + x ^ 11 / 11 -
        x ^ 12 / 12 + x ^ 13 / 13)
        (1 - u + u ^ 2 - u ^ 3 + u ^ 4 - u ^ 5 + u ^ 6 - u ^ 7 + u ^ 8 - u ^ 9 + u ^ 10 - u ^ 11 + u ^ 12) u := by
      have d1 := hasDerivAt_id u
      have d2 := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 u).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 u).div_const (4 : ℝ)
      have d5 := (hasDerivAt_pow 5 u).div_const (5 : ℝ)
      have d6 := (hasDerivAt_pow 6 u).div_const (6 : ℝ)
      have d7 := (hasDerivAt_pow 7 u).div_const (7 : ℝ)
      have d8 := (hasDerivAt_pow 8 u).div_const (8 : ℝ)
      have d9 := (hasDerivAt_pow 9 u).div_const (9 : ℝ)
      have d10 := (hasDerivAt_pow 10 u).div_const (10 : ℝ)
      have d11 := (hasDerivAt_pow 11 u).div_const (11 : ℝ)
      have d12 := (hasDerivAt_pow 12 u).div_const (12 : ℝ)
      have d13 := (hasDerivAt_pow 13 u).div_const (13 : ℝ)
      have hcomb := ((((((((((((d1.sub d2).add d3).sub d4).add d5).sub d6).add d7).sub d8).add d9).sub d10).add d11).sub d12).add d13)
      refine hcomb.congr_deriv ?_
      push_cast; ring
    refine (hp.sub hlog).congr_deriv ?_
    field_simp [hu1]
    ring
  have hmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hderiv u hu0).deriv]
      positivity
  have h0t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [F] at h0t
  simp only [add_zero, Real.log_one] at h0t
  norm_num at h0t
  linarith

private lemma logOddHi36_deg13_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (1 + 1 / (k : ℝ)) ≤ (logOddHi36 k 6 1 k 0 : ℝ) / (M36 : ℝ) := by
  have hM36_pos : (0 : ℝ) < (M36 : ℝ) := by unfold M36; norm_num
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by lia)
  have ht := log_one_add_le_deg13 (t := 1 / (k : ℝ)) (by positivity)
  have hce : ∀ d kp : ℕ, 0 < d * kp → (M36 : ℝ) / ((d * kp : ℕ) : ℝ) ≤ (ceilDiv36 M36 (d * kp) : ℝ) :=
    fun d kp hp => le_ceilDiv36_real M36 (d * kp) hp
  have hfl : ∀ d kp : ℕ, 0 < d * kp → ((M36 / (d * kp) : ℕ) : ℝ) ≤ (M36 : ℝ) / ((d * kp : ℕ) : ℝ) :=
    fun d kp hp => nat_div_real_le M36 (d * kp) hp
  have hk_pos : 0 < k := by lia
  have h1 := hce 1 k (by positivity)
  have h2 := hfl 2 (k * k) (by positivity)
  have h3 := hce 3 (k * k * k) (by positivity)
  have h4 := hfl 4 (k * k * k * k) (by positivity)
  have h5 := hce 5 (k * k * k * k * k) (by positivity)
  have h6 := hfl 6 (k * k * k * k * k * k) (by positivity)
  have h7 := hce 7 (k * k * k * k * k * k * k) (by positivity)
  have h8 := hfl 8 (k * k * k * k * k * k * k * k) (by positivity)
  have h9 := hce 9 (k * k * k * k * k * k * k * k * k) (by positivity)
  have h10 := hfl 10 (k * k * k * k * k * k * k * k * k * k) (by positivity)
  have h11 := hce 11 (k * k * k * k * k * k * k * k * k * k * k) (by positivity)
  have h12 := hfl 12 (k * k * k * k * k * k * k * k * k * k * k * k) (by positivity)
  have h13 := hce 13 (k * k * k * k * k * k * k * k * k * k * k * k * k) (by positivity)
  rw [le_div_iff₀ hM36_pos]
  unfold logOddHi36
  dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, zero_add]
  have hmul := mul_le_mul_of_nonneg_right ht hM36_pos.le
  have hpow :
      ((1 / (k : ℝ)) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3 - (1 / (k : ℝ)) ^ 4 / 4 +
       (1 / (k : ℝ)) ^ 5 / 5 - (1 / (k : ℝ)) ^ 6 / 6 + (1 / (k : ℝ)) ^ 7 / 7 - (1 / (k : ℝ)) ^ 8 / 8 +
       (1 / (k : ℝ)) ^ 9 / 9 - (1 / (k : ℝ)) ^ 10 / 10 + (1 / (k : ℝ)) ^ 11 / 11 - (1 / (k : ℝ)) ^ 12 / 12 +
       (1 / (k : ℝ)) ^ 13 / 13) * (M36 : ℝ) =
      (M36 : ℝ) / ((1 * k : ℕ) : ℝ) - (M36 : ℝ) / ((2 * (k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((3 * (k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((4 * (k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((5 * (k * k * k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((6 * (k * k * k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((7 * (k * k * k * k * k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((8 * (k * k * k * k * k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((9 * (k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((10 * (k * k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((11 * (k * k * k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((12 * (k * k * k * k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((13 * (k * k * k * k * k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) := by
    push_cast; field_simp [hkR.ne']
  linarith only [hmul, hpow, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private lemma sci36Val_eq_div_pow10 {s : Sci36} (he : s.exp10 ≤ -36) :
    sci36Val s = (s.mant : ℝ) / ((M36 : ℝ) * (10 : ℝ) ^ (-36 - s.exp10).toNat) := by
  unfold sci36Val
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  have hM36 : (M36 : ℝ) = (10 : ℝ) ^ (36 : ℕ) := by unfold M36; norm_num
  have hsh : ((-36 - s.exp10).toNat : ℤ) = -36 - s.exp10 := Int.toNat_of_nonneg (by lia)
  have hpow : (10 : ℝ) ^ s.exp10 = ((M36 : ℝ) * (10 : ℝ) ^ (-36 - s.exp10).toNat)⁻¹ := by
    rw [hM36, ← pow_add, ← zpow_natCast, ← zpow_neg]
    congr 1; push_cast; rw [hsh]; ring
  rw [hpow, div_eq_mul_inv]

private lemma checkGrh18Box_sound {stepInv j eHi omHi em2Hi em2Lo : ℕ} {ev emu emv : Sci36} {b : PrimeBin18}
    (hPsi : PsiSchoenfeldBound19)
    (hc : GrhStepConsts36 stepInv eHi omHi em2Hi em2Lo)
    (hlo19 : 19 ≤ binLo stepInv j)
    (hEv : Real.exp (binHi stepInv j) ≤ sci36Val ev)
    (hEmu : Real.exp (-(binLo stepInv j / 2)) ≤ sci36Val emu)
    (hEmv : Real.exp (-(binHi stepInv j / 2)) ≤ sci36Val emv)
    (hchk : checkGrh18Box stepInv j omHi em2Hi em2Lo ev emu emv b = true) :
    PrimeBin18Valid stepInv j b := by
  have hs : 0 < stepInv := hc.hstep
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo19; rw [le_div_iff₀ hsR] at hlo19
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo19
    lia
  set k := j - 1
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hM36_nat : 0 < M36 := by unfold M36; decide
  have hM36_pos : (0 : ℝ) < (M36 : ℝ) := Nat.cast_pos.mpr hM36_nat
  have hE8_pos : (0 : ℝ) < (E8 : ℝ) := by unfold E8; norm_num
  have hM36_eq : (M36 : ℝ) = (S28 : ℝ) * (E8 : ℝ) := by unfold M36 S28 E8; norm_num
  have hhi_sub_lo : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binHi binLo
    have hj_cast : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [← sub_div, hj_cast]
  have huv : binLo stepInv j ≤ binHi stepInv j := by linarith [div_pos zero_lt_one hsR]
  have hstep1 : binHi stepInv j ≤ binLo stepInv j + 1 := by
    have : 1 / (stepInv : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs)
    linarith
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / (k : ℝ) := by
    unfold binHi binLo
    have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]
    dsimp only [k] at hkR ⊢
    field_simp [hkR.ne']
  unfold checkGrh18Box at hchk
  simp only [Bool.and_eq_true, List.isEmpty_iff, bleInt_eq, Nat.ble_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hempty, hExpU⟩, hExpV⟩, hokCnt⟩, hmassNN⟩, hokMass⟩, hsurvPos⟩, hokSurvR⟩, hokSurv⟩
  set shV := (-36 - emv.exp10).toNat
  set shU := (-36 - emu.exp10).toNat
  set p10V := 10 ^ shV
  set p10U := 10 ^ shU
  have hp10V_pos : 0 < p10V := Nat.pow_pos (by decide)
  have hp10U_pos : 0 < p10U := Nat.pow_pos (by decide)
  have hp10VR : (0 : ℝ) < (p10V : ℝ) := Nat.cast_pos.mpr hp10V_pos
  have hp10UR : (0 : ℝ) < (p10U : ℝ) := Nat.cast_pos.mpr hp10U_pos
  have hEmv_div : Real.exp (-(binHi stepInv j / 2)) ≤ (emv.mant : ℝ) / ((M36 : ℝ) * (p10V : ℝ)) := by
    have hp : (p10V : ℝ) = (10 : ℝ) ^ (-36 - emv.exp10).toNat := by dsimp [p10V, shV]; push_cast; rfl
    rw [hp]; rwa [sci36Val_eq_div_pow10 hExpV] at hEmv
  have hEmu_div : Real.exp (-(binLo stepInv j / 2)) ≤ (emu.mant : ℝ) / ((M36 : ℝ) * (p10U : ℝ)) := by
    have hp : (p10U : ℝ) = (10 : ℝ) ^ (-36 - emu.exp10).toNat := by dsimp [p10U, shU]; push_cast; rfl
    rw [hp]; rwa [sci36Val_eq_div_pow10 hExpU] at hEmu
  have hEmu_sq : Real.exp (-binLo stepInv j) ≤ ((emu.mant * emu.mant : ℕ) : ℝ) / (((M36 : ℝ) * (p10U : ℝ)) ^ 2) := by
    have hsq : Real.exp (-binLo stepInv j) = Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(binLo stepInv j / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq]
    have hm := mul_le_mul hEmu_div hEmu_div (Real.exp_pos _).le (by positivity)
    rw [div_mul_div_comm] at hm
    rw [sq ((M36 : ℝ) * (p10U : ℝ))]
    push_cast; exact hm
  -- Count bound
  have hRestCount : SciHi18.MemUpper
      ((oddPrimesInBin (binLo stepInv j) (binHi stepInv j) \ b.smallPrimes.toFinset).card : ℝ)
      b.restCountHi := by
    rw [hempty, List.toFinset_nil, Finset.sdiff_empty]
    by_cases hbm : 0 ≤ b.restCountHi.mant
    · simp only [hbm, ↓reduceIte] at hokCnt
      refine ⟨hbm, ?_⟩
      set cntErr36 := ceilDiv36 (199 * emv.mant * (j * j * M36 + k * k * em2Hi))
        (5000 * stepInv * stepInv * M36 * p10V)
      have hcnt_psi := oddPrimeBinCount_le_of_psi hPsi hlo19 huv
      unfold oddPrimeBinCount at hcnt_psi
      have hsub_half : (binHi stepInv j - binLo stepInv j) / 2 = 1 / (2 * (stepInv : ℝ)) := by
        rw [hhi_sub_lo]; field_simp [hsR.ne']
      have hterm_err : (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
          (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) ≤
          (cntErr36 : ℝ) / (M36 : ℝ) := by
        rw [hsub_half]
        have hbr : binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
            ((j * j * M36 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M36 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hc.hEmHi (sq_nonneg (binLo stepInv j))
          have h2 : binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * ((em2Hi : ℝ) / (M36 : ℝ)) =
              ((j * j * M36 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M36 : ℝ)) := by
            unfold binHi binLo; dsimp [k]; push_cast; field_simp [hsR.ne', hM36_pos.ne']
          linarith
        have hbr_nn : 0 ≤ binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by positivity
        have hcd := le_ceilDiv36_real (199 * emv.mant * (j * j * M36 + k * k * em2Hi))
          (5000 * stepInv * stepInv * M36 * p10V) (by positivity)
        calc (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
              (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))))
            ≤ (199 / 5000 : ℝ) * ((emv.mant : ℝ) / ((M36 : ℝ) * (p10V : ℝ))) *
                (((j * j * M36 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M36 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hEmv_div (by norm_num)) hbr hbr_nn (by positivity)
          _ = (((199 * emv.mant * (j * j * M36 + k * k * em2Hi) : ℕ) : ℝ) /
                ((5000 * stepInv * stepInv * M36 * p10V : ℕ) : ℝ)) / (M36 : ℝ) := by
              push_cast; field_simp [hsR.ne', hM36_pos.ne', hp10VR.ne']
          _ ≤ (cntErr36 : ℝ) / (M36 : ℝ) := div_le_div_of_nonneg_right hcd hM36_pos.le
      have hom : 1 - Real.exp (-(binHi stepInv j - binLo stepInv j)) ≤ (omHi : ℝ) / (M36 : ℝ) := by
        rw [hhi_sub_lo]; exact hc.hOM
      have htot_br : (1 - Real.exp (-(binHi stepInv j - binLo stepInv j))) +
          (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
            (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) ≤
          ((omHi + cntErr36 : ℕ) : ℝ) / (M36 : ℝ) := by
        push_cast; rw [add_div]; linarith
      have htot_nn : 0 ≤ (1 - Real.exp (-(binHi stepInv j - binLo stepInv j))) +
          (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
            (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) := by
        have h1 : Real.exp (-(binHi stepInv j - binLo stepInv j)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have h2 : 0 ≤ (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
            (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) := by positivity
        linarith
      have hstep1 : ((oddPrimesInBin (binLo stepInv j) (binHi stepInv j)).card : ℝ) ≤
          ((ev.mant * (omHi + cntErr36) * stepInv : ℕ) : ℝ) / ((M36 * k : ℕ) : ℝ) * (10 : ℝ) ^ ev.exp10 := by
        have hlo_eq : binLo stepInv j = (k : ℝ) / (stepInv : ℝ) := by unfold binLo; rfl
        have hnum := mul_le_mul hEv htot_br htot_nn (by unfold sci36Val; positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ binLo stepInv j by linarith)
        refine hcnt_psi.trans (hdiv.trans ?_)
        unfold sci36Val; rw [hlo_eq]; push_cast
        have : (ev.mant : ℝ) * (10 : ℝ) ^ ev.exp10 * (((omHi : ℝ) + (cntErr36 : ℝ)) / (M36 : ℝ)) /
            ((k : ℝ) / (stepInv : ℝ)) =
            (ev.mant : ℝ) * ((omHi : ℝ) + (cntErr36 : ℝ)) * (stepInv : ℝ) / ((M36 : ℝ) * (k : ℝ)) *
              (10 : ℝ) ^ ev.exp10 := by field_simp [hsR.ne', hkR.ne', hM36_pos.ne']
        exact this.le
      have htoNat : ((b.restCountHi.mant.toNat : ℕ) : ℝ) = (b.restCountHi.mant : ℝ) := by
        have : (b.restCountHi.mant.toNat : ℤ) = b.restCountHi.mant := Int.toNat_of_nonneg hbm
        exact_mod_cast this
      have h10_pos : (0 : ℝ) < (10 : ℝ) := by norm_num
      unfold SciHi18.val
      refine hstep1.trans ?_
      rw [mul_comm _ ((10 : ℝ) ^ ev.exp10), mul_div_assoc', div_le_iff₀ (by positivity)]
      by_cases hexp : ev.exp10 ≤ b.restCountHi.exp10
      · simp only [hexp, ↓reduceIte, Nat.ble_eq] at hokCnt
        have hR : ((ev.mant * (omHi + cntErr36) * stepInv : ℕ) : ℝ) ≤
            ((b.restCountHi.mant.toNat * M36 * k : ℕ) : ℝ) * (10 : ℝ) ^ (b.restCountHi.exp10 - ev.exp10).toNat := by
          exact_mod_cast hokCnt
        have hdiff : ((b.restCountHi.exp10 - ev.exp10).toNat : ℤ) = b.restCountHi.exp10 - ev.exp10 :=
          Int.toNat_of_nonneg (by lia)
        have hpow : (10 : ℝ) ^ ev.exp10 * (10 : ℝ) ^ (b.restCountHi.exp10 - ev.exp10).toNat =
            (10 : ℝ) ^ b.restCountHi.exp10 := by
          rw [← zpow_natCast, hdiff, ← zpow_add₀ h10_pos.ne']; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left hR (zpow_nonneg h10_pos.le ev.exp10)
        push_cast at hmul ⊢
        rw [htoNat] at hmul
        calc (10 : ℝ) ^ ev.exp10 * ((ev.mant : ℝ) * ((omHi : ℝ) + (cntErr36 : ℝ)) * (stepInv : ℝ))
            ≤ (10 : ℝ) ^ ev.exp10 * ((b.restCountHi.mant : ℝ) * (M36 : ℝ) * (k : ℝ) *
                (10 : ℝ) ^ (b.restCountHi.exp10 - ev.exp10).toNat) := hmul
          _ = (b.restCountHi.mant : ℝ) * ((10 : ℝ) ^ ev.exp10 * (10 : ℝ) ^ (b.restCountHi.exp10 - ev.exp10).toNat) *
                ((M36 : ℝ) * (k : ℝ)) := by ring
          _ = (b.restCountHi.mant : ℝ) * (10 : ℝ) ^ b.restCountHi.exp10 * ((M36 : ℝ) * (k : ℝ)) := by rw [hpow]
      · simp only [hexp, ↓reduceIte, Nat.ble_eq] at hokCnt
        have hR : ((ev.mant * (omHi + cntErr36) * stepInv : ℕ) : ℝ) *
            (10 : ℝ) ^ (ev.exp10 - b.restCountHi.exp10).toNat ≤
            ((b.restCountHi.mant.toNat * M36 * k : ℕ) : ℝ) := by
          exact_mod_cast hokCnt
        have hdiff : ((ev.exp10 - b.restCountHi.exp10).toNat : ℤ) = ev.exp10 - b.restCountHi.exp10 :=
          Int.toNat_of_nonneg (by lia)
        have hpow : (10 : ℝ) ^ ev.exp10 =
            (10 : ℝ) ^ b.restCountHi.exp10 * (10 : ℝ) ^ (ev.exp10 - b.restCountHi.exp10).toNat := by
          rw [← zpow_natCast, hdiff, ← zpow_add₀ h10_pos.ne']; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left hR (zpow_nonneg h10_pos.le b.restCountHi.exp10)
        push_cast at hmul ⊢
        rw [htoNat] at hmul
        rw [hpow]
        calc (10 : ℝ) ^ b.restCountHi.exp10 * (10 : ℝ) ^ (ev.exp10 - b.restCountHi.exp10).toNat *
              ((ev.mant : ℝ) * ((omHi : ℝ) + (cntErr36 : ℝ)) * (stepInv : ℝ))
            = (10 : ℝ) ^ b.restCountHi.exp10 *
                (((ev.mant : ℝ) * ((omHi : ℝ) + (cntErr36 : ℝ)) * (stepInv : ℝ)) *
                 (10 : ℝ) ^ (ev.exp10 - b.restCountHi.exp10).toNat) := by ring
          _ ≤ (10 : ℝ) ^ b.restCountHi.exp10 * ((b.restCountHi.mant : ℝ) * (M36 : ℝ) * (k : ℝ)) := hmul
          _ = (b.restCountHi.mant : ℝ) * (10 : ℝ) ^ b.restCountHi.exp10 * ((M36 : ℝ) * (k : ℝ)) := by ring
    · simp only [hbm, ↓reduceIte] at hokCnt; cases hokCnt
  -- Mass upper bound: oddPrimeBinMass <= log(v/u) + errHi36 / M36
  set aNum := (3 * k + 6 * stepInv) * M36 - (j + 6 * stepInv) * em2Lo
  set errPsi36 := ceilDiv36 (199 * emu.mant * aNum) (5000 * stepInv * M36 * p10U)
  set errDisc36 := ceilDiv36 (8 * stepInv * emu.mant * emu.mant) (k * M36 * p10U * p10U)
  set errHi36 := errPsi36 + errDisc36
  have haNum_le : (j + 6 * stepInv) * em2Lo ≤ (3 * k + 6 * stepInv) * M36 := by
    have hem2_le : em2Lo ≤ M36 := by
      have h1 : (em2Lo : ℝ) / (M36 : ℝ) ≤ 1 :=
        hc.hEmLo.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      rw [div_le_one hM36_pos] at h1
      exact_mod_cast h1
    have hj_le : j + 6 * stepInv ≤ 3 * k + 6 * stepInv := by dsimp [k]; lia
    exact Nat.mul_le_mul hj_le hem2_le
  have herrPsi_bd :
      (199 / 5000 : ℝ) * ((3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
        (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2))) ≤
      (errPsi36 : ℝ) / (M36 : ℝ) := by
    have hexp_fac : Real.exp (-(binHi stepInv j / 2)) =
        Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
      rw [← Real.exp_add]; congr 1
      have : binHi stepInv j = binLo stepInv j + 1 / (stepInv : ℝ) := by linarith
      rw [this]; field_simp [hsR.ne']; ring
    rw [hexp_fac]
    have hfact : (3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
        (binHi stepInv j + 6) * (Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(1 / (2 * (stepInv : ℝ))))) =
        Real.exp (-(binLo stepInv j / 2)) *
          ((3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ))))) := by ring
    rw [hfact]
    have hbr : (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
        (aNum : ℝ) / ((stepInv : ℝ) * (M36 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hc.hEmLo (show 0 ≤ binHi stepInv j + 6 by linarith)
      have h2 : (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * ((em2Lo : ℝ) / (M36 : ℝ)) =
          (aNum : ℝ) / ((stepInv : ℝ) * (M36 : ℝ)) := by
        dsimp [aNum]; rw [Nat.cast_sub haNum_le]; unfold binLo binHi; dsimp [k]
        push_cast; field_simp [hsR.ne', hM36_pos.ne']
      linarith
    have hbr_nn : 0 ≤ (3 * binLo stepInv j + 6) -
        (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
      have h1 : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h2 := mul_le_of_le_one_right (show 0 ≤ binHi stepInv j + 6 by linarith) h1
      linarith
    have hcd := le_ceilDiv36_real (199 * emu.mant * aNum) (5000 * stepInv * M36 * p10U) (by positivity)
    calc (199 / 5000 : ℝ) * (Real.exp (-(binLo stepInv j / 2)) *
            ((3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ))))))
        ≤ (199 / 5000 : ℝ) * (((emu.mant : ℝ) / ((M36 : ℝ) * (p10U : ℝ))) *
            ((aNum : ℝ) / ((stepInv : ℝ) * (M36 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hEmu_div hbr hbr_nn (by positivity)) (by norm_num)
      _ = (((199 * emu.mant * aNum : ℕ) : ℝ) / ((5000 * stepInv * M36 * p10U : ℕ) : ℝ)) / (M36 : ℝ) := by
          push_cast; field_simp [hsR.ne', hM36_pos.ne', hp10UR.ne']
      _ ≤ (errPsi36 : ℝ) / (M36 : ℝ) := div_le_div_of_nonneg_right hcd hM36_pos.le
  have herrDisc_bd : 8 / (binLo stepInv j * Real.exp (binLo stepInv j)) ≤ (errDisc36 : ℝ) / (M36 : ℝ) := by
    have hcd := le_ceilDiv36_real (8 * stepInv * emu.mant * emu.mant) (k * M36 * p10U * p10U) (by positivity)
    calc 8 / (binLo stepInv j * Real.exp (binLo stepInv j))
        = (8 / binLo stepInv j) * Real.exp (-binLo stepInv j) := by
          rw [Real.exp_neg]; field_simp [(show binLo stepInv j ≠ 0 by linarith), (Real.exp_pos _).ne']
      _ ≤ (8 / binLo stepInv j) * (((emu.mant * emu.mant : ℕ) : ℝ) / (((M36 : ℝ) * (p10U : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hEmu_sq (by positivity)
      _ = (((8 * stepInv * emu.mant * emu.mant : ℕ) : ℝ) / ((k * M36 * p10U * p10U : ℕ) : ℝ)) / (M36 : ℝ) := by
          unfold binLo; dsimp [k]; push_cast; field_simp [hsR.ne', hkR.ne', hM36_pos.ne', hp10UR.ne']
      _ ≤ (errDisc36 : ℝ) / (M36 : ℝ) := div_le_div_of_nonneg_right hcd hM36_pos.le
  have hmass_ub : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ) := by
    have hpsi := oddPrimeBinMass_le_of_psi hPsi hlo19 huv hstep1
    have hadd : (errHi36 : ℝ) / (M36 : ℝ) = (errPsi36 : ℝ) / (M36 : ℝ) + (errDisc36 : ℝ) / (M36 : ℝ) := by
      dsimp [errHi36]; push_cast; ring
    linarith
  -- Mass check
  have hRestMass :
      (∑ p ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j) \ b.smallPrimes.toFinset,
        (1 : ℝ) / ((p : ℝ) - 1)) ≤ (b.restMassHi : ℝ) / (S28 : ℝ) := by
    rw [hempty, List.toFinset_nil, Finset.sdiff_empty]
    change oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ (b.restMassHi : ℝ) / (S28 : ℝ)
    have hlog := logOddHi36_deg13_le (k := k) (by lia)
    rw [← hlog_eq] at hlog
    have hmR : ((logOddHi36 k 6 1 k 0 + (errHi36 : ℤ) : ℤ) : ℝ) ≤ (b.restMassHi : ℝ) * (E8 : ℝ) := by
      exact_mod_cast hokMass
    have h1 : Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ) ≤
        ((logOddHi36 k 6 1 k 0 + (errHi36 : ℤ) : ℤ) : ℝ) / (M36 : ℝ) := by
      push_cast; rw [add_div]; linarith
    have h2 : ((logOddHi36 k 6 1 k 0 + (errHi36 : ℤ) : ℤ) : ℝ) / (M36 : ℝ) ≤ (b.restMassHi : ℝ) / (S28 : ℝ) := by
      rw [hM36_eq, div_le_div_iff₀ (mul_pos S28_real_pos hE8_pos) S28_real_pos]
      nlinarith only [hmR, S28_real_pos]
    exact hmass_ub.trans (h1.trans h2)
  -- Survival check
  have hSurvLe : (b.survLo18 : ℝ) / (S28 : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
    set err3eu36 := ceilDiv36 (3 * emu.mant * emu.mant) (M36 * p10U * p10U)
    set errSLo36 := errHi36 + err3eu36
    have h3eu : 3 * Real.exp (-binLo stepInv j) ≤ (err3eu36 : ℝ) / (M36 : ℝ) := by
      have hcd := le_ceilDiv36_real (3 * emu.mant * emu.mant) (M36 * p10U * p10U) (by positivity)
      calc 3 * Real.exp (-binLo stepInv j)
          ≤ 3 * (((emu.mant * emu.mant : ℕ) : ℝ) / (((M36 : ℝ) * (p10U : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hEmu_sq (by norm_num)
        _ = (((3 * emu.mant * emu.mant : ℕ) : ℝ) / ((M36 * p10U * p10U : ℕ) : ℝ)) / (M36 : ℝ) := by
            push_cast; field_simp [hM36_pos.ne', hp10UR.ne']
        _ ≤ (err3eu36 : ℝ) / (M36 : ℝ) := div_le_div_of_nonneg_right hcd hM36_pos.le
    have h1 : (b.survLo18 : ℝ) / (S28 : ℝ) ≤ ((k : ℝ) / (j : ℝ)) * (1 - (errSLo36 : ℝ) / (M36 : ℝ)) := by
      have hsR : (b.survLo18 : ℝ) * (j : ℝ) * (E8 : ℝ) ≤
          (k : ℝ) * ((M36 - errSLo36 : ℕ) : ℝ) := by exact_mod_cast hokSurv
      rw [Nat.cast_sub hokSurvR] at hsR
      rw [div_le_iff₀ S28_real_pos]
      have heq : ((k : ℝ) / (j : ℝ)) * (1 - (errSLo36 : ℝ) / (M36 : ℝ)) * (S28 : ℝ) =
          ((k : ℝ) * ((M36 : ℝ) - (errSLo36 : ℝ))) / ((j : ℝ) * (E8 : ℝ)) := by
        rw [hM36_eq]; field_simp [hjR.ne', S28_real_pos.ne', hE8_pos.ne']
      rw [heq, le_div_iff₀ (by positivity)]
      linarith
    set m := 1 / (Real.exp (binLo stepInv j) - 1)
    have hexp_u : (178482300 : ℝ) < Real.exp (binLo stepInv j) :=
      lt_of_lt_of_le exp_19_gt_178482300 (Real.exp_le_exp.mpr hlo19)
    have hm_le : m ≤ 2 * Real.exp (-binLo stepInv j) := by
      dsimp [m]; rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.exp_pos _)]
      linarith
    have hm_tiny : m ≤ 1 / 1000000 := by
      dsimp [m]; rw [div_le_iff₀ (by linarith)]; linarith
    have hdiv_le : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) / (1 - m) ≤
        Real.log (binHi stepInv j / binLo stepInv j) + (errSLo36 : ℝ) / (M36 : ℝ) := by
      have h1m : 0 < 1 - m := by linarith
      rw [div_le_iff₀ h1m]
      have hlog_nn : 0 ≤ Real.log (binHi stepInv j / binLo stepInv j) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr huv)
      have herrHi_le1 : (errHi36 : ℝ) / (M36 : ℝ) ≤ 1 := by
        have : errHi36 ≤ M36 := by dsimp [errSLo36] at hokSurvR; lia
        rw [div_le_one hM36_pos]; exact_mod_cast this
      have hsum_le : Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ) ≤ 11 / 10 := by
        have hlog19 : Real.log (binHi stepInv j / binLo stepInv j) ≤ 1 / 19 := by
          rw [hlog_eq]
          have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (k : ℝ) by positivity)
          have hk19 : (19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 19 ≤ k by dsimp [k]; lia)
          have h2' : 1 / (k : ℝ) ≤ 1 / 19 := one_div_le_one_div_of_le (by norm_num) hk19
          linarith
        linarith
      have hmul_m2 : m * (Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ)) ≤
          (22 / 10 : ℝ) * Real.exp (-binLo stepInv j) := by
        calc m * (Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ))
            ≤ (2 * Real.exp (-binLo stepInv j)) * (11 / 10) :=
              mul_le_mul hm_le hsum_le (by positivity) (by positivity)
          _ = (22 / 10 : ℝ) * Real.exp (-binLo stepInv j) := by ring
      have hsum_err : (errSLo36 : ℝ) / (M36 : ℝ) =
          (errHi36 : ℝ) / (M36 : ℝ) + (err3eu36 : ℝ) / (M36 : ℝ) := by
        dsimp [errSLo36]; push_cast; ring
      have hdiff_ge : 3 * Real.exp (-binLo stepInv j) ≤ (errSLo36 : ℝ) / (M36 : ℝ) - (errHi36 : ℝ) / (M36 : ℝ) := by
        linarith
      have hprod_ge : (999 / 1000 : ℝ) * (3 * Real.exp (-binLo stepInv j)) ≤
          (1 - m) * ((errSLo36 : ℝ) / (M36 : ℝ) - (errHi36 : ℝ) / (M36 : ℝ)) :=
        mul_le_mul (by linarith) hdiff_ge (by positivity) (by linarith)
      have heq_alg : (Real.log (binHi stepInv j / binLo stepInv j) + (errSLo36 : ℝ) / (M36 : ℝ)) * (1 - m) =
          (Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ)) +
          (1 - m) * ((errSLo36 : ℝ) / (M36 : ℝ) - (errHi36 : ℝ) / (M36 : ℝ)) -
          m * (Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ)) := by ring
      rw [heq_alg]
      linarith [Real.exp_pos (-binLo stepInv j)]
    have hexp_log : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) = (k : ℝ) / (j : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div]
      unfold binLo binHi; rw [div_div_div_cancel_right₀ hsR.ne']
    have hexp_step : ((k : ℝ) / (j : ℝ)) * (1 - (errSLo36 : ℝ) / (M36 : ℝ)) ≤
        Real.exp (-(oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) / (1 - m))) := by
      have h2 : 1 - (errSLo36 : ℝ) / (M36 : ℝ) ≤ Real.exp (-((errSLo36 : ℝ) / (M36 : ℝ))) := by
        linarith [Real.add_one_le_exp (-((errSLo36 : ℝ) / (M36 : ℝ)))]
      calc ((k : ℝ) / (j : ℝ)) * (1 - (errSLo36 : ℝ) / (M36 : ℝ))
          ≤ Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) *
              Real.exp (-((errSLo36 : ℝ) / (M36 : ℝ))) := by
            rw [hexp_log]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) + (errSLo36 : ℝ) / (M36 : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hdiv_le)
    exact (h1.trans hexp_step).trans (oddPrimeBinSurvival_ge_of_exp_lo (by linarith))
  refine ⟨?_, ?_, hRestCount, hRestMass, hmassNN, by lia, hSurvLe⟩
  · rw [hempty]; exact List.nodup_nil
  · intro p hp; rw [hempty] at hp; cases hp

private lemma checkGrh18Range_sound {stepInv jStart eHi omHi em2Hi em2Lo : ℕ}
    (hPsi : PsiSchoenfeldBound19)
    (hc : GrhStepConsts36 stepInv eHi omHi em2Hi em2Lo)
    (hjStart : 19 * stepInv + 1 ≤ jStart) :
    ∀ (rem j0 : ℕ) (evPrev emu : Sci36),
      1 ≤ j0 →
      Real.exp (binLo stepInv j0) ≤ sci36Val evPrev →
      Real.exp (-(binLo stepInv j0 / 2)) ≤ sci36Val emu →
      checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo rem j0 evPrev emu = true →
      ∀ j, jStart ≤ j → j0 ≤ j → j < j0 + rem →
        PrimeBin18Valid stepInv j (bins18For stepInv j)
  | 0, _, _, _, _, _, _, _, _, _, hj1, hj2 => by lia
  | rem + 1, j0, evPrev, emu, hj0, hEvPrev, hEmu, hchk, j, hjs, hj1, hj2 => by
    unfold checkGrh18Range at hchk
    have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hc.hstep
    have hhi_eq : binHi stepInv j0 = binLo stepInv j0 + 1 / (stepInv : ℝ) := by
      unfold binHi binLo
      have : (j0 : ℝ) = ((j0 - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hj0, Nat.cast_one]; ring
      rw [this, add_div]
    have hEv : Real.exp (binHi stepInv j0) ≤ sci36Val (stepEv36 eHi evPrev) := by
      rw [hhi_eq]; exact stepEv36_le hEvPrev hc.hE
    have hEmv : Real.exp (-(binHi stepInv j0 / 2)) ≤ sci36Val (stepEm36 em2Hi emu) := by
      have heq : -(binHi stepInv j0 / 2) = -(binLo stepInv j0 / 2) + -(1 / (2 * (stepInv : ℝ))) := by
        rw [hhi_eq]; field_simp [hsR.ne']; ring
      rw [heq]; exact stepEm36_le hEmu hc.hEmHi
    have hlo_next : binLo stepInv (j0 + 1) = binHi stepInv j0 := by
      unfold binLo binHi; simp
    dsimp only at hchk
    by_cases hge : jStart ≤ j0
    · have hgeb : Nat.ble jStart j0 = true := Nat.ble_eq.mpr hge
      rw [hgeb] at hchk
      simp only [↓reduceIte] at hchk
      split_ifs at hchk with hbox
      · rcases eq_or_lt_of_le hj1 with rfl | hlt
        · have hlo19 : 19 ≤ binLo stepInv j0 := by
            unfold binLo; rw [le_div_iff₀ hsR]
            exact_mod_cast (show 19 * stepInv ≤ j0 - 1 by lia)
          exact checkGrh18Box_sound hPsi hc hlo19 hEv hEmu hEmv hbox
        · exact checkGrh18Range_sound hPsi hc hjStart rem (j0 + 1)
            (stepEv36 eHi evPrev) (stepEm36 em2Hi emu) (by lia)
            (by rwa [hlo_next]) (by rwa [hlo_next]) hchk j hjs hlt (by lia)
    · have hgeb : Nat.ble jStart j0 = false := by
        cases h : Nat.ble jStart j0
        · rfl
        · exact False.elim (hge (Nat.ble_eq.mp h))
      rw [hgeb] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hlt : j0 < j := by lia
      exact checkGrh18Range_sound hPsi hc hjStart rem (j0 + 1)
        (stepEv36 eHi evPrev) (stepEm36 em2Hi emu) (by lia)
        (by rwa [hlo_next]) (by rwa [hlo_next]) hchk j hjs hlt (by lia)

private lemma initSci36_val : sci36Val initSci36 = 1 := by
  unfold sci36Val initSci36 M36
  norm_num

private lemma bins18_grh_valid_of_range {stepInv jStart jEnd eHi omHi em2Hi em2Lo : ℕ}
    (hPsi : PsiSchoenfeldBound19)
    (hc : GrhStepConsts36 stepInv eHi omHi em2Hi em2Lo)
    (hjStart : 19 * stepInv + 1 ≤ jStart)
    (hchk : checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo jEnd 1 initSci36 initSci36 = true) :
    ∀ j, jStart ≤ j → j ≤ jEnd → PrimeBin18Valid stepInv j (bins18For stepInv j) := by
  intro j hjs hje
  have hlo1 : binLo stepInv 1 = 0 := by unfold binLo; simp
  exact checkGrh18Range_sound hPsi hc hjStart jEnd 1 initSci36 initSci36 le_rfl
    (by rw [hlo1, Real.exp_zero, initSci36_val])
    (by rw [hlo1, zero_div, neg_zero, Real.exp_zero, initSci36_val])
    hchk j hjs (by lia) (by lia)

/-! ## Section 4: Master Exported Theorem `bins18Valid_of_grh` -/

/-- Certified pure-GRH validity of ALL `900` high-precision prime bins in `bins18For`
    (`si ∈ {16, 8, 4, 2, 1}`), combining exact bitmask extraction (`u ≤ 9` + mixed `u = 9`),
    `P36` exact/wide-SWAR sieve (`9 < u ≤ 19`), and `M36` Schoenfeld GRH bounds (`u > 19`). -/
theorem bins18Valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    (∀ j, 1 ≤ j → j ≤ 76 → PrimeBin18Valid 16 j (bins18For 16 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 174 → PrimeBin18Valid 8 j (bins18For 8 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 132 → PrimeBin18Valid 4 j (bins18For 4 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 170 → PrimeBin18Valid 2 j (bins18For 2 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 348 → PrimeBin18Valid 1 j (bins18For 1 j)) := by
  have hPsi : PsiSchoenfeldBound19 := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact bins18_small_valid_of_range (by decide) (by decide) (by decide) check_bins18_small_16
  · intro j hj1 hj2
    by_cases h1 : j ≤ 73
    · exact bins18_small_valid_of_range (by decide) (by decide) (by decide) check_bins18_small_8 j hj1 h1
    · by_cases h2 : j ≤ 152
      · exact bins18_u19_valid_8 j (by lia) h2
      · exact bins18_grh_valid_of_range hPsi consts36_8 (by decide) check_bins18_grh_8 j (by lia) hj2
  · intro j hj1 hj2
    by_cases h1 : j ≤ 37
    · exact bins18_small_valid_of_range (by decide) (by decide) (by decide) check_bins18_small_4 j hj1 h1
    · by_cases h2 : j ≤ 76
      · exact bins18_u19_valid_4 j (by lia) h2
      · exact bins18_grh_valid_of_range hPsi consts36_4 (by decide) check_bins18_grh_4 j (by lia) hj2
  · intro j hj1 hj2
    by_cases h1 : j ≤ 19
    · exact bins18_small_valid_of_range (by decide) (by decide) (by decide) check_bins18_small_2 j hj1 h1
    · by_cases h2 : j ≤ 38
      · exact bins18_u19_valid_2 j (by lia) h2
      · exact bins18_grh_valid_of_range hPsi consts36_2 (by decide) check_bins18_grh_2 j (by lia) hj2
  · intro j hj1 hj2
    by_cases h1 : j ≤ 10
    · exact bins18_small_valid_of_range (by decide) (by decide) (by decide) check_bins18_small_1 j hj1 h1
    · by_cases h2 : j ≤ 19
      · exact bins18_u19_valid_1 j (by lia) h2
      · exact bins18_grh_valid_of_range hPsi consts36_1 (by decide) check_bins18_grh_1 j (by lia) hj2

end BuchstabSwitchingK2.FiniteSlabs
