import BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness
import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Kernel Odd-Bitmask Sieve Soundness & `u ≤ 19` Grid Certification (`PrimeBitmaskSieve.lean`)

Proves end-to-end mathematical soundness of the zero-Mathlib GMP bitmask sieve & grouped SWAR
engine (`PrimeBitmaskSieveCore.lean`) and combines all 16 parallel `decide +kernel` shards
(`PGridShards/Shard01..16.lean`) to certify **all `570 / 570` prime bins with `u ≤ 19`**
(`p ≤ 178,482,300 < 13,368²`) across all five shared grids (`sharedGrid16`, `sharedGrid8`,
`sharedGrid4`, `sharedGrid2`, `sharedGrid1`, and `sharedGridExt1`) with:
- Zero unfinished proofs, zero custom axioms, pure kernel verification (no unsafe evaluation bypasses);
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` ONLY.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

/-! ## Section 1: Odd-Index Prime Sets & `ElemSummaryValid` -/

/-- Set of odd indices `i ∈ [L0, L1)` for which `2 * i + 1` is prime. -/
def oddPrimesIdx (L0 L1 : ℕ) : Finset ℕ :=
  (Finset.Ico L0 L1).filter (fun i => (2 * i + 1).Prime)

private lemma oddPrimesIdx_empty {L0 L1 : ℕ} (h : L1 ≤ L0) : oddPrimesIdx L0 L1 = ∅ := by
  unfold oddPrimesIdx
  rw [Finset.Ico_eq_empty (by lia), Finset.filter_empty]

private lemma oddPrimesIdx_disjoint {L0 L1 L2 : ℕ} :
    Disjoint (oddPrimesIdx L0 L1) (oddPrimesIdx L1 L2) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi1).1).2
  have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi2).1).1
  lia

private lemma oddPrimesIdx_union {L0 L1 L2 : ℕ} (h01 : L0 ≤ L1) (h12 : L1 ≤ L2) :
    oddPrimesIdx L0 L1 ∪ oddPrimesIdx L1 L2 = oddPrimesIdx L0 L2 := by
  ext i
  simp only [oddPrimesIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
    · exact ⟨⟨ha, hb.trans_le h12⟩, hp⟩
    · exact ⟨⟨h01.trans ha, hb⟩, hp⟩
  · rintro ⟨⟨ha, hb⟩, hp⟩
    by_cases h : i < L1
    · exact Or.inl ⟨⟨ha, h⟩, hp⟩
    · exact Or.inr ⟨⟨by lia, hb⟩, hp⟩

/-- Bijection between `oddPrimesIdx ((A + 1) / 2) ((B + 1) / 2)` and `oddPrimesIoc A B` for `1 ≤ A`. -/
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

/-- Mathematical validity of an `ElemSummary` over odd primes in `(A, B]`. -/
structure ElemSummaryValid (A B : ℕ) (s : ElemSummary) : Prop where
  cnt_eq  : s.cnt = (oddPrimesIoc A B).card
  mLo_le  : (s.mLo : ℝ) / (PREC20 : ℝ) ≤ ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1)
  mHi_ge  : ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1) ≤ (s.mHi : ℝ) / (PREC20 : ℝ)
  sqLo_le : (s.sqLo : ℝ) / (PREC20 : ℝ) ≤ ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
  sqHi_ge : ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (s.sqHi : ℝ) / (PREC20 : ℝ)
  sLo_le  : (s.sLo : ℝ) / (PREC20 : ℝ) ≤ ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1))
  sHi_ge  : ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ (s.sHi : ℝ) / (PREC20 : ℝ)

/-- Index-level validity of an `ElemSummary` over `oddPrimesIdx L0 L1` (`1 ≤ L0`). -/
structure ElemSummaryValidIdx (L0 L1 : ℕ) (s : ElemSummary) : Prop where
  cnt_eq  : s.cnt = (oddPrimesIdx L0 L1).card
  mLo_le  : (s.mLo : ℝ) / (PREC20 : ℝ) ≤ ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / (2 * (i : ℝ))
  mHi_ge  : ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / (2 * (i : ℝ)) ≤ (s.mHi : ℝ) / (PREC20 : ℝ)
  sqLo_le : (s.sqLo : ℝ) / (PREC20 : ℝ) ≤
      ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ)))
  sqHi_ge : ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ))) ≤
      (s.sqHi : ℝ) / (PREC20 : ℝ)
  sLo_nn  : 0 ≤ s.sLo
  sLo_le  : (s.sLo : ℝ) / (PREC20 : ℝ) ≤
      ∏ i ∈ oddPrimesIdx L0 L1, (1 - (1 : ℝ) / (2 * (i : ℝ)))
  sHi_ge  : ∏ i ∈ oddPrimesIdx L0 L1, (1 - (1 : ℝ) / (2 * (i : ℝ))) ≤ (s.sHi : ℝ) / (PREC20 : ℝ)

private lemma elemSummaryValid_of_idx {A B : ℕ} {s : ElemSummary} (hA : 1 ≤ A)
    (h : ElemSummaryValidIdx ((A + 1) / 2) ((B + 1) / 2) s) :
    ElemSummaryValid A B s := by
  have himg := oddPrimesIoc_eq_image_idx (B := B) hA
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := fun _ _ h => by lia
  have hcast : ∀ i : ℕ, (((2 * i + 1 : ℕ) : ℝ) - 1) = 2 * (i : ℝ) := fun i => by push_cast; ring
  have hcast2 : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ℝ) = 2 * (i : ℝ) + 1 := fun i => by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [himg, Finset.card_image_of_injective _ hinj]; exact h.cnt_eq
  · rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast] using h.mLo_le
  · rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast] using h.mHi_ge
  · rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast, hcast2] using h.sqLo_le
  · rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast, hcast2] using h.sqHi_ge
  · rw [himg, Finset.prod_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast] using h.sLo_le
  · rw [himg, Finset.prod_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast] using h.sHi_ge

private lemma PREC20_pos_nat : 0 < PREC20 := by decide
private lemma PREC20_pos_real : (0 : ℝ) < (PREC20 : ℝ) := Nat.cast_pos.mpr PREC20_pos_nat
private lemma EXTRA10_pos_int : (0 : ℤ) < (EXTRA10 : ℤ) := by decide
private lemma PREC20_eq_scale_extra10 : (PREC20 : ℤ) = SCALE * (EXTRA10 : ℤ) := by decide

private lemma nat_div_real_le_sieve (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma le_ceilDivNat_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((ceilDivNat a b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  unfold ceilDivNat
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hmod; lia
  exact_mod_cast h1

private lemma floorDiv20_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ floorDiv20 x := by
  cases x with
  | ofNat n => unfold floorDiv20; exact Int.natCast_nonneg _
  | negSucc _ => omega

private lemma floorDiv20_real_le {x : ℤ} (hx : 0 ≤ x) :
    (floorDiv20 x : ℝ) ≤ (x : ℝ) / (PREC20 : ℝ) := by
  cases x with
  | ofNat n =>
    simp only [floorDiv20, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact nat_div_real_le_sieve n PREC20 PREC20_pos_nat
  | negSucc _ => omega

private lemma le_ceilDiv20_real {x : ℤ} (hx : 0 ≤ x) :
    (x : ℝ) / (PREC20 : ℝ) ≤ (ceilDiv20 x : ℝ) := by
  cases x with
  | ofNat n =>
    simp only [ceilDiv20, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact le_ceilDivNat_real n PREC20 PREC20_pos_nat
  | negSucc _ => omega

private lemma emptySummary_valid {A B : ℕ} (hBA : B ≤ A) : ElemSummaryValid A B emptySummary := by
  have hemp : oddPrimesIoc A B = ∅ := by
    unfold oddPrimesIoc; rw [Finset.Ioc_eq_empty (by lia), Finset.filter_empty]
  have hP : (PREC20 : ℝ) ≠ 0 := PREC20_pos_real.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [emptySummary, hemp, div_self hP]

private lemma emptySummary_validIdx {L0 L1 : ℕ} (h : L1 ≤ L0) :
    ElemSummaryValidIdx L0 L1 emptySummary := by
  have hemp := oddPrimesIdx_empty h
  have hP : (PREC20 : ℝ) ≠ 0 := PREC20_pos_real.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [emptySummary, hemp, div_self hP]

private lemma prod_oddPrimesIoc_nonneg (A B : ℕ) :
    0 ≤ ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
  refine Finset.prod_nonneg fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2.2; lia)
  have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

private lemma prod_oddPrimesIdx_nonneg {L0 L1 : ℕ} (hL0 : 1 ≤ L0) :
    0 ≤ ∏ i ∈ oddPrimesIdx L0 L1, (1 - (1 : ℝ) / (2 * (i : ℝ))) := by
  refine Finset.prod_nonneg fun i hi => ?_
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1; lia)
  have h1 : (1 : ℝ) / (2 * (i : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

private lemma mergeSummary_valid {A B C : ℕ} {s1 s2 : ElemSummary}
    (hAB : A ≤ B) (hBC : B ≤ C) (hs1_nn : 0 ≤ s1.sLo) (hs2_nn : 0 ≤ s2.sLo)
    (hv1 : ElemSummaryValid A B s1) (hv2 : ElemSummaryValid B C s2) :
    ElemSummaryValid A C (mergeSummary s1 s2) ∧ 0 ≤ (mergeSummary s1 s2).sLo := by
  have hdisj : Disjoint (oddPrimesIoc A B) (oddPrimesIoc B C) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    lia
  have hunion : oddPrimesIoc A B ∪ oddPrimesIoc B C = oddPrimesIoc A C := by
    ext p; simp only [oddPrimesIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hBC⟩, hp⟩
      · exact ⟨⟨hAB.trans_lt h1, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : p ≤ B
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
  have hP := PREC20_pos_real
  have hprod1_nn := prod_oddPrimesIoc_nonneg A B
  have hprod2_nn := prod_oddPrimesIoc_nonneg B C
  have hs1H_nn : 0 ≤ s1.sHi := by
    have : (0 : ℝ) ≤ (s1.sHi : ℝ) / (PREC20 : ℝ) := hprod1_nn.trans hv1.sHi_ge
    have : (0 : ℝ) ≤ (s1.sHi : ℝ) := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
    exact_mod_cast this
  have hs2H_nn : 0 ≤ s2.sHi := by
    have : (0 : ℝ) ≤ (s2.sHi : ℝ) / (PREC20 : ℝ) := hprod2_nn.trans hv2.sHi_ge
    have : (0 : ℝ) ≤ (s2.sHi : ℝ) := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
    exact_mod_cast this
  have hmulL_nn : 0 ≤ s1.sLo * s2.sLo := mul_nonneg hs1_nn hs2_nn
  have hmulH_nn : 0 ≤ s1.sHi * s2.sHi := mul_nonneg hs1H_nn hs2H_nn
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, floorDiv20_nonneg hmulL_nn⟩
  · simp only [mergeSummary, ← hunion, Finset.card_union_of_disjoint hdisj, hv1.cnt_eq, hv2.cnt_eq]
  · simp only [mergeSummary, Int.cast_add, add_div, ← hunion, Finset.sum_union hdisj]
    linarith [hv1.mLo_le, hv2.mLo_le]
  · simp only [mergeSummary, Int.cast_add, add_div, ← hunion, Finset.sum_union hdisj]
    linarith [hv1.mHi_ge, hv2.mHi_ge]
  · simp only [mergeSummary, Int.cast_add, add_div, ← hunion, Finset.sum_union hdisj]
    linarith [hv1.sqLo_le, hv2.sqLo_le]
  · simp only [mergeSummary, Int.cast_add, add_div, ← hunion, Finset.sum_union hdisj]
    linarith [hv1.sqHi_ge, hv2.sqHi_ge]
  · simp only [mergeSummary, ← hunion, Finset.prod_union hdisj]
    calc (floorDiv20 (s1.sLo * s2.sLo) : ℝ) / (PREC20 : ℝ)
        ≤ (((s1.sLo * s2.sLo : ℤ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (floorDiv20_real_le hmulL_nn) hP.le
      _ = ((s1.sLo : ℝ) / (PREC20 : ℝ)) * ((s2.sLo : ℝ) / (PREC20 : ℝ)) := by push_cast; ring
      _ ≤ _ := mul_le_mul hv1.sLo_le hv2.sLo_le (div_nonneg (by exact_mod_cast hs2_nn) hP.le) hprod1_nn
  · simp only [mergeSummary, ← hunion, Finset.prod_union hdisj]
    calc _ ≤ ((s1.sHi : ℝ) / (PREC20 : ℝ)) * ((s2.sHi : ℝ) / (PREC20 : ℝ)) :=
          mul_le_mul hv1.sHi_ge hv2.sHi_ge hprod2_nn (div_nonneg (by exact_mod_cast hs1H_nn) hP.le)
      _ = (((s1.sHi * s2.sHi : ℤ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
      _ ≤ (ceilDiv20 (s1.sHi * s2.sHi) : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDiv20_real hmulH_nn) hP.le

private lemma mergeSummary_validIdx {L0 L1 L2 : ℕ} {s1 s2 : ElemSummary}
    (hL0 : 1 ≤ L0) (h01 : L0 ≤ L1) (h12 : L1 ≤ L2)
    (hv1 : ElemSummaryValidIdx L0 L1 s1) (hv2 : ElemSummaryValidIdx L1 L2 s2) :
    ElemSummaryValidIdx L0 L2 (mergeSummary s1 s2) := by
  have hdisj := oddPrimesIdx_disjoint (L0 := L0) (L1 := L1) (L2 := L2)
  have hunion := oddPrimesIdx_union h01 h12
  have hP := PREC20_pos_real
  have hprod1_nn := prod_oddPrimesIdx_nonneg (L1 := L1) hL0
  have hprod2_nn := prod_oddPrimesIdx_nonneg (L1 := L2) (hL0.trans h01)
  have hs1H_nn : 0 ≤ s1.sHi := by
    have : (0 : ℝ) ≤ (s1.sHi : ℝ) / (PREC20 : ℝ) := hprod1_nn.trans hv1.sHi_ge
    have : (0 : ℝ) ≤ (s1.sHi : ℝ) := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
    exact_mod_cast this
  have hs2H_nn : 0 ≤ s2.sHi := by
    have : (0 : ℝ) ≤ (s2.sHi : ℝ) / (PREC20 : ℝ) := hprod2_nn.trans hv2.sHi_ge
    have : (0 : ℝ) ≤ (s2.sHi : ℝ) := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
    exact_mod_cast this
  have hmulL_nn : 0 ≤ s1.sLo * s2.sLo := mul_nonneg hv1.sLo_nn hv2.sLo_nn
  have hmulH_nn : 0 ≤ s1.sHi * s2.sHi := mul_nonneg hs1H_nn hs2H_nn
  refine ⟨?_, ?_, ?_, ?_, ?_, floorDiv20_nonneg hmulL_nn, ?_, ?_⟩
  · simp only [mergeSummary, ← hunion, Finset.card_union_of_disjoint hdisj, hv1.cnt_eq, hv2.cnt_eq]
  · simp only [mergeSummary, Int.cast_add, add_div, ← hunion, Finset.sum_union hdisj]
    linarith [hv1.mLo_le, hv2.mLo_le]
  · simp only [mergeSummary, Int.cast_add, add_div, ← hunion, Finset.sum_union hdisj]
    linarith [hv1.mHi_ge, hv2.mHi_ge]
  · simp only [mergeSummary, Int.cast_add, add_div, ← hunion, Finset.sum_union hdisj]
    linarith [hv1.sqLo_le, hv2.sqLo_le]
  · simp only [mergeSummary, Int.cast_add, add_div, ← hunion, Finset.sum_union hdisj]
    linarith [hv1.sqHi_ge, hv2.sqHi_ge]
  · simp only [mergeSummary, ← hunion, Finset.prod_union hdisj]
    calc (floorDiv20 (s1.sLo * s2.sLo) : ℝ) / (PREC20 : ℝ)
        ≤ (((s1.sLo * s2.sLo : ℤ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (floorDiv20_real_le hmulL_nn) hP.le
      _ = ((s1.sLo : ℝ) / (PREC20 : ℝ)) * ((s2.sLo : ℝ) / (PREC20 : ℝ)) := by push_cast; ring
      _ ≤ _ := mul_le_mul hv1.sLo_le hv2.sLo_le (div_nonneg (by exact_mod_cast hv2.sLo_nn) hP.le) hprod1_nn
  · simp only [mergeSummary, ← hunion, Finset.prod_union hdisj]
    calc _ ≤ ((s1.sHi : ℝ) / (PREC20 : ℝ)) * ((s2.sHi : ℝ) / (PREC20 : ℝ)) :=
          mul_le_mul hv1.sHi_ge hv2.sHi_ge hprod2_nn (div_nonneg (by exact_mod_cast hs1H_nn) hP.le)
      _ = (((s1.sHi * s2.sHi : ℤ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
      _ ≤ (ceilDiv20 (s1.sHi * s2.sHi) : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDiv20_real hmulH_nn) hP.le

/-! ## Section 2: `geomMask`, `segOddStep`, `primeTree13367`, & `segPrimeMask` Soundness -/

private lemma geomMask_zero (p : ℕ) : geomMask 0 p = 0 := by
  unfold geomMask; simp

private lemma two_pow_sub_one_dvd {p : ℕ} (_hp : 0 < p) (m : ℕ) :
    (2 ^ p - 1) ∣ (2 ^ (m * p) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hge1 : 1 ≤ 2 ^ (m * p) := Nat.one_le_pow _ _ (by decide)
    have hge2 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    have hge12 : 1 ≤ 2 ^ (m * p) * 2 ^ p := Nat.mul_pos hge1 hge2
    have heq : 2 ^ ((m + 1) * p) - 1 = (2 ^ (m * p) - 1) * 2 ^ p + (2 ^ p - 1) := by
      have h1 : 2 ^ ((m + 1) * p) = 2 ^ (m * p) * 2 ^ p := by rw [Nat.succ_mul, Nat.pow_add]
      rw [h1]; zify [hge1, hge2, hge12]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

private lemma geomMask_succ {p : ℕ} (hp : 0 < p) (m : ℕ) :
    geomMask (m + 1) p = 1 + (geomMask m p <<< p) := by
  unfold geomMask
  simp only [Nat.shiftLeft_eq, one_mul]
  have hd_pos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    lia
  have hdvd := two_pow_sub_one_dvd hp m
  have hge1 : 1 ≤ 2 ^ (m * p) := Nat.one_le_pow _ _ (by decide)
  have hge2 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
  have hge12 : 1 ≤ 2 ^ (m * p) * 2 ^ p := Nat.mul_pos hge1 hge2
  have heq : 2 ^ ((m + 1) * p) - 1 = (2 ^ p - 1) + (2 ^ (m * p) - 1) * 2 ^ p := by
    have h1 : 2 ^ ((m + 1) * p) = 2 ^ (m * p) * 2 ^ p := by rw [Nat.succ_mul, Nat.pow_add]
    rw [h1]; zify [hge1, hge2, hge12]; ring
  rw [heq, Nat.add_div_left _ hd_pos, Nat.div_mul_right_comm hdvd, Nat.add_comm]

private lemma geomMask_lt {p : ℕ} (hp : 0 < p) (m : ℕ) :
    geomMask (m + 1) p < 2 ^ (m * p + 1) := by
  induction m with
  | zero =>
    rw [geomMask_succ hp, geomMask_zero]; simp
  | succ m ih =>
    rw [geomMask_succ hp, Nat.shiftLeft_eq]
    have hpow : 2 ^ ((m + 1) * p + 1) = 2 ^ (m * p + 1) * 2 ^ p := by
      rw [← Nat.pow_add]; congr 1; ring
    have h2p : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    rw [hpow]
    have h1 : geomMask (m + 1) p + 1 ≤ 2 ^ (m * p + 1) := ih
    have h2 : (geomMask (m + 1) p + 1) * 2 ^ p ≤ 2 ^ (m * p + 1) * 2 ^ p :=
      Nat.mul_le_mul_right _ h1
    lia

private lemma geomMask_testBit {p : ℕ} (hp : 0 < p) :
    ∀ (m k : ℕ), (geomMask m p).testBit k = decide (k < m * p ∧ p ∣ k)
  | 0, k => by simp [geomMask_zero]
  | m + 1, k => by
    rw [geomMask_succ hp, Nat.shiftLeft_eq]
    have htb : ∀ x : ℕ, (1 + x * 2 ^ p).testBit k =
        if k = 0 then true else if k < p then false else x.testBit (k - p) := by
      intro x
      unfold Nat.testBit
      simp only [Nat.shiftRight_eq_div_pow]
      by_cases hk0 : k = 0
      · subst hk0
        have h2d : 2 ∣ 2 ^ p := dvd_pow_self 2 (by lia)
        rcases h2d with ⟨t, ht⟩
        simp only [pow_zero, Nat.div_one, ↓reduceIte, ht]
        rw [Nat.and_comm, Nat.and_one_is_mod, show 1 + x * (2 * t) = 2 * (x * t) + 1 by ring,
          Nat.mul_add_mod]
        decide
      · simp only [hk0, ↓reduceIte]
        by_cases hkp : k < p
        · simp only [hkp, ↓reduceIte]
          have hpow : 2 ^ p = 2 ^ k * 2 ^ (p - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hkp.le]
          have h1lt : 1 < 2 ^ k := by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by lia)
          have hdiv : (1 + x * 2 ^ p) / 2 ^ k = x * 2 ^ (p - k) := by
            rw [hpow, ← Nat.mul_assoc, Nat.mul_comm x (2 ^ k), Nat.mul_assoc,
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt h1lt, Nat.zero_add]
          rw [hdiv, Nat.and_comm, Nat.and_one_is_mod]
          have h2d : 2 ∣ 2 ^ (p - k) := dvd_pow_self 2 (by lia)
          rcases h2d with ⟨t, ht⟩
          rw [ht, show x * (2 * t) = 2 * (x * t) by ring, Nat.mul_mod_right]; decide
        · simp only [hkp, ↓reduceIte]
          have hpow : 2 ^ k = 2 ^ p * 2 ^ (k - p) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by lia)]
          have h1lt : 1 < 2 ^ p := by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
          have hdiv : (1 + x * 2 ^ p) / 2 ^ k = x / 2 ^ (k - p) := by
            rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p),
              Nat.div_eq_of_lt h1lt, Nat.zero_add]
          rw [hdiv]
    rw [htb (geomMask m p)]
    by_cases hk0 : k = 0
    · subst hk0; simp [hp]
    · simp only [hk0, ↓reduceIte]
      by_cases hkp : k < p
      · simp only [hkp, ↓reduceIte]
        have hndvd : ¬ p ∣ k := fun hd => by
          have := Nat.le_of_dvd (by lia) hd; lia
        simp [hndvd]
      · simp only [hkp, ↓reduceIte, geomMask_testBit hp m (k - p)]
        congr 1
        refine propext ⟨fun ⟨h1, h2⟩ => ⟨by lia, ?_⟩, fun ⟨h1, h2⟩ => ⟨by lia, ?_⟩⟩
        · have : k = (k - p) + p := by lia
          rw [this]; exact dvd_add h2 dvd_rfl
        · rcases h2 with ⟨c, hc⟩
          have hc1 : 1 ≤ c := by
            by_contra h0; simp only [show c = 0 by lia, mul_zero] at hc; lia
          refine ⟨c - 1, ?_⟩
          rw [Nat.mul_sub_left_distrib, mul_one, ← hc]

private lemma odd_dvd_two_mul_iff {p d : ℕ} (hodd : p % 2 = 1) : p ∣ 2 * d ↔ p ∣ d := by
  constructor
  · intro h
    have hcop : Nat.Coprime p 2 := by
      rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hodd
    exact hcop.dvd_of_dvd_mul_left h
  · exact fun h => dvd_mul_of_dvd_right h 2

private lemma segOddStep_spec {L0 W acc p : ℕ} (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hacc : acc < 2 ^ W) :
    segOddStep L0 W acc p < 2 ^ W ∧
    ∀ k < W, (segOddStep L0 W acc p).testBit k =
      (acc.testBit k || decide (p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1))) := by
  unfold segOddStep
  dsimp only
  by_cases hpp : p * p < 2 * (L0 + W)
  · simp only [hpp, ↓reduceIte]
    set loVal := 2 * L0 + 1
    set hiVal := 2 * (L0 + W)
    set q0 := (loVal + p - 1) / p
    set q := if q0 % 2 == 0 then q0 + 1 else q0
    set firstVal := max (p * p) (q * p)
    have hq_odd : q % 2 = 1 := by
      dsimp [q]; split_ifs with h
      · simp only [beq_iff_eq] at h; omega
      · simp only [beq_iff_eq] at h; omega
    have hq0_ge : loVal ≤ q0 * p := by
      dsimp [q0]
      have hmod := Nat.div_add_mod (loVal + p - 1) p
      have hlt := Nat.mod_lt (loVal + p - 1) (by lia : 0 < p)
      rw [mul_comm] at hmod; lia
    have hq0_min : ∀ r : ℕ, loVal ≤ r * p → q0 ≤ r := by
      intro r hr
      dsimp [q0]
      have : loVal + p - 1 < (r + 1) * p := by rw [Nat.succ_mul]; lia
      have := (Nat.div_lt_iff_lt_mul (by lia : 0 < p)).mpr this
      lia
    have hq_ge : loVal ≤ q * p := by
      dsimp [q]; split_ifs
      · rw [Nat.succ_mul]; lia
      · exact hq0_ge
    have hq_min : ∀ r : ℕ, r % 2 = 1 → loVal ≤ r * p → q ≤ r := by
      intro r hrOdd hr
      have h1 := hq0_min r hr
      dsimp [q]; split_ifs with h
      · simp only [beq_iff_eq] at h
        have hne : r ≠ q0 := by lia
        lia
      · exact h1
    have hfv_ge_lo : loVal ≤ firstVal := le_trans hq_ge (le_max_right _ _)
    have hfv_ge_pp : p * p ≤ firstVal := le_max_left _ _
    have hfv_odd : firstVal % 2 = 1 := by
      dsimp [firstVal]; rcases max_choice (p * p) (q * p) with h | h <;> rw [h]
      · rw [Nat.mul_mod, hodd]
      · rw [Nat.mul_mod, hq_odd, hodd]
    have hfv_dvd : p ∣ firstVal := by
      dsimp [firstVal]; rcases max_choice (p * p) (q * p) with h | h <;> rw [h]
      · exact dvd_mul_right p p
      · exact dvd_mul_left p q
    have hfv_min : ∀ v : ℕ, loVal ≤ v → v % 2 = 1 → p * p ≤ v → p ∣ v → firstVal ≤ v := by
      intro v hlo hvOdd hvpp ⟨r, hr⟩
      have hrOdd : r % 2 = 1 := by
        have : (p * r) % 2 = 1 := by rwa [← hr]
        rw [Nat.mul_mod, hodd] at this; omega
      have hrq : q ≤ r := hq_min r hrOdd (by rw [Nat.mul_comm, ← hr]; exact hlo)
      have hqp : q * p ≤ v := by rw [hr, Nat.mul_comm p r]; exact Nat.mul_le_mul_right p hrq
      exact max_le hvpp hqp
    by_cases hfv : firstVal < hiVal
    · simp only [hfv, ↓reduceIte]
      set firstIdx := (firstVal - loVal) / 2
      set m := (W - 1 - firstIdx) / p + 1
      have hfi_eq : loVal + 2 * firstIdx = firstVal := by
        dsimp [firstIdx]; omega
      have hfi_lt : firstIdx < W := by
        dsimp [loVal, hiVal] at hfi_eq hfv; lia
      have hgm_lt : geomMask m p <<< firstIdx < 2 ^ W := by
        rw [Nat.shiftLeft_eq]
        have h1 := geomMask_lt (p := p) (by lia) ((W - 1 - firstIdx) / p)
        have h2 : ((W - 1 - firstIdx) / p) * p + 1 + firstIdx ≤ W := by
          have := Nat.div_mul_le_self (W - 1 - firstIdx) p; lia
        calc geomMask m p * 2 ^ firstIdx
            < 2 ^ (((W - 1 - firstIdx) / p) * p + 1) * 2 ^ firstIdx :=
              Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos firstIdx)
          _ = 2 ^ (((W - 1 - firstIdx) / p) * p + 1 + firstIdx) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) h2
      refine ⟨Nat.or_lt_two_pow hacc hgm_lt, fun k hk => ?_⟩
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      congr 1
      by_cases hge : firstIdx ≤ k
      · simp only [decide_eq_true hge, Bool.true_and, geomMask_testBit (p := p) (by lia) m (k - firstIdx)]
        have hk_lt_mp : k - firstIdx < m * p := by
          dsimp [m]
          have hmod := Nat.div_add_mod (W - 1 - firstIdx) p
          have hlt := Nat.mod_lt (W - 1 - firstIdx) (by lia : 0 < p)
          rw [Nat.succ_mul]; lia
        simp only [hk_lt_mp, true_and]
        congr 1
        set v := 2 * (L0 + k) + 1
        have hv_eq : v = firstVal + 2 * (k - firstIdx) := by
          dsimp [v, loVal] at hfi_eq ⊢; lia
        have hv_ge : firstVal ≤ v := by lia
        refine propext ⟨fun hd => ⟨hfv_ge_pp.trans hv_ge, ?_⟩, fun ⟨_, hd⟩ => ?_⟩
        · rw [hv_eq]; exact dvd_add hfv_dvd (dvd_mul_of_dvd_right hd 2)
        · have hsub : p ∣ (v - firstVal) := Nat.dvd_sub hd hfv_dvd
          rw [show v - firstVal = 2 * (k - firstIdx) by lia] at hsub
          exact (odd_dvd_two_mul_iff hodd).mp hsub
      · simp only [decide_eq_false hge, Bool.false_and]
        have hnot : ¬ (p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1)) := by
          rintro ⟨h1, h2⟩
          have hmin := hfv_min (2 * (L0 + k) + 1) (by dsimp [loVal]; lia) (by omega) h1 h2
          dsimp [loVal] at hfi_eq; lia
        simp [hnot]
    · simp only [hfv, ↓reduceIte]
      refine ⟨hacc, fun k hk => ?_⟩
      have hnot : ¬ (p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1)) := by
        rintro ⟨h1, h2⟩
        have hmin := hfv_min (2 * (L0 + k) + 1) (by dsimp [loVal]; lia) (by omega) h1 h2
        dsimp [hiVal] at hfv; lia
      simp [hnot]
  · simp only [hpp, ↓reduceIte]
    refine ⟨hacc, fun k hk => ?_⟩
    have hnot : ¬ (p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1)) := by
      rintro ⟨h1, _⟩; lia
    simp [hnot]

private lemma foldl_segOddStep_spec {L0 W : ℕ} (ps : List ℕ)
    (hps : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1) :
    ∀ acc : ℕ, acc < 2 ^ W →
      ps.foldl (segOddStep L0 W) acc < 2 ^ W ∧
      ∀ k < W, (ps.foldl (segOddStep L0 W) acc).testBit k =
        (acc.testBit k || decide (∃ p ∈ ps, p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1))) := by
  induction ps with
  | nil =>
    intro acc hacc
    exact ⟨hacc, fun k _ => by simp⟩
  | cons p ps ih =>
    intro acc hacc
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 3 ≤ q ∧ q % 2 = 1 := fun q hq => hps q (by simp [hq])
    have hstep := segOddStep_spec (L0 := L0) (W := W) hp.1 hp.2 hacc
    have hrest := ih hps' (segOddStep L0 W acc p) hstep.1
    refine ⟨hrest.1, fun k hk => ?_⟩
    rw [List.foldl_cons, hrest.2 k hk, hstep.2 k hk, Bool.or_assoc]
    congr 1
    by_cases h1 : p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1) <;>
    by_cases h2 : ∃ q ∈ ps, q * q ≤ 2 * (L0 + k) + 1 ∧ q ∣ (2 * (L0 + k) + 1) <;>
    simp [h1, h2]

private lemma primeTree_ge_of_isSortedMin :
    ∀ (t : PrimeTree) (bound : ℕ), t.isSortedMin bound = true →
      ∀ p ∈ t.toList, bound ≤ p
  | .chunk minP ps, bound, h, p, hp => by
    simp only [PrimeTree.isSortedMin, PrimeTree.toList, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h hp
    exact h.1.trans (h.2 p hp)
  | .node minP l r, bound, h, p, hp => by
    simp only [PrimeTree.isSortedMin, PrimeTree.toList, Bool.and_eq_true, decide_eq_true_eq,
      List.mem_append] at h hp
    rcases hp with hpl | hpr
    · exact h.1.1.trans (primeTree_ge_of_isSortedMin l minP h.1.2 p hpl)
    · exact h.1.1.trans (primeTree_ge_of_isSortedMin r minP h.2 p hpr)

private lemma evalPrimeMask_spec {L0 W : ℕ} :
    ∀ (t : PrimeTree) (bound : ℕ), t.isSortedMin bound = true →
      (∀ p ∈ t.toList, 3 ≤ p ∧ p % 2 = 1) →
      evalPrimeMask L0 W t < 2 ^ W ∧
      ∀ k < W, (evalPrimeMask L0 W t).testBit k =
        decide (∃ p ∈ t.toList, p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1))
  | .chunk minP ps, bound, hsort, hps => by
    simp only [evalPrimeMask, PrimeTree.toList] at hps ⊢
    by_cases hlt : minP * minP < 2 * (L0 + W)
    · simp only [hlt, ↓reduceIte]
      have hfold := foldl_segOddStep_spec (L0 := L0) (W := W) ps hps 0 (Nat.two_pow_pos W)
      refine ⟨hfold.1, fun k hk => ?_⟩
      rw [hfold.2 k hk, Nat.zero_testBit, Bool.false_or]
      by_cases h : ∃ p ∈ ps, p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1) <;> simp [h]
    · simp only [hlt, ↓reduceIte]
      refine ⟨Nat.two_pow_pos W, fun k hk => ?_⟩
      simp only [Nat.zero_testBit]
      have hnone : ¬ ∃ p ∈ ps, p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1) := by
        rintro ⟨p, hp, hpp, _⟩
        simp only [PrimeTree.isSortedMin, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsort
        have hmp : minP ≤ p := hsort.2 p hp
        have : minP * minP ≤ p * p := Nat.mul_le_mul hmp hmp
        lia
      simp [hnone]
  | .node minP l r, bound, hsort, hps => by
    simp only [evalPrimeMask, PrimeTree.toList] at hps ⊢
    simp only [PrimeTree.isSortedMin, Bool.and_eq_true, decide_eq_true_eq] at hsort
    by_cases hlt : minP * minP < 2 * (L0 + W)
    · simp only [hlt, ↓reduceIte]
      have hl := evalPrimeMask_spec (L0 := L0) (W := W) l minP hsort.1.2 (fun p hp => hps p (List.mem_append_left _ hp))
      have hr := evalPrimeMask_spec (L0 := L0) (W := W) r minP hsort.2 (fun p hp => hps p (List.mem_append_right _ hp))
      refine ⟨Nat.or_lt_two_pow hl.1 hr.1, fun k hk => ?_⟩
      rw [Nat.testBit_or, hl.2 k hk, hr.2 k hk]
      by_cases h1 : ∃ p ∈ l.toList, p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1) <;>
      by_cases h2 : ∃ p ∈ r.toList, p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1) <;>
      simp [h1, h2, or_and_right, exists_or]
    · simp only [hlt, ↓reduceIte]
      refine ⟨Nat.two_pow_pos W, fun k hk => ?_⟩
      simp only [Nat.zero_testBit]
      have hnone : ¬ ∃ p ∈ l.toList ++ r.toList, p * p ≤ 2 * (L0 + k) + 1 ∧ p ∣ (2 * (L0 + k) + 1) := by
        rintro ⟨p, hp, hpp, _⟩
        have hmp : minP ≤ p := by
          rcases List.mem_append.mp hp with hpl | hpr
          · exact primeTree_ge_of_isSortedMin l minP hsort.1.2 p hpl
          · exact primeTree_ge_of_isSortedMin r minP hsort.2 p hpr
        have : minP * minP ≤ p * p := Nat.mul_le_mul hmp hmp
        lia
      exact (decide_eq_false hnone).symm

private def allOddPrimesLe13367 : List Nat :=
  (List.range 13368).filter (fun n => decide (3 ≤ n) && (n % 2 == 1) && isPrimeSmall n)

private theorem primeTree13367_sorted : primeTree13367.isSortedMin 3 = true := by
  decide +kernel

private theorem primeTree13367_toList_eq : primeTree13367.toList = allOddPrimesLe13367 := by
  decide +kernel

private lemma mem_primeTree13367_iff (p : ℕ) :
    p ∈ primeTree13367.toList ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 13367 := by
  rw [primeTree13367_toList_eq]
  unfold allOddPrimesLe13367
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hlt, ⟨h3, _⟩, hpr⟩
    exact ⟨(isPrimeSmall_iff (by lia)).mp hpr, h3, by lia⟩
  · rintro ⟨hpr, h3, hle⟩
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · lia
      · exact h
    exact ⟨by lia, ⟨h3, hodd⟩, (isPrimeSmall_iff (by lia)).mpr hpr⟩

/-- Master soundness of `segPrimeMask`: bit `k < W` is `1` iff `2 * (L0 + k) + 1` is prime,
    and all bits `≥ W` are `0`, for any odd-index window with `1 ≤ L0` and `2*(L0+W) ≤ 13368²`. -/
theorem segPrimeMask_spec {L0 W : ℕ} (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + W) ≤ 13368 * 13368) :
    segPrimeMask L0 W < 2 ^ W ∧
    ∀ k < W, (segPrimeMask L0 W).testBit k = decide (2 * (L0 + k) + 1).Prime := by
  have hps : ∀ p ∈ primeTree13367.toList, 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    rcases (mem_primeTree13367_iff p).mp hp with ⟨hpr, h3, _⟩
    refine ⟨h3, ?_⟩
    rcases hpr.eq_two_or_odd with rfl | h
    · lia
    · exact h
  have heval := evalPrimeMask_spec (L0 := L0) (W := W) primeTree13367 3 primeTree13367_sorted hps
  unfold segPrimeMask
  have hmask_lt : (1 <<< W) - 1 < 2 ^ W := by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos W) (by decide)
  refine ⟨Nat.xor_lt_two_pow hmask_lt heval.1, fun k hk => ?_⟩
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hk, Bool.true_xor, heval.2 k hk]
  set v := 2 * (L0 + k) + 1
  have hv3 : 3 ≤ v := by dsimp [v]; lia
  have hv_lt : v < 13368 * 13368 := by dsimp [v]; lia
  by_cases hv : v.Prime
  · have hnone : ¬ ∃ p ∈ primeTree13367.toList, p * p ≤ v ∧ p ∣ v := by
      rintro ⟨p, hp, hpp, hdvd⟩
      rcases (mem_primeTree13367_iff p).mp hp with ⟨hpr, h3, _⟩
      have hplt : p < v := by nlinarith
      exact not_dvd_of_prime_gt hv hpr hplt hdvd
    simp [hv, hnone]
  · have hex : ∃ p ∈ primeTree13367.toList, p * p ≤ v ∧ p ∣ v := by
      set q := v.minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by lia)
      have hq_dvd : q ∣ v := Nat.minFac_dvd v
      have hq_sq : q * q ≤ v := by
        simpa [sq] using Nat.minFac_sq_le_self (by lia) hv
      have hq_ne2 : q ≠ 2 := by
        intro hq2; rw [hq2] at hq_dvd; have := Nat.mod_eq_zero_of_dvd hq_dvd; dsimp [v] at this; omega
      have hq3 : 3 ≤ q := by have := hq_pr.two_le; lia
      have hq_le : q ≤ 13367 := by nlinarith
      exact ⟨q, (mem_primeTree13367_iff q).mpr ⟨hq_pr, hq3, hq_le⟩, hq_sq, hq_dvd⟩
    simp [hv, hex]

/-! ## Section 3: Algebraic SWAR `pop64`, `wpop64`, `popWords64`, & `popChunk` Soundness -/

def bitCount (n x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if x.testBit i then 1 else 0

def bitWeightedCount (n x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if x.testBit i then i else 0

private def pop8 (b : ℕ) : ℕ :=
  let b := b - ((b >>> 1) &&& 0x55)
  let b := (b &&& 0x33) + ((b >>> 2) &&& 0x33)
  (b + (b >>> 4)) &&& 0x0f

private def bitCount8 (b : ℕ) : ℕ :=
  (if b.testBit 0 then 1 else 0) + (if b.testBit 1 then 1 else 0) +
  (if b.testBit 2 then 1 else 0) + (if b.testBit 3 then 1 else 0) +
  (if b.testBit 4 then 1 else 0) + (if b.testBit 5 then 1 else 0) +
  (if b.testBit 6 then 1 else 0) + (if b.testBit 7 then 1 else 0)

private lemma bitCount8_eq (b : ℕ) : bitCount8 b = bitCount 8 b := by
  unfold bitCount8 bitCount
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma nat_testBit_eq_false_of_lt {x k : ℕ} (h : x < 2 ^ k) : x.testBit k = false := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  decide

private theorem pop8_checks :
    (List.range 256).all (fun b =>
      let b1 := b - ((b >>> 1) &&& 0x55)
      let b2 := (b1 &&& 0x33) + ((b1 >>> 2) &&& 0x33)
      decide (((b >>> 1) &&& 0x55) ≤ b ∧ b1 < 256 ∧ b2 % 16 ≤ 4 ∧ b2 / 16 ≤ 4 ∧
        pop8 b = bitCount8 b ∧ pop8 b ≤ 8)) = true := by
  decide +kernel

private lemma pop8_props {b : ℕ} (hb : b < 256) :
    ((b >>> 1) &&& 0x55) ≤ b ∧
    b - ((b >>> 1) &&& 0x55) < 256 ∧
    (((b - ((b >>> 1) &&& 0x55)) &&& 0x33) + (((b - ((b >>> 1) &&& 0x55)) >>> 2) &&& 0x33)) % 16 ≤ 4 ∧
    (((b - ((b >>> 1) &&& 0x55)) &&& 0x33) + (((b - ((b >>> 1) &&& 0x55)) >>> 2) &&& 0x33)) / 16 ≤ 4 ∧
    pop8 b = bitCount 8 b ∧
    pop8 b ≤ 8 := by
  have h := List.all_eq_true.mp pop8_checks b (List.mem_range.mpr hb)
  simp only [decide_eq_true_eq] at h
  rw [bitCount8_eq] at h
  exact h

private def pack8 (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, f k * 256 ^ k

private lemma pack8_lt {m : ℕ} {f : ℕ → ℕ} (hf : ∀ k < m, f k < 256) :
    pack8 m f < 256 ^ m := by
  induction m with
  | zero => simp [pack8]
  | succ m ih =>
    unfold pack8 at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have h2 := hf m (Nat.lt_succ_self m)
    have h3 : f m + 1 ≤ 256 := h2
    have h4 : (f m + 1) * 256 ^ m ≤ 256 * 256 ^ m := Nat.mul_le_mul_right _ h3
    rw [Nat.succ_mul] at h4
    lia

private lemma pack8_testBit {m : ℕ} {f : ℕ → ℕ} (hf : ∀ k < m, f k < 256) (n : ℕ) :
    (pack8 m f).testBit n = if n / 8 < m then (f (n / 8)).testBit (n % 8) else false := by
  induction m generalizing n with
  | zero => simp [pack8]
  | succ m ih =>
    unfold pack8 at ih ⊢
    rw [Finset.sum_range_succ]
    have hlo : ∑ k ∈ Finset.range m, f k * 256 ^ k < 2 ^ (8 * m) := by
      have h256 : 256 ^ m = 2 ^ (8 * m) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
      rw [← h256]; exact pack8_lt (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have hpow : 256 ^ m = 2 ^ (8 * m) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
    rw [hpow]
    have htb : (∑ k ∈ Finset.range m, f k * 256 ^ k + f m * 2 ^ (8 * m)).testBit n =
        if n < 8 * m then (∑ k ∈ Finset.range m, f k * 256 ^ k).testBit n
        else (f m).testBit (n - 8 * m) := by
      unfold Nat.testBit
      simp only [Nat.shiftRight_eq_div_pow]
      by_cases hn : n < 8 * m
      · simp only [hn, ↓reduceIte]
        have hsplit : 2 ^ (8 * m) = 2 ^ n * 2 ^ (8 * m - n) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hn.le]
        have h2d : 2 ∣ 2 ^ (8 * m - n) := dvd_pow_self 2 (by lia)
        rcases h2d with ⟨t, ht⟩
        rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm (f m) (2 ^ n), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), ht]
        simp only [Nat.and_comm 1, Nat.and_one_is_mod]
        have hmod : ((∑ k ∈ Finset.range m, f k * 256 ^ k) / 2 ^ n + f m * (2 * t)) % 2 =
            ((∑ k ∈ Finset.range m, f k * 256 ^ k) / 2 ^ n) % 2 := by
          rw [show f m * (2 * t) = 2 * (f m * t) by ring, Nat.add_mul_mod_self_left]
        rw [hmod]
      · simp only [hn, ↓reduceIte]
        have hsplit : 2 ^ n = 2 ^ (8 * m) * 2 ^ (n - 8 * m) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by lia)]
        rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [htb]
    by_cases hn : n < 8 * m
    · simp only [hn, ↓reduceIte]
      rw [ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))]
      have hdiv : n / 8 < m := by omega
      have hdiv' : n / 8 < m + 1 := Nat.lt_succ_of_lt hdiv
      simp [hdiv, hdiv']
    · simp only [hn, ↓reduceIte]
      by_cases hlt : n / 8 < m + 1
      · have hq : n / 8 = m := by omega
        have hr : n - 8 * m = n % 8 := by omega
        simp [hq, hr]
      · have hbig : 8 ≤ n - 8 * m := by omega
        have hlt256 : f m < 2 ^ (n - 8 * m) :=
          lt_of_lt_of_le (hf m (Nat.lt_succ_self m)) (Nat.pow_le_pow_right (by decide : 0 < 2) hbig)
        simp [hlt, nat_testBit_eq_false_of_lt hlt256]

private lemma pack8_eq_self {m x : ℕ} (hx : x < 256 ^ m) :
    x = pack8 m (fun k => (x >>> (8 * k)) % 256) := by
  refine Nat.eq_of_testBit_eq fun n => ?_
  rw [pack8_testBit (fun k _ => Nat.mod_lt _ (by decide))]
  by_cases hlt : n / 8 < m
  · simp only [hlt, ↓reduceIte]
    have hmod : n % 8 < 8 := Nat.mod_lt n (by decide)
    rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, decide_eq_true hmod,
      Bool.true_and, Nat.testBit_shiftRight, show 8 * (n / 8) + n % 8 = n by omega]
  · simp only [hlt, ↓reduceIte]
    have hbig : 256 ^ m ≤ 2 ^ n := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact nat_testBit_eq_false_of_lt (lt_of_lt_of_le hx hbig)

private lemma pack8_and {m : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ k < m, f k < 256) (hg : ∀ k < m, g k < 256) :
    pack8 m f &&& pack8 m g = pack8 m (fun k => f k &&& g k) := by
  have hfg : ∀ k < m, (f k &&& g k) < 256 := fun k hk =>
    lt_of_le_of_lt Nat.and_le_left (hf k hk)
  refine Nat.eq_of_testBit_eq fun n => ?_
  rw [Nat.testBit_and, pack8_testBit hf, pack8_testBit hg, pack8_testBit hfg]
  split_ifs
  · exact (Nat.testBit_and _ _ _).symm
  · rfl

private lemma pack8_shift_and {m s : ℕ} {f g : ℕ → ℕ}
    (hs : s < 8) (hf : ∀ k < m, f k < 256) (hg : ∀ k < m, g k < 2 ^ (8 - s)) :
    (pack8 m f >>> s) &&& pack8 m g = pack8 m (fun k => (f k >>> s) &&& g k) := by
  have hg256 : ∀ k < m, g k < 256 := fun k hk =>
    lt_of_lt_of_le (hg k hk) (Nat.pow_le_pow_right (by decide : 0 < 2) (by lia : 8 - s ≤ 8))
  have hfg : ∀ k < m, ((f k >>> s) &&& g k) < 256 := fun k hk =>
    lt_of_le_of_lt Nat.and_le_right (hg256 k hk)
  refine Nat.eq_of_testBit_eq fun n => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, pack8_testBit hf, pack8_testBit hg256, pack8_testBit hfg]
  by_cases hlt : n / 8 < m
  · simp only [hlt, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hr : n % 8 < 8 - s
    · have hq : (s + n) / 8 = n / 8 := by omega
      have hm : (s + n) % 8 = s + n % 8 := by omega
      simp [hq, hm, hlt]
    · have hgf : (g (n / 8)).testBit (n % 8) = false :=
        nat_testBit_eq_false_of_lt (lt_of_lt_of_le (hg _ hlt) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      simp [hgf]
  · simp [hlt]

private lemma pack8_add {m : ℕ} (f g : ℕ → ℕ) :
    pack8 m f + pack8 m g = pack8 m (fun k => f k + g k) := by
  unfold pack8
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma pack8_sub {m : ℕ} {f g : ℕ → ℕ} (hle : ∀ k < m, g k ≤ f k) :
    pack8 m f - pack8 m g = pack8 m (fun k => f k - g k) := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [pack8_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  dsimp only
  rw [Nat.sub_add_cancel (hle k (Finset.mem_range.mp hk))]

private lemma pop64_step3_and {f : ℕ → ℕ} (hf_lo : ∀ k < 8, f k % 16 ≤ 4) (hf_hi : ∀ k < 8, f k / 16 ≤ 4) :
    (pack8 8 f + (pack8 8 f >>> 4)) &&& pack8 8 (fun _ => 0x0f) =
      pack8 8 (fun k => (f k + (f k >>> 4)) &&& 0x0f) := by
  have hf256 : ∀ k < 8, f k < 256 := fun k hk => by
    have := hf_lo k hk; have := hf_hi k hk; omega
  set g : ℕ → ℕ := fun k => f k / 16 + (if k < 7 then (f (k + 1) % 16) * 16 else 0)
  have hshift : pack8 8 f >>> 4 = pack8 8 g := by
    rw [Nat.shiftRight_eq_div_pow]
    have hmul : pack8 8 f = 16 * pack8 8 g + f 0 % 16 := by
      unfold pack8
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [g]
      have h0 := Nat.div_add_mod (f 0) 16
      have h1 := Nat.div_add_mod (f 1) 16
      have h2 := Nat.div_add_mod (f 2) 16
      have h3 := Nat.div_add_mod (f 3) 16
      have h4 := Nat.div_add_mod (f 4) 16
      have h5 := Nat.div_add_mod (f 5) 16
      have h6 := Nat.div_add_mod (f 6) 16
      have h7 := Nat.div_add_mod (f 7) 16
      norm_num at *
      omega
    rw [hmul, show (2 : ℕ) ^ 4 = 16 by decide, Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt (Nat.mod_lt (f 0) (by decide)), Nat.add_zero]
  rw [hshift, pack8_add]
  have hsum256 : ∀ k < 8, f k + g k < 256 := by
    intro k hk
    dsimp only [g]
    have h1 := hf_lo k hk; have h2 := hf_hi k hk
    split_ifs with h7
    · have h3 := hf_lo (k + 1) (by lia); omega
    · omega
  rw [pack8_and hsum256 (fun _ _ => by decide)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk8 : k < 8 := Finset.mem_range.mp hk
  congr 1
  dsimp only [g]
  have h1 := hf_lo k hk8; have h2 := hf_hi k hk8
  have heq : (f k + (f k / 16 + if k < 7 then f (k + 1) % 16 * 16 else 0)) &&& 0x0f =
      (f k + (f k >>> 4)) &&& 0x0f := by
    rw [show (0x0f : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 4 = 16 by decide]
    split_ifs <;> omega
  exact heq

/-- Exact soundness of the 64-bit SWAR population count `pop64`. -/
theorem pop64_eq {x : ℕ} (hx : x < 2 ^ 64) : pop64 x = bitCount 64 x := by
  have hx256 : x < 256 ^ 8 := by simpa [show (256 : ℕ) ^ 8 = 2 ^ 64 by decide] using hx
  set b : ℕ → ℕ := fun k => (x >>> (8 * k)) % 256
  have hb256 : ∀ k < 8, b k < 256 := fun k _ => Nat.mod_lt _ (by decide)
  have hx_pack : x = pack8 8 b := pack8_eq_self hx256
  have h55 : (0x5555555555555555 : ℕ) = pack8 8 (fun _ => 0x55) := by decide
  have h33 : (0x3333333333333333 : ℕ) = pack8 8 (fun _ => 0x33) := by decide
  have h0f : (0x0f0f0f0f0f0f0f0f : ℕ) = pack8 8 (fun _ => 0x0f) := by decide
  set f1 : ℕ → ℕ := fun k => b k - ((b k >>> 1) &&& 0x55)
  set f2 : ℕ → ℕ := fun k => (f1 k &&& 0x33) + ((f1 k >>> 2) &&& 0x33)
  set c : ℕ → ℕ := fun k => pop8 (b k)
  have hf1_256 : ∀ k < 8, f1 k < 256 := fun k hk => (pop8_props (hb256 k hk)).2.1
  have hstep1 : x - ((x >>> 1) &&& 0x5555555555555555) = pack8 8 f1 := by
    rw [hx_pack, h55, pack8_shift_and (by decide) hb256 (fun _ _ => by decide),
      pack8_sub (fun k hk => (pop8_props (hb256 k hk)).1)]
  have hstep2 : (pack8 8 f1 &&& 0x3333333333333333) + ((pack8 8 f1 >>> 2) &&& 0x3333333333333333) =
      pack8 8 f2 := by
    rw [h33, pack8_and hf1_256 (fun _ _ => by decide),
      pack8_shift_and (by decide) hf1_256 (fun _ _ => by decide), pack8_add]
  have hstep3 : (pack8 8 f2 + (pack8 8 f2 >>> 4)) &&& 0x0f0f0f0f0f0f0f0f = pack8 8 c := by
    rw [h0f, pop64_step3_and (fun k hk => (pop8_props (hb256 k hk)).2.2.1)
      (fun k hk => (pop8_props (hb256 k hk)).2.2.2.1)]
    rfl
  unfold pop64
  dsimp only
  rw [hstep1, hstep2, hstep3]
  -- Multiply `pack8 8 c` by `0x0101010101010101` and extract byte 7:
  have hc_le : ∀ k < 8, c k ≤ 8 := fun k hk => (pop8_props (hb256 k hk)).2.2.2.2.2
  set S : ℕ := ∑ k ∈ Finset.range 8, c k
  have hS_lt : S < 256 := by
    have : S ≤ ∑ _k ∈ Finset.range 8, (8 : ℕ) :=
      Finset.sum_le_sum fun k hk => hc_le k (Finset.mem_range.mp hk)
    simp at this; lia
  have hmul_eq : ((pack8 8 c * 0x0101010101010101) >>> 56) &&& 0xff = S := by
    have h01 : (0x0101010101010101 : ℕ) = ∑ j ∈ Finset.range 8, 256 ^ j := by decide
    have hpack_exp : pack8 8 c = c 0 + c 1 * 256 + c 2 * 256 ^ 2 + c 3 * 256 ^ 3 +
        c 4 * 256 ^ 4 + c 5 * 256 ^ 5 + c 6 * 256 ^ 6 + c 7 * 256 ^ 7 := by
      unfold pack8; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
    have hS_exp : S = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 := by
      dsimp [S]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hc0 := hc_le 0 (by decide); have hc1 := hc_le 1 (by decide)
    have hc2 := hc_le 2 (by decide); have hc3 := hc_le 3 (by decide)
    have hc4 := hc_le 4 (by decide); have hc5 := hc_le 5 (by decide)
    have hc6 := hc_le 6 (by decide); have hc7 := hc_le 7 (by decide)
    set lo := c 0 + (c 0 + c 1) * 256 + (c 0 + c 1 + c 2) * 256 ^ 2 +
      (c 0 + c 1 + c 2 + c 3) * 256 ^ 3 + (c 0 + c 1 + c 2 + c 3 + c 4) * 256 ^ 4 +
      (c 0 + c 1 + c 2 + c 3 + c 4 + c 5) * 256 ^ 5 +
      (c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6) * 256 ^ 6
    set hi := (c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7) +
      (c 2 + c 3 + c 4 + c 5 + c 6 + c 7) * 256 +
      (c 3 + c 4 + c 5 + c 6 + c 7) * 256 ^ 2 +
      (c 4 + c 5 + c 6 + c 7) * 256 ^ 3 +
      (c 5 + c 6 + c 7) * 256 ^ 4 +
      (c 6 + c 7) * 256 ^ 5 + c 7 * 256 ^ 6
    have hprod : pack8 8 c * 0x0101010101010101 = lo + S * 2 ^ 56 + hi * (256 * 2 ^ 56) := by
      rw [hpack_exp, hS_exp]; dsimp [lo, hi]; ring
    have hlo_lt : lo < 2 ^ 56 := by dsimp [lo]; lia
    rw [hprod, Nat.shiftRight_eq_div_pow, show (0xff : ℕ) = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show (2 : ℕ) ^ 8 = 256 by decide]
    have hdiv : (lo + S * 2 ^ 56 + hi * (256 * 2 ^ 56)) / 2 ^ 56 = S + hi * 256 := by
      have : lo + S * 2 ^ 56 + hi * (256 * 2 ^ 56) = lo + (S + hi * 256) * 2 ^ 56 := by ring
      rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 56), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
    rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hS_lt]
  rw [hmul_eq]
  -- Show `S = bitCount 64 x`:
  have hS_eq : S = ∑ k ∈ Finset.range 8, bitCount 8 (b k) :=
    Finset.sum_congr rfl fun k hk => (pop8_props (hb256 k (Finset.mem_range.mp hk))).2.2.2.2.1
  rw [hS_eq]
  unfold bitCount
  have hsplit : ∀ m : ℕ, ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range 8, (if (b k).testBit r then 1 else 0) =
      ∑ i ∈ Finset.range (8 * m), if x.testBit i then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 8 * (m + 1) = 8 * m + 8 by ring, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr8 : r < 8 := Finset.mem_range.mp hr
      dsimp only [b]
      simp only [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, decide_eq_true hr8,
        Bool.true_and, Nat.testBit_shiftRight]
  exact hsplit 8

private theorem wpop64_bit_identity :
    (List.range 64).all (fun i =>
      (if (0xaaaaaaaaaaaaaaaa : Nat).testBit i then 1 else 0) +
      2 * (if (0xcccccccccccccccc : Nat).testBit i then 1 else 0) +
      4 * (if (0xf0f0f0f0f0f0f0f0 : Nat).testBit i then 1 else 0) +
      8 * (if (0xff00ff00ff00ff00 : Nat).testBit i then 1 else 0) +
      16 * (if (0xffff0000ffff0000 : Nat).testBit i then 1 else 0) +
      32 * (if 32 <= i then 1 else 0) == i) = true := by
  decide +kernel

/-- Exact soundness of the 64-bit weighted SWAR population count `wpop64`. -/
theorem wpop64_eq {x : ℕ} (hx : x < 2 ^ 64) : wpop64 x = bitWeightedCount 64 x := by
  unfold wpop64
  have hlt_and : ∀ m : ℕ, (x &&& m) < 2 ^ 64 := fun _ => lt_of_le_of_lt Nat.and_le_left hx
  have hlt_sh : (x >>> 32) < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [pop64_eq (hlt_and _), pop64_eq (hlt_and _), pop64_eq (hlt_and _),
    pop64_eq (hlt_and _), pop64_eq (hlt_and _), pop64_eq hlt_sh]
  unfold bitCount bitWeightedCount
  have hsh_sum : ∑ i ∈ Finset.range 64, (if (x >>> 32).testBit i then 1 else 0) =
      ∑ i ∈ Finset.range 64, (if x.testBit i ∧ 32 ≤ i then 1 else 0) := by
    have hsplit : ∑ i ∈ Finset.range 64, (if x.testBit i ∧ 32 ≤ i then 1 else 0) =
        (∑ i ∈ Finset.range 32, (if x.testBit i ∧ 32 ≤ i then 1 else 0)) +
        ∑ j ∈ Finset.range 32, (if x.testBit (32 + j) ∧ 32 ≤ 32 + j then 1 else 0) :=
      Finset.sum_range_add _ 32 32
    have hzero : ∑ i ∈ Finset.range 32, (if x.testBit i ∧ 32 ≤ i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [show ¬ 32 ≤ i by have := Finset.mem_range.mp hi; lia]
    have hsplit2 : ∑ i ∈ Finset.range 64, (if (x >>> 32).testBit i then 1 else 0) =
        (∑ j ∈ Finset.range 32, (if (x >>> 32).testBit j then 1 else 0)) +
        ∑ j ∈ Finset.range 32, (if (x >>> 32).testBit (32 + j) then 1 else 0) :=
      Finset.sum_range_add _ 32 32
    have hzero2 : ∑ j ∈ Finset.range 32, (if (x >>> 32).testBit (32 + j) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Nat.testBit_shiftRight, nat_testBit_eq_false_of_lt
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by lia)))]
      rfl
    rw [hsplit, hzero, zero_add, hsplit2, hzero2, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.testBit_shiftRight]; simp
  rw [hsh_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi64 : i < 64 := Finset.mem_range.mp hi
  have hid := List.all_eq_true.mp wpop64_bit_identity i (List.mem_range.mpr hi64)
  simp only [beq_iff_eq] at hid
  simp only [Nat.testBit_and]
  cases hxi : x.testBit i
  · simp
  · simp only [Bool.true_and, true_and, ↓reduceIte]
    have hsim : ∀ (b : Bool) (c : ℕ), c * (if b = true then 1 else 0) = c * (if b then 1 else 0) :=
      fun _ _ => rfl
    simpa [mul_ite, mul_one, mul_zero] using hid

private lemma bitCount_zero (n : ℕ) : bitCount n 0 = 0 := by
  simp [bitCount]

private lemma bitWeightedCount_zero (n : ℕ) : bitWeightedCount n 0 = 0 := by
  simp [bitWeightedCount]

private lemma bitCount_le_of_lt {n m x : ℕ} (hnm : n ≤ m) (hx : x < 2 ^ n) :
    bitCount m x = bitCount n x := by
  unfold bitCount
  rw [← Nat.add_sub_of_le hnm, Finset.sum_range_add]
  have h0 : ∑ j ∈ Finset.range (m - n), (if x.testBit (n + j) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [nat_testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by lia)))]
      rfl
  rw [h0, add_zero]

private lemma bitWeightedCount_le_of_lt {n m x : ℕ} (hnm : n ≤ m) (hx : x < 2 ^ n) :
    bitWeightedCount m x = bitWeightedCount n x := by
  unfold bitWeightedCount
  rw [← Nat.add_sub_of_le hnm, Finset.sum_range_add]
  have h0 : ∑ j ∈ Finset.range (m - n), (if x.testBit (n + j) then n + j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [nat_testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by lia)))]
      rfl
  rw [h0, add_zero]

private lemma MASK64_eq : MASK64 = 2 ^ 64 - 1 := by decide

private lemma popWords64_eq :
    ∀ (k off x c sw : ℕ),
      popWords64 k off x c sw =
        (c + bitCount (64 * k) x, sw + bitWeightedCount (64 * k) x + off * bitCount (64 * k) x)
  | 0, off, x, c, sw => by simp [popWords64, bitCount, bitWeightedCount]
  | k + 1, off, x, c, sw => by
    unfold popWords64
    by_cases hx0 : x = 0
    · subst hx0; simp [bitCount_zero, bitWeightedCount_zero]
    · simp only [beq_iff_eq, hx0, ↓reduceIte]
      let w := x &&& MASK64
      have hw_lt : w < 2 ^ 64 := by
        change (x &&& MASK64) < 2 ^ 64
        rw [MASK64_eq]
        exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos 64) (by decide))
      have hmask_tb : ∀ i < 64, w.testBit i = x.testBit i := by
        intro i hi
        change (x &&& MASK64).testBit i = x.testBit i
        rw [MASK64_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
      have hbc_split : bitCount (64 * (k + 1)) x = bitCount 64 w + bitCount (64 * k) (x >>> 64) := by
        unfold bitCount
        rw [show 64 * (k + 1) = 64 + 64 * k by ring, Finset.sum_range_add]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i hi => by rw [hmask_tb i (Finset.mem_range.mp hi)])
          (Finset.sum_congr rfl fun i _ => by rw [Nat.testBit_shiftRight])
      have hbw_split : bitWeightedCount (64 * (k + 1)) x =
          bitWeightedCount 64 w + bitWeightedCount (64 * k) (x >>> 64) +
            64 * bitCount (64 * k) (x >>> 64) := by
        unfold bitWeightedCount bitCount
        rw [show 64 * (k + 1) = 64 + 64 * k by ring, Finset.sum_range_add, Finset.mul_sum,
          add_assoc, ← Finset.sum_add_distrib]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i hi => by rw [hmask_tb i (Finset.mem_range.mp hi)])
          (Finset.sum_congr rfl fun i _ => by
            rw [Nat.testBit_shiftRight]
            cases x.testBit (64 + i)
            · simp
            · simp; ring)
      change (if w = 0 then popWords64 k (off + 64) (x >>> 64) c sw
        else let pc := pop64 w; popWords64 k (off + 64) (x >>> 64) (c + pc) (sw + wpop64 w + off * pc)) = _
      by_cases hw0 : w = 0
      · simp only [hw0, ↓reduceIte]
        rw [popWords64_eq k (off + 64) (x >>> 64) c sw]
        rw [hw0, bitCount_zero, zero_add] at hbc_split
        rw [hw0, bitWeightedCount_zero, zero_add] at hbw_split
        rw [hbc_split, hbw_split]
        exact Prod.ext rfl (by ring)
      · simp only [hw0, ↓reduceIte]
        rw [popWords64_eq k (off + 64) (x >>> 64) (c + pop64 w) (sw + wpop64 w + off * pop64 w),
          pop64_eq hw_lt, wpop64_eq hw_lt, hbc_split, hbw_split]
        ext <;> dsimp only <;> ring

private lemma popChunk_eq {ch w : ℕ} (hch : ch ≤ 64 ∨ 64 ∣ ch) (hw : w < 2 ^ ch) :
    popChunk ch w = (bitCount ch w, bitWeightedCount ch w) := by
  unfold popChunk
  by_cases hle : ch ≤ 64
  · simp only [hle, ↓reduceIte]
    have hw64 : w < 2 ^ 64 := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
    rw [pop64_eq hw64, bitCount_le_of_lt hle hw]
    by_cases hc0 : bitCount ch w = 0
    · simp only [beq_iff_eq, hc0, ↓reduceIte, Prod.mk.injEq, true_and]
      have hall : ∀ i ∈ Finset.range ch, w.testBit i = false := by
        intro i hi
        by_contra hne
        have ht : w.testBit i = true := by cases h : w.testBit i <;> simp_all
        have hpos : 0 < bitCount ch w := by
          unfold bitCount
          have hmem : (if w.testBit i then 1 else 0) ≤ ∑ j ∈ Finset.range ch, if w.testBit j then 1 else 0 :=
            Finset.single_le_sum (f := fun j => if w.testBit j then 1 else 0) (fun _ _ => Nat.zero_le _) hi
          simp only [ht, ↓reduceIte] at hmem; lia
        lia
      symm; unfold bitWeightedCount
      exact Finset.sum_eq_zero fun i hi => by simp [hall i hi]
    · simp only [beq_iff_eq, hc0, ↓reduceIte, wpop64_eq hw64, bitWeightedCount_le_of_lt hle hw]
  · simp only [hle, ↓reduceIte]
    have hdvd : 64 ∣ ch := hch.resolve_left hle
    rw [popWords64_eq (ch / 64) 0 w 0 0, Nat.mul_div_cancel' hdvd]
    simp

/-! ## Section 4: `scanExact*` & `runExactSegs` Soundness (`j ≤ 224`) -/

private structure ExactAccValid (L0 cur : ℕ) (a : ExactNatAcc) : Prop where
  cnt_eq  : a.cnt = (oddPrimesIdx L0 cur).card
  mLo_le  : (a.mLo : ℝ) / (PREC20 : ℝ) ≤ ∑ i ∈ oddPrimesIdx L0 cur, (1 : ℝ) / (2 * (i : ℝ))
  mHi_ge  : ∑ i ∈ oddPrimesIdx L0 cur, (1 : ℝ) / (2 * (i : ℝ)) ≤ (a.mHi : ℝ) / (PREC20 : ℝ)
  sqLo_le : (a.sqLo : ℝ) / (PREC20 : ℝ) ≤
      ∑ i ∈ oddPrimesIdx L0 cur, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ)))
  sqHi_ge : ∑ i ∈ oddPrimesIdx L0 cur, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ))) ≤
      (a.sqHi : ℝ) / (PREC20 : ℝ)
  sLo_le  : (a.sLo : ℝ) / (PREC20 : ℝ) ≤
      ∏ i ∈ oddPrimesIdx L0 cur, (1 - (1 : ℝ) / (2 * (i : ℝ)))
  sHi_ge  : ∏ i ∈ oddPrimesIdx L0 cur, (1 - (1 : ℝ) / (2 * (i : ℝ))) ≤ (a.sHi : ℝ) / (PREC20 : ℝ)

private lemma exactAccValid_toSummary {L0 L1 : ℕ} {a : ExactNatAcc}
    (h : ExactAccValid L0 L1 a) : ElemSummaryValidIdx L0 L1 a.toSummary :=
  ⟨h.cnt_eq, h.mLo_le, h.mHi_ge, h.sqLo_le, h.sqHi_ge, Int.natCast_nonneg _, h.sLo_le, h.sHi_ge⟩

private lemma exactAccValid_step_false {L0 cur : ℕ} {a : ExactNatAcc}
    (hL0 : L0 ≤ cur) (hnp : ¬ (2 * cur + 1).Prime) (hv : ExactAccValid L0 cur a) :
    ExactAccValid L0 (cur + 1) a := by
  have heq : oddPrimesIdx L0 (cur + 1) = oddPrimesIdx L0 cur := by
    ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hne : i ≠ cur := fun h => by subst h; exact hnp hp
      exact ⟨⟨h1, by lia⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by lia⟩, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [heq]
  · exact hv.cnt_eq
  · exact hv.mLo_le
  · exact hv.mHi_ge
  · exact hv.sqLo_le
  · exact hv.sqHi_ge
  · exact hv.sLo_le
  · exact hv.sHi_ge

private lemma exactAccValid_step_true {L0 cur : ℕ} {cnt mLo mHi sqLo sqHi sLo sHi : ℕ}
    (hL0_pos : 1 ≤ L0) (hL0 : L0 ≤ cur) (hp : (2 * cur + 1).Prime)
    (hv : ExactAccValid L0 cur ⟨cnt, mLo, mHi, sqLo, sqHi, sLo, sHi⟩) :
    let p := 2 * cur + 1
    let pm1 := p - 1
    let pm2 := p - 2
    ExactAccValid L0 (cur + 1)
      ⟨cnt + 1, mLo + PREC20 / pm1, mHi + ceilDivNat PREC20 pm1,
       sqLo + PREC20 / (p * pm1), sqHi + ceilDivNat PREC20 (p * pm1),
       (sLo * pm2) / pm1, ceilDivNat (sHi * pm2) pm1⟩ := by
  intro p pm1 pm2
  have hcur_pos : 1 ≤ cur := hL0_pos.trans hL0
  have hnotmem : cur ∉ oddPrimesIdx L0 cur := by simp [oddPrimesIdx]
  have hins : oddPrimesIdx L0 (cur + 1) = insert cur (oddPrimesIdx L0 cur) := by
    ext i; simp only [oddPrimesIdx, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, hlt⟩, hpr⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hpr⟩)
      · exact ⟨⟨hL0, Nat.lt_succ_self _⟩, hp⟩
      · exact ⟨⟨h1, Nat.lt_succ_of_lt h2⟩, hpr⟩
  have hP := PREC20_pos_real
  have hpm1_pos : 0 < pm1 := by dsimp [pm1, p]; lia
  have hpm1R : (pm1 : ℝ) = 2 * (cur : ℝ) := by dsimp [pm1, p]; push_cast; ring
  have hpR : (p : ℝ) = 2 * (cur : ℝ) + 1 := by dsimp [p]; push_cast; ring
  have hpm2R : (pm2 : ℝ) = 2 * (cur : ℝ) - 1 := by
    dsimp [pm2, p]; rw [Nat.cast_sub (by lia)]; push_cast; ring
  have hpm1_ne : (pm1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpm1_pos.ne'
  have hsurv_fac : 1 - (1 : ℝ) / (2 * (cur : ℝ)) = (pm2 : ℝ) / (pm1 : ℝ) := by
    rw [hpm1R, hpm2R]; field_simp [show (2 : ℝ) * (cur : ℝ) ≠ 0 by positivity]
  have hprod_nn := prod_oddPrimesIdx_nonneg (L1 := cur) hL0_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hins, Finset.card_insert_of_notMem hnotmem]; exact congrArg (· + 1) hv.cnt_eq
  · rw [hins, Finset.sum_insert hnotmem]
    have h1 := nat_div_real_le_sieve PREC20 pm1 hpm1_pos
    have h2 : ((PREC20 / pm1 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ (1 : ℝ) / (2 * (cur : ℝ)) := by
      rw [← hpm1R]
      calc ((PREC20 / pm1 : ℕ) : ℝ) / (PREC20 : ℝ)
          ≤ ((PREC20 : ℝ) / (pm1 : ℝ)) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
        _ = 1 / (pm1 : ℝ) := by field_simp [hP.ne', hpm1_ne]
    push_cast; rw [add_div]; linarith [hv.mLo_le]
  · rw [hins, Finset.sum_insert hnotmem]
    have h1 := le_ceilDivNat_real PREC20 pm1 hpm1_pos
    have h2 : (1 : ℝ) / (2 * (cur : ℝ)) ≤ ((ceilDivNat PREC20 pm1 : ℕ) : ℝ) / (PREC20 : ℝ) := by
      rw [← hpm1R]
      calc (1 : ℝ) / (pm1 : ℝ)
          = ((PREC20 : ℝ) / (pm1 : ℝ)) / (PREC20 : ℝ) := by field_simp [hP.ne', hpm1_ne]
        _ ≤ ((ceilDivNat PREC20 pm1 : ℕ) : ℝ) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
    push_cast; rw [add_div]; linarith [hv.mHi_ge]
  · rw [hins, Finset.sum_insert hnotmem]
    have hpp_pos : 0 < p * pm1 := Nat.mul_pos (by dsimp [p]; lia) hpm1_pos
    have h1 := nat_div_real_le_sieve PREC20 (p * pm1) hpp_pos
    have h2 : ((PREC20 / (p * pm1) : ℕ) : ℝ) / (PREC20 : ℝ) ≤ (1 : ℝ) / ((2 * (cur : ℝ) + 1) * (2 * (cur : ℝ))) := by
      rw [← hpR, ← hpm1R]
      calc ((PREC20 / (p * pm1) : ℕ) : ℝ) / (PREC20 : ℝ)
          ≤ ((PREC20 : ℝ) / ((p * pm1 : ℕ) : ℝ)) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
        _ = 1 / ((p : ℝ) * (pm1 : ℝ)) := by push_cast; field_simp [hP.ne', hpm1_ne, Nat.cast_ne_zero.mpr (by dsimp [p]; lia : p ≠ 0)]
    push_cast; rw [add_div]; linarith [hv.sqLo_le]
  · rw [hins, Finset.sum_insert hnotmem]
    have hpp_pos : 0 < p * pm1 := Nat.mul_pos (by dsimp [p]; lia) hpm1_pos
    have h1 := le_ceilDivNat_real PREC20 (p * pm1) hpp_pos
    have h2 : (1 : ℝ) / ((2 * (cur : ℝ) + 1) * (2 * (cur : ℝ))) ≤
        ((ceilDivNat PREC20 (p * pm1) : ℕ) : ℝ) / (PREC20 : ℝ) := by
      rw [← hpR, ← hpm1R]
      calc (1 : ℝ) / ((p : ℝ) * (pm1 : ℝ))
          = ((PREC20 : ℝ) / ((p * pm1 : ℕ) : ℝ)) / (PREC20 : ℝ) := by
            push_cast; field_simp [hP.ne', hpm1_ne, Nat.cast_ne_zero.mpr (by dsimp [p]; lia : p ≠ 0)]
        _ ≤ ((ceilDivNat PREC20 (p * pm1) : ℕ) : ℝ) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
    push_cast; rw [add_div]; linarith [hv.sqHi_ge]
  · rw [hins, Finset.prod_insert hnotmem, hsurv_fac]
    have h1 := nat_div_real_le_sieve (sLo * pm2) pm1 hpm1_pos
    calc (((sLo * pm2) / pm1 : ℕ) : ℝ) / (PREC20 : ℝ)
        ≤ (((sLo * pm2 : ℕ) : ℝ) / (pm1 : ℝ)) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
      _ = ((pm2 : ℝ) / (pm1 : ℝ)) * ((sLo : ℝ) / (PREC20 : ℝ)) := by push_cast; ring
      _ ≤ ((pm2 : ℝ) / (pm1 : ℝ)) * _ := mul_le_mul_of_nonneg_left hv.sLo_le (by positivity)
  · rw [hins, Finset.prod_insert hnotmem, hsurv_fac]
    have h1 := le_ceilDivNat_real (sHi * pm2) pm1 hpm1_pos
    calc ((pm2 : ℝ) / (pm1 : ℝ)) * _
        ≤ ((pm2 : ℝ) / (pm1 : ℝ)) * ((sHi : ℝ) / (PREC20 : ℝ)) := mul_le_mul_of_nonneg_left hv.sHi_ge (by positivity)
      _ = (((sHi * pm2 : ℕ) : ℝ) / (pm1 : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
      _ ≤ ((ceilDivNat (sHi * pm2) pm1 : ℕ) : ℝ) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le

private lemma exactAccValid_skip_zero {L0 cur k : ℕ} {a : ExactNatAcc}
    (hL0 : L0 ≤ cur) (hzero : ∀ j < k, ¬ (2 * (cur + j) + 1).Prime) (hv : ExactAccValid L0 cur a) :
    ExactAccValid L0 (cur + k) a := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    have h1 := ih (fun j hj => hzero j (Nat.lt_succ_of_lt hj))
    exact exactAccValid_step_false (by lia) (hzero k (Nat.lt_succ_self k)) h1

private lemma shiftRight_lt_two_pow {x a b : ℕ} (hx : x < 2 ^ a) :
    x >>> b < 2 ^ (a - b) := by
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : b ≤ a
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b), ← Nat.pow_add, Nat.sub_add_cancel h]
    exact hx
  · rw [Nat.sub_eq_zero_of_le (by lia), pow_zero, Nat.lt_one_iff]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by lia)))

private lemma scanExactBits_valid {L0 L1 : ℕ} (hL0_pos : 1 ≤ L0) :
    ∀ (k cur w cnt mLo mHi sqLo sqHi sLo sHi : ℕ),
      L0 ≤ cur →
      w < 2 ^ (L1 - cur) →
      (∀ j < min k (L1 - cur), w.testBit j = decide (2 * (cur + j) + 1).Prime) →
      ExactAccValid L0 (min cur L1) ⟨cnt, mLo, mHi, sqLo, sqHi, sLo, sHi⟩ →
      ExactAccValid L0 (min (cur + k) L1)
        (scanExactBits (2 * cur + 1) k w cnt mLo mHi sqLo sqHi sLo sHi)
  | 0, cur, _, _, _, _, _, _, _, _, _, _, _, hv => by simpa [scanExactBits] using hv
  | k + 1, cur, w, cnt, mLo, mHi, sqLo, sqHi, sLo, sHi, hL0, hw_lt, htb, hv => by
    unfold scanExactBits
    by_cases hw0 : w = 0
    · simp only [beq_iff_eq, hw0, ↓reduceIte]
      by_cases hcur : L1 ≤ cur
      · have h1 : min cur L1 = L1 := min_eq_right hcur
        have h2 : min (cur + (k + 1)) L1 = L1 := min_eq_right (by lia)
        rw [h1] at hv; rw [h2]; exact hv
      · have h1 : min cur L1 = cur := min_eq_left (by lia)
        rw [h1] at hv
        have hskip := exactAccValid_skip_zero (k := min (cur + (k + 1)) L1 - cur) hL0 (fun j hj => by
          have hj' : j < min (k + 1) (L1 - cur) := by lia
          have := htb j hj'
          rw [hw0, Nat.zero_testBit] at this
          exact of_decide_eq_false this.symm) hv
        rwa [Nat.add_sub_of_le (by lia)] at hskip
    · simp only [beq_iff_eq, hw0, ↓reduceIte]
      have hcur_lt : cur < L1 := by
        by_contra hge
        have : L1 - cur = 0 := by lia
        rw [this, pow_zero] at hw_lt; lia
      have hmin_cur : min cur L1 = cur := min_eq_left hcur_lt.le
      rw [hmin_cur] at hv
      have h0 := htb 0 (by lia)
      simp only [Nat.add_zero] at h0
      have hbit0 : (w &&& 1 = 1) ↔ w.testBit 0 = true := by
        unfold Nat.testBit; rw [Nat.and_comm]; simp
      have hw_next : w >>> 1 < 2 ^ (L1 - (cur + 1)) := by
        simpa [show L1 - cur - 1 = L1 - (cur + 1) by lia] using shiftRight_lt_two_pow (b := 1) hw_lt
      have htb_next : ∀ j < min k (L1 - (cur + 1)),
          (w >>> 1).testBit j = decide (2 * ((cur + 1) + j) + 1).Prime := by
        intro j hj
        rw [Nat.testBit_shiftRight, show 1 + j = j + 1 by lia, htb (j + 1) (by lia)]
        congr 1; ring_nf
      simp only [hbit0, h0]
      by_cases hpr : (2 * cur + 1).Prime
      · simp only [decide_eq_true hpr, ↓reduceIte]
        have hstep := exactAccValid_step_true hL0_pos hL0 hpr hv
        rw [← min_eq_left (by lia : cur + 1 ≤ L1)] at hstep
        have hrec := scanExactBits_valid hL0_pos k (cur + 1) (w >>> 1) _ _ _ _ _ _ _
          (by lia) hw_next htb_next hstep
        rw [show 2 * cur + 1 + 2 = 2 * (cur + 1) + 1 by lia,
          ← show cur + 1 + k = cur + (k + 1) by lia]
        exact hrec
      · simp only [decide_eq_false hpr, Bool.false_eq_true, ↓reduceIte]
        have hstep := exactAccValid_step_false hL0 hpr hv
        rw [← min_eq_left (by lia : cur + 1 ≤ L1)] at hstep
        have hrec := scanExactBits_valid hL0_pos k (cur + 1) (w >>> 1) _ _ _ _ _ _ _
          (by lia) hw_next htb_next hstep
        rw [show 2 * cur + 1 + 2 = 2 * (cur + 1) + 1 by lia,
          ← show cur + 1 + k = cur + (k + 1) by lia]
        exact hrec

private lemma scanExactBlock_valid {L0 L1 : ℕ} (hL0_pos : 1 ≤ L0) :
    ∀ (n cur blk cnt mLo mHi sqLo sqHi sLo sHi : ℕ),
      L0 ≤ cur →
      blk < 2 ^ (L1 - cur) →
      (∀ j < min (64 * n) (L1 - cur), blk.testBit j = decide (2 * (cur + j) + 1).Prime) →
      ExactAccValid L0 (min cur L1) ⟨cnt, mLo, mHi, sqLo, sqHi, sLo, sHi⟩ →
      ExactAccValid L0 (min (cur + 64 * n) L1)
        (scanExactBlock (2 * cur + 1) n blk cnt mLo mHi sqLo sqHi sLo sHi)
  | 0, cur, _, _, _, _, _, _, _, _, _, _, _, hv => by simpa [scanExactBlock] using hv
  | n + 1, cur, blk, cnt, mLo, mHi, sqLo, sqHi, sLo, sHi, hL0, hblk_lt, htb, hv => by
    unfold scanExactBlock
    by_cases hblk0 : blk = 0
    · simp only [beq_iff_eq, hblk0, ↓reduceIte]
      by_cases hcur : L1 ≤ cur
      · rw [min_eq_right hcur] at hv; rw [min_eq_right (by lia)]; exact hv
      · rw [min_eq_left (by lia)] at hv
        have hskip := exactAccValid_skip_zero (k := min (cur + 64 * (n + 1)) L1 - cur) hL0 (fun j hj => by
          have := htb j (by lia)
          rw [hblk0, Nat.zero_testBit] at this
          exact of_decide_eq_false this.symm) hv
        rwa [Nat.add_sub_of_le (by lia)] at hskip
    · simp only [beq_iff_eq, hblk0, ↓reduceIte]
      have hcur_lt : cur < L1 := by
        by_contra hge
        have : L1 - cur = 0 := by lia
        rw [this, pow_zero] at hblk_lt; lia
      set w := blk &&& MASK64
      have hw_lt : w < 2 ^ (L1 - cur) := lt_of_le_of_lt Nat.and_le_left hblk_lt
      have htb_w : ∀ j < min 64 (L1 - cur), w.testBit j = decide (2 * (cur + j) + 1).Prime := by
        intro j hj
        dsimp [w, MASK64]
        rw [Nat.testBit_and, show (0xffffffffffffffff : ℕ) = 2 ^ 64 - 1 by decide,
          Nat.testBit_two_pow_sub_one, decide_eq_true (by lia), Bool.and_true]
        exact htb j (by lia)
      have hblk_next : blk >>> 64 < 2 ^ (L1 - (cur + 64)) := by
        simpa [show L1 - cur - 64 = L1 - (cur + 64) by lia] using shiftRight_lt_two_pow (b := 64) hblk_lt
      have htb_next : ∀ j < min (64 * n) (L1 - (cur + 64)),
          (blk >>> 64).testBit j = decide (2 * ((cur + 64) + j) + 1).Prime := by
        intro j hj
        rw [Nat.testBit_shiftRight, htb (64 + j) (by lia)]
        congr 1; ring_nf
      by_cases hw0 : w = 0
      · simp only [hw0, ↓reduceIte]
        have hskip : ExactAccValid L0 (min (cur + 64) L1) ⟨cnt, mLo, mHi, sqLo, sqHi, sLo, sHi⟩ := by
          rw [min_eq_left hcur_lt.le] at hv
          have hs := exactAccValid_skip_zero (k := min (cur + 64) L1 - cur) hL0 (fun j hj => by
            have := htb_w j (by lia); rw [hw0, Nat.zero_testBit] at this
            exact of_decide_eq_false this.symm) hv
          rwa [Nat.add_sub_of_le (by lia)] at hs
        have hrec := scanExactBlock_valid hL0_pos n (cur + 64) (blk >>> 64) cnt mLo mHi sqLo sqHi sLo sHi
          (by lia) hblk_next htb_next hskip
        simpa [show 2 * cur + 1 + 128 = 2 * (cur + 64) + 1 by lia,
          show cur + 64 + 64 * n = cur + 64 * (n + 1) by lia] using hrec
      · simp only [hw0, ↓reduceIte]
        have hstep := scanExactBits_valid hL0_pos 64 cur w cnt mLo mHi sqLo sqHi sLo sHi hL0 hw_lt htb_w hv
        have hrec := scanExactBlock_valid hL0_pos n (cur + 64) (blk >>> 64) _ _ _ _ _ _ _
          (by lia) hblk_next htb_next hstep
        rw [show 2 * cur + 1 + 128 = 2 * (cur + 64) + 1 by lia,
          ← show cur + 64 + 64 * n = cur + 64 * (n + 1) by lia]
        exact hrec

private lemma elemSummaryValidIdx_skip_zero {L0 cur k : ℕ} {acc : ElemSummary}
    (_hL0 : L0 ≤ cur) (hzero : ∀ j < k, ¬ (2 * (cur + j) + 1).Prime)
    (hv : ElemSummaryValidIdx L0 cur acc) :
    ElemSummaryValidIdx L0 (cur + k) acc := by
  have heq : oddPrimesIdx L0 (cur + k) = oddPrimesIdx L0 cur := by
    ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hlt : i < cur
      · exact ⟨⟨h1, hlt⟩, hp⟩
      · exfalso; exact hzero (i - cur) (by lia) (by rwa [Nat.add_sub_of_le (by lia)])
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by lia⟩, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hv.sLo_nn, ?_, ?_⟩ <;> rw [heq]
  · exact hv.cnt_eq
  · exact hv.mLo_le
  · exact hv.mHi_ge
  · exact hv.sqLo_le
  · exact hv.sqHi_ge
  · exact hv.sLo_le
  · exact hv.sHi_ge

private lemma shiftLeft_one_sub_one (k : ℕ) : (1 <<< k) - 1 = 2 ^ k - 1 := by
  rw [Nat.shiftLeft_eq, one_mul]

private lemma and_two_pow_sub_one_lt (a k : ℕ) : (a &&& (2 ^ k - 1)) < 2 ^ k :=
  lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos k) (by decide))

private lemma BLOCK_MASK4096_eq : BLOCK_MASK4096 = 2 ^ 4096 - 1 :=
  shiftLeft_one_sub_one 4096

private lemma scanExactBlocks_valid {L0 L1 : ℕ} (hL0_pos : 1 ≤ L0) :
    ∀ (n cur pm : ℕ) (acc : ElemSummary),
      L0 ≤ cur →
      pm < 2 ^ (L1 - cur) →
      L1 ≤ cur + 4096 * n →
      (∀ j < L1 - cur, pm.testBit j = decide (2 * (cur + j) + 1).Prime) →
      ElemSummaryValidIdx L0 (min cur L1) acc →
      ElemSummaryValidIdx L0 L1 (scanExactBlocks (2 * cur + 1) n pm acc)
  | 0, cur, _, acc, _, _, hL1cur, _, hv => by
    rw [min_eq_right (by lia)] at hv
    simpa [scanExactBlocks] using hv
  | n + 1, cur, pm, acc, hL0, hpm_lt, hL1cur, htb, hv => by
    unfold scanExactBlocks
    by_cases hpm0 : pm = 0
    · simp only [beq_iff_eq, hpm0, ↓reduceIte]
      by_cases hcur : L1 ≤ cur
      · rwa [min_eq_right hcur] at hv
      · rw [min_eq_left (by lia)] at hv
        have hzero : ∀ j < L1 - cur, ¬ (2 * (cur + j) + 1).Prime := by
          intro j hj
          have := htb j hj
          rw [hpm0, Nat.zero_testBit] at this
          exact of_decide_eq_false this.symm
        simpa [Nat.add_sub_of_le (by lia : cur ≤ L1)] using elemSummaryValidIdx_skip_zero hL0 hzero hv
    · simp only [beq_iff_eq, hpm0, ↓reduceIte]
      have hcur_lt : cur < L1 := by
        by_contra hge
        have : L1 - cur = 0 := by lia
        rw [this, pow_zero] at hpm_lt; lia
      rw [min_eq_left hcur_lt.le] at hv
      generalize hblk_def : pm &&& BLOCK_MASK4096 = blk
      set cur' := min (cur + 4096) L1
      have hcur'_le : cur ≤ cur' := by dsimp [cur']; lia
      have hblk_lt : blk < 2 ^ (cur' - cur) := by
        have h1 : blk < 2 ^ (L1 - cur) := by
          rw [← hblk_def]; exact lt_of_le_of_lt Nat.and_le_left hpm_lt
        have h2 : blk < 2 ^ 4096 := by
          rw [← hblk_def, BLOCK_MASK4096_eq]; exact and_two_pow_sub_one_lt pm 4096
        by_cases hle : cur + 4096 ≤ L1
        · rw [show cur' - cur = 4096 by dsimp [cur']; lia]; exact h2
        · rw [show cur' - cur = L1 - cur by dsimp [cur']; lia]; exact h1
      have hblk_tb : ∀ j < cur' - cur, blk.testBit j = decide (2 * (cur + j) + 1).Prime := by
        intro j hj
        rw [← hblk_def, BLOCK_MASK4096_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
          decide_eq_true (by dsimp [cur'] at hj; lia), Bool.and_true]
        exact htb j (by dsimp [cur'] at hj; lia)
      have hacc' : ElemSummaryValidIdx L0 cur'
          (if blk = 0 then acc else mergeSummary acc (scanExactBlock (2 * cur + 1) 64 blk 0 0 0 0 0 PREC20 PREC20).toSummary) := by
        by_cases hblk0 : blk = 0
        · simp only [hblk0, ↓reduceIte]
          have hzero : ∀ j < cur' - cur, ¬ (2 * (cur + j) + 1).Prime := by
            intro j hj
            have h1 := hblk_tb j hj
            rw [hblk0, Nat.zero_testBit] at h1
            exact of_decide_eq_false h1.symm
          simpa [Nat.add_sub_of_le hcur'_le] using elemSummaryValidIdx_skip_zero hL0 hzero hv
        · simp only [hblk0, ↓reduceIte]
          have hblk_step : ElemSummaryValidIdx cur cur'
              (scanExactBlock (2 * cur + 1) 64 blk 0 0 0 0 0 PREC20 PREC20).toSummary := by
            have hinit : ExactAccValid cur (min cur cur') ⟨0, 0, 0, 0, 0, PREC20, PREC20⟩ := by
              rw [min_eq_left hcur'_le]
              have hP : (PREC20 : ℝ) ≠ 0 := PREC20_pos_real.ne'
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [oddPrimesIdx_empty le_rfl, div_self hP]
            have h_all := scanExactBlock_valid (L0 := cur) (L1 := cur') (hL0_pos.trans hL0) 64 cur blk
              0 0 0 0 0 PREC20 PREC20 le_rfl hblk_lt
              (fun j hj => hblk_tb j (by lia)) hinit
            have hmin_eq : min (cur + 64 * 64) cur' = cur' := by dsimp [cur']; lia
            rw [hmin_eq] at h_all
            exact exactAccValid_toSummary h_all
          exact mergeSummary_validIdx hL0_pos hL0 hcur'_le hv hblk_step
      have hpm_next : pm >>> 4096 < 2 ^ (L1 - (cur + 4096)) := by
        simpa [show L1 - cur - 4096 = L1 - (cur + 4096) by lia] using shiftRight_lt_two_pow (b := 4096) hpm_lt
      have htb_next : ∀ j < L1 - (cur + 4096),
          (pm >>> 4096).testBit j = decide (2 * ((cur + 4096) + j) + 1).Prime := by
        intro j hj
        rw [Nat.testBit_shiftRight, htb (4096 + j) (by lia)]
        congr 1; ring_nf
      have hrec := scanExactBlocks_valid hL0_pos n (cur + 4096) (pm >>> 4096)
        (if blk = 0 then acc else mergeSummary acc (scanExactBlock (2 * cur + 1) 64 blk 0 0 0 0 0 PREC20 PREC20).toSummary)
        (by lia) hpm_next (by lia) htb_next hacc'
      rw [show 2 * cur + 1 + 8192 = 2 * (cur + 4096) + 1 by ring]
      exact hrec

private lemma evalExactSeg_validIdx {L0 W : ℕ} (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + W) ≤ 13368 * 13368) :
    ElemSummaryValidIdx L0 (L0 + W) (evalExactSeg L0 W) := by
  unfold evalExactSeg
  have hspec := segPrimeMask_spec hL0 hhi
  have hnb : L0 + W ≤ L0 + 4096 * ((W + 4095) / 4096) := by
    have hmod := Nat.div_add_mod (W + 4095) 4096
    have hlt := Nat.mod_lt (W + 4095) (by decide : 0 < 4096)
    lia
  refine scanExactBlocks_valid (L0 := L0) (L1 := L0 + W) hL0 ((W + 4095) / 4096) L0 (segPrimeMask L0 W) emptySummary
    le_rfl (by simpa [Nat.add_sub_cancel_left] using hspec.1) hnb
    (fun j hj => hspec.2 j (by lia)) ?_
  rw [min_eq_left (by lia)]
  exact emptySummary_validIdx le_rfl

private lemma runExactSegs_validIdx {L0 L1 : ℕ} (hL0_pos : 1 ≤ L0) (hhi : 2 * L1 ≤ 13368 * 13368) :
    ∀ (fuel L : ℕ) (acc : ElemSummary),
      L0 ≤ L → L ≤ L1 → L1 ≤ L + fuel * SEG_W_EXACT →
      ElemSummaryValidIdx L0 L acc →
      ElemSummaryValidIdx L0 L1 (runExactSegs fuel L L1 acc)
  | 0, L, acc, _, hLL1, hfuel, hv => by
    have : L = L1 := by lia
    subst this; simpa [runExactSegs] using hv
  | fuel + 1, L, acc, hL0L, hLL1, hfuel, hv => by
    unfold runExactSegs
    by_cases hle : L1 ≤ L
    · have : L = L1 := by lia
      subst this; simpa [hle] using hv
    · simp only [hle, ↓reduceIte]
      set W := min SEG_W_EXACT (L1 - L)
      have hseg := evalExactSeg_validIdx (L0 := L) (W := W) (hL0_pos.trans hL0L) (by dsimp [W]; lia)
      have hmerged := mergeSummary_validIdx hL0_pos hL0L (by lia : L ≤ L + W) hv hseg
      exact runExactSegs_validIdx hL0_pos hhi fuel (L + W) _ (by lia) (by dsimp [W]; lia) (by dsimp [W, SEG_W_EXACT] at hfuel ⊢; lia) hmerged

/-! ## Section 5: `scanSwar*`, `expNegLo20`/`expNegHi20`, & `finalizeSwarBin` Soundness (`225 ≤ j ≤ 304`) -/

private structure SwarAccValidIdx (L0 L1 : ℕ) (a : SwarNatAcc) : Prop where
  cnt_eq  : a.cnt = (oddPrimesIdx L0 L1).card
  mLo_le  : (((a.mLoP : ℤ) - (a.mLoN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) ≤
      ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / (2 * (i : ℝ))
  mHi_ge  : ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / (2 * (i : ℝ)) ≤
      (((a.mHiP : ℤ) - (a.mHiN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ)
  sqLo_le : (a.sqLo : ℝ) / (PREC20 : ℝ) ≤
      ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ)))
  sqHi_ge : ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ))) ≤
      (a.sqHi : ℝ) / (PREC20 : ℝ)

private lemma emptySwarAcc_validIdx {L0 L1 : ℕ} (h : L1 ≤ L0) :
    SwarAccValidIdx L0 L1 emptySwarAcc := by
  have hemp := oddPrimesIdx_empty h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [emptySwarAcc, hemp]

private lemma addSwarAcc_validIdx {L0 L1 L2 : ℕ} {a b : SwarNatAcc}
    (h01 : L0 ≤ L1) (h12 : L1 ≤ L2)
    (ha : SwarAccValidIdx L0 L1 a) (hb : SwarAccValidIdx L1 L2 b) :
    SwarAccValidIdx L0 L2 (addSwarAcc a b) := by
  have hdisj := oddPrimesIdx_disjoint (L0 := L0) (L1 := L1) (L2 := L2)
  have hunion := oddPrimesIdx_union h01 h12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [addSwarAcc, ← hunion, Finset.card_union_of_disjoint hdisj, ha.cnt_eq, hb.cnt_eq]
  · simp only [addSwarAcc, ← hunion, Finset.sum_union hdisj]
    have hsplit : ((((a.mLoP + b.mLoP : ℕ) : ℤ) - ((a.mLoN + b.mLoN : ℕ) : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) =
        (((a.mLoP : ℤ) - (a.mLoN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) +
        (((b.mLoP : ℤ) - (b.mLoN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) := by push_cast; ring
    linarith [ha.mLo_le, hb.mLo_le]
  · simp only [addSwarAcc, ← hunion, Finset.sum_union hdisj]
    have hsplit : ((((a.mHiP + b.mHiP : ℕ) : ℤ) - ((a.mHiN + b.mHiN : ℕ) : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) =
        (((a.mHiP : ℤ) - (a.mHiN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) +
        (((b.mHiP : ℤ) - (b.mHiN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) := by push_cast; ring
    linarith [ha.mHi_ge, hb.mHi_ge]
  · simp only [addSwarAcc, ← hunion, Finset.sum_union hdisj]
    push_cast; rw [add_div]; linarith [ha.sqLo_le, hb.sqLo_le]
  · simp only [addSwarAcc, ← hunion, Finset.sum_union hdisj]
    push_cast; rw [add_div]; linarith [ha.sqHi_ge, hb.sqHi_ge]

private lemma swarAccValidIdx_skip_zero {L0 cur k : ℕ} {a : SwarNatAcc}
    (_hL0 : L0 ≤ cur) (hzero : ∀ j < k, ¬ (2 * (cur + j) + 1).Prime)
    (hv : SwarAccValidIdx L0 cur a) :
    SwarAccValidIdx L0 (cur + k) a := by
  have heq : oddPrimesIdx L0 (cur + k) = oddPrimesIdx L0 cur := by
    ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hlt : i < cur
      · exact ⟨⟨h1, hlt⟩, hp⟩
      · exfalso; exact hzero (i - cur) (by lia) (by rwa [Nat.add_sub_of_le (by lia)])
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by lia⟩, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [heq]
  · exact hv.cnt_eq
  · exact hv.mLo_le
  · exact hv.mHi_ge
  · exact hv.sqLo_le
  · exact hv.sqHi_ge

private lemma bitCount_eq_oddPrimesIdx_card {cur cur' ch w : ℕ}
    (hcur : cur ≤ cur') (hch : cur' - cur ≤ ch)
    (hw_lt : w < 2 ^ (cur' - cur))
    (htb : ∀ j < cur' - cur, w.testBit j = decide (2 * (cur + j) + 1).Prime) :
    bitCount ch w = (oddPrimesIdx cur cur').card := by
  rw [bitCount_le_of_lt hch hw_lt]
  set m := cur' - cur
  have hcard : bitCount m w = ((Finset.range m).filter (fun j => (2 * (cur + j) + 1).Prime)).card := by
    unfold bitCount
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [htb j (Finset.mem_range.mp hj)]
    by_cases hp : (2 * (cur + j) + 1).Prime <;> simp [hp]
  rw [hcard]
  have himg : oddPrimesIdx cur cur' =
      ((Finset.range m).filter (fun j => (2 * (cur + j) + 1).Prime)).image (fun j => cur + j) := by
    ext i
    simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨i - cur, ⟨by dsimp [m]; lia, by rwa [Nat.add_sub_of_le h1]⟩, Nat.add_sub_of_le h1⟩
    · rintro ⟨j, ⟨hj, hp⟩, rfl⟩
      exact ⟨⟨by lia, by dsimp [m] at hj; lia⟩, hp⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h => by lia)]

private lemma bitWeightedCount_eq_oddPrimesIdx_sum {cur cur' ch w : ℕ}
    (hcur : cur ≤ cur') (hch : cur' - cur ≤ ch)
    (hw_lt : w < 2 ^ (cur' - cur))
    (htb : ∀ j < cur' - cur, w.testBit j = decide (2 * (cur + j) + 1).Prime) :
    bitWeightedCount ch w = ∑ i ∈ oddPrimesIdx cur cur', (i - cur) := by
  rw [bitWeightedCount_le_of_lt hch hw_lt]
  set m := cur' - cur
  have hsum : bitWeightedCount m w =
      ∑ j ∈ (Finset.range m).filter (fun j => (2 * (cur + j) + 1).Prime), j := by
    unfold bitWeightedCount
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [htb j (Finset.mem_range.mp hj)]
    by_cases hp : (2 * (cur + j) + 1).Prime <;> simp [hp]
  rw [hsum]
  have himg : oddPrimesIdx cur cur' =
      ((Finset.range m).filter (fun j => (2 * (cur + j) + 1).Prime)).image (fun j => cur + j) := by
    ext i
    simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨i - cur, ⟨by dsimp [m]; lia, by rwa [Nat.add_sub_of_le h1]⟩, Nat.add_sub_of_le h1⟩
    · rintro ⟨j, ⟨hj, hp⟩, rfl⟩
      exact ⟨⟨by lia, by dsimp [m] at hj; lia⟩, hp⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h => by lia)]
  refine Finset.sum_congr rfl fun j _ => (Nat.add_sub_cancel_left cur j).symm

private lemma nat_div_add_one_ge_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have hlt : a < (a / b + 1) * b := by
    have hmod := Nat.div_add_mod a b
    have hrem := Nat.mod_lt a hb
    rw [mul_comm] at hmod
    nlinarith
  exact_mod_cast hlt.le

private lemma swarChunk_step_valid {cur cur' ch c sw : ℕ}
    (hcur_pos : 1 ≤ cur) (hch_pos : 1 ≤ ch) (_hcur : cur ≤ cur') (hch : cur' ≤ cur + ch)
    (hc : c = (oddPrimesIdx cur cur').card)
    (hsw : sw = ∑ i ∈ oddPrimesIdx cur cur', (i - cur)) :
    let baseVal := 2 * cur + 1
    let half := ch - 1
    let dLo := baseVal - 1
    let dMid := dLo + half
    let dMid2 := dMid * dMid
    let inv1 := PREC20 / dMid
    let inv2 := PREC20 / dMid2
    let rem3 := ceilDivNat (half * half * PREC20) (dMid2 * dLo)
    let endV := baseVal + 2 * half
    SwarAccValidIdx cur cur'
      ⟨c, c * inv1 + c * half * inv2, 2 * sw * (inv2 + 1),
       c * (inv1 + 1) + c * half * (inv2 + 1) + c * rem3, 2 * sw * inv2,
       c * (PREC20 / (endV * (endV - 1))), c * ceilDivNat PREC20 (baseVal * dLo)⟩ := by
  intro baseVal half dLo dMid dMid2 inv1 inv2 rem3 endV
  have hP := PREC20_pos_real
  have hdLo_eq : dLo = 2 * cur := rfl
  have hdLo_pos : 0 < dLo := by lia
  have hdMid_pos : 0 < dMid := by dsimp [dMid]; lia
  have hdMid2_pos : 0 < dMid2 := Nat.mul_pos hdMid_pos hdMid_pos
  have hdMidR : (0 : ℝ) < (dMid : ℝ) := Nat.cast_pos.mpr hdMid_pos
  have hdLoR : (0 : ℝ) < (dLo : ℝ) := Nat.cast_pos.mpr hdLo_pos
  have hdMid2R : (dMid2 : ℝ) = (dMid : ℝ) ^ 2 := by dsimp [dMid2]; push_cast; ring
  have hinv1_lo : (inv1 : ℝ) / (PREC20 : ℝ) ≤ 1 / (dMid : ℝ) := by
    calc (inv1 : ℝ) / (PREC20 : ℝ)
        ≤ ((PREC20 : ℝ) / (dMid : ℝ)) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_real_le_sieve PREC20 dMid hdMid_pos) hP.le
      _ = 1 / (dMid : ℝ) := by field_simp [hP.ne', hdMidR.ne']
  have hinv1_hi : 1 / (dMid : ℝ) ≤ ((inv1 + 1 : ℕ) : ℝ) / (PREC20 : ℝ) := by
    calc 1 / (dMid : ℝ)
        = ((PREC20 : ℝ) / (dMid : ℝ)) / (PREC20 : ℝ) := by field_simp [hP.ne', hdMidR.ne']
      _ ≤ ((inv1 + 1 : ℕ) : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_add_one_ge_real PREC20 dMid hdMid_pos) hP.le
  have hinv2_lo : (inv2 : ℝ) / (PREC20 : ℝ) ≤ 1 / (dMid : ℝ) ^ 2 := by
    calc (inv2 : ℝ) / (PREC20 : ℝ)
        ≤ ((PREC20 : ℝ) / (dMid2 : ℝ)) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_real_le_sieve PREC20 dMid2 hdMid2_pos) hP.le
      _ = 1 / (dMid : ℝ) ^ 2 := by rw [hdMid2R]; field_simp [hP.ne', hdMidR.ne']
  have hinv2_hi : 1 / (dMid : ℝ) ^ 2 ≤ ((inv2 + 1 : ℕ) : ℝ) / (PREC20 : ℝ) := by
    calc 1 / (dMid : ℝ) ^ 2
        = ((PREC20 : ℝ) / (dMid2 : ℝ)) / (PREC20 : ℝ) := by rw [hdMid2R]; field_simp [hP.ne', hdMidR.ne']
      _ ≤ ((inv2 + 1 : ℕ) : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_add_one_ge_real PREC20 dMid2 hdMid2_pos) hP.le
  have hrem3_hi : (half : ℝ) ^ 2 / ((dMid : ℝ) ^ 2 * (dLo : ℝ)) ≤ (rem3 : ℝ) / (PREC20 : ℝ) := by
    have hcd := le_ceilDivNat_real (half * half * PREC20) (dMid2 * dLo) (Nat.mul_pos hdMid2_pos hdLo_pos)
    calc (half : ℝ) ^ 2 / ((dMid : ℝ) ^ 2 * (dLo : ℝ))
        = (((half * half * PREC20 : ℕ) : ℝ) / ((dMid2 * dLo : ℕ) : ℝ)) / (PREC20 : ℝ) := by
            push_cast; rw [hdMid2R]; field_simp [hP.ne', hdMidR.ne', hdLoR.ne']
      _ ≤ (rem3 : ℝ) / (PREC20 : ℝ) := div_le_div_of_nonneg_right hcd hP.le
  have hcard_R : (c : ℝ) = ∑ _i ∈ oddPrimesIdx cur cur', (1 : ℝ) := by
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsw_R : (sw : ℝ) = ∑ i ∈ oddPrimesIdx cur cur', ((i - cur : ℕ) : ℝ) := by
    rw [hsw, Nat.cast_sum]
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · -- mLo_le
    have hsum_eq : ((((c * inv1 + c * half * inv2 : ℕ) : ℤ) - ((2 * sw * (inv2 + 1) : ℕ) : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) =
        ∑ i ∈ oddPrimesIdx cur cur',
          ((inv1 : ℝ) / (PREC20 : ℝ) + (half : ℝ) * ((inv2 : ℝ) / (PREC20 : ℝ)) -
            2 * ((i - cur : ℕ) : ℝ) * (((inv2 + 1 : ℕ) : ℝ) / (PREC20 : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, ← hc]
      have hpull : ∑ i ∈ oddPrimesIdx cur cur',
          2 * ((i - cur : ℕ) : ℝ) * (((inv2 + 1 : ℕ) : ℝ) / (PREC20 : ℝ)) =
          2 * (sw : ℝ) * (((inv2 + 1 : ℕ) : ℝ) / (PREC20 : ℝ)) := by
        rw [hsw_R, Finset.mul_sum, Finset.sum_mul]
      rw [hpull]; push_cast; ring
    rw [hsum_eq]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    have hi_nat : 0 < i := by lia
    have hi_pos : (0 : ℝ) < 2 * (i : ℝ) := by positivity
    set k : ℕ := i - cur
    have hk_le : k ≤ half := by dsimp [k, half]; lia
    set δ : ℝ := 2 * (k : ℝ) - (half : ℝ)
    have h2i_eq : 2 * (i : ℝ) = (dMid : ℝ) + δ := by
      have hi_eq : i = cur + k := (Nat.add_sub_of_le hi_mem.1).symm
      rw [hi_eq]; dsimp [δ, dMid]; rw [hdLo_eq]; push_cast; ring
    have hid : (1 : ℝ) / (2 * (i : ℝ)) =
        1 / (dMid : ℝ) - δ / (dMid : ℝ) ^ 2 + δ ^ 2 / ((dMid : ℝ) ^ 2 * (2 * (i : ℝ))) := by
      have hne1 : (dMid : ℝ) ≠ 0 := hdMidR.ne'
      have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi_nat.ne'
      field_simp [hne1, hi_ne]
      nlinarith only [h2i_eq]
    have hrem_nn : 0 ≤ δ ^ 2 / ((dMid : ℝ) ^ 2 * (2 * (i : ℝ))) := by positivity
    have h1 : (half : ℝ) * ((inv2 : ℝ) / (PREC20 : ℝ)) ≤ (half : ℝ) * (1 / (dMid : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hinv2_lo (Nat.cast_nonneg _)
    have h2 : 2 * (k : ℝ) * (1 / (dMid : ℝ) ^ 2) ≤ 2 * (k : ℝ) * (((inv2 + 1 : ℕ) : ℝ) / (PREC20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv2_hi (by positivity)
    have hlin : 1 / (dMid : ℝ) - δ / (dMid : ℝ) ^ 2 =
        1 / (dMid : ℝ) + (half : ℝ) * (1 / (dMid : ℝ) ^ 2) - 2 * (k : ℝ) * (1 / (dMid : ℝ) ^ 2) := by
      dsimp [δ]; ring
    linarith only [hid, hrem_nn, hinv1_lo, h1, h2, hlin]
  · -- mHi_ge
    have hsum_eq : ((((c * (inv1 + 1) + c * half * (inv2 + 1) + c * rem3 : ℕ) : ℤ) -
          ((2 * sw * inv2 : ℕ) : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) =
        ∑ i ∈ oddPrimesIdx cur cur',
          ((((inv1 + 1 : ℕ) : ℝ) / (PREC20 : ℝ) + (half : ℝ) * (((inv2 + 1 : ℕ) : ℝ) / (PREC20 : ℝ)) +
            (rem3 : ℝ) / (PREC20 : ℝ)) - 2 * ((i - cur : ℕ) : ℝ) * ((inv2 : ℝ) / (PREC20 : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, ← hc]
      have hpull : ∑ i ∈ oddPrimesIdx cur cur',
          2 * ((i - cur : ℕ) : ℝ) * ((inv2 : ℝ) / (PREC20 : ℝ)) =
          2 * (sw : ℝ) * ((inv2 : ℝ) / (PREC20 : ℝ)) := by
        rw [hsw_R, Finset.mul_sum, Finset.sum_mul]
      rw [hpull]; push_cast; ring
    rw [hsum_eq]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    have hi_nat : 0 < i := by lia
    have hi_pos : (0 : ℝ) < 2 * (i : ℝ) := by positivity
    set k : ℕ := i - cur
    have hk_le : k ≤ half := by dsimp [k, half]; lia
    set δ : ℝ := 2 * (k : ℝ) - (half : ℝ)
    have h2i_eq : 2 * (i : ℝ) = (dMid : ℝ) + δ := by
      have hi_eq : i = cur + k := (Nat.add_sub_of_le hi_mem.1).symm
      rw [hi_eq]; dsimp [δ, dMid]; rw [hdLo_eq]; push_cast; ring
    have hid : (1 : ℝ) / (2 * (i : ℝ)) =
        1 / (dMid : ℝ) - δ / (dMid : ℝ) ^ 2 + δ ^ 2 / ((dMid : ℝ) ^ 2 * (2 * (i : ℝ))) := by
      have hne1 : (dMid : ℝ) ≠ 0 := hdMidR.ne'
      have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi_nat.ne'
      field_simp [hne1, hi_ne]
      nlinarith only [h2i_eq]
    have hδ2 : δ ^ 2 ≤ (half : ℝ) ^ 2 := by
      have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkh : (k : ℝ) ≤ (half : ℝ) := by exact_mod_cast hk_le
      dsimp [δ]; nlinarith only [hkR, hkh]
    have h2i_ge : (dLo : ℝ) ≤ 2 * (i : ℝ) := by
      rw [hdLo_eq]; exact_mod_cast (show 2 * cur ≤ 2 * i by lia)
    have hrem_le : δ ^ 2 / ((dMid : ℝ) ^ 2 * (2 * (i : ℝ))) ≤ (rem3 : ℝ) / (PREC20 : ℝ) := by
      calc δ ^ 2 / ((dMid : ℝ) ^ 2 * (2 * (i : ℝ)))
          ≤ (half : ℝ) ^ 2 / ((dMid : ℝ) ^ 2 * (dLo : ℝ)) :=
            div_le_div₀ (by positivity) hδ2 (by positivity)
              (mul_le_mul_of_nonneg_left h2i_ge (sq_nonneg _))
        _ ≤ (rem3 : ℝ) / (PREC20 : ℝ) := hrem3_hi
    have h1 : (half : ℝ) * (1 / (dMid : ℝ) ^ 2) ≤ (half : ℝ) * (((inv2 + 1 : ℕ) : ℝ) / (PREC20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv2_hi (Nat.cast_nonneg _)
    have h2 : 2 * (k : ℝ) * ((inv2 : ℝ) / (PREC20 : ℝ)) ≤ 2 * (k : ℝ) * (1 / (dMid : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hinv2_lo (by positivity)
    have hlin : 1 / (dMid : ℝ) - δ / (dMid : ℝ) ^ 2 =
        1 / (dMid : ℝ) + (half : ℝ) * (1 / (dMid : ℝ) ^ 2) - 2 * (k : ℝ) * (1 / (dMid : ℝ) ^ 2) := by
      dsimp [δ]; ring
    linarith only [hid, hrem_le, hinv1_hi, h1, h2, hlin]
  · -- sqLo_le
    have hend_pos : 0 < endV * (endV - 1) := by dsimp [endV, baseVal]; lia
    have hsum_eq : ((c * (PREC20 / (endV * (endV - 1))) : ℕ) : ℝ) / (PREC20 : ℝ) =
        ∑ _i ∈ oddPrimesIdx cur cur', ((PREC20 / (endV * (endV - 1)) : ℕ) : ℝ) / (PREC20 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hc]; push_cast; ring
    rw [hsum_eq]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    have hi_nat : 0 < i := by lia
    have h1 : ((PREC20 / (endV * (endV - 1)) : ℕ) : ℝ) / (PREC20 : ℝ) ≤ 1 / ((endV * (endV - 1) : ℕ) : ℝ) := by
      calc _ ≤ ((PREC20 : ℝ) / ((endV * (endV - 1) : ℕ) : ℝ)) / (PREC20 : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_real_le_sieve PREC20 _ hend_pos) hP.le
        _ = 1 / ((endV * (endV - 1) : ℕ) : ℝ) := by field_simp [hP.ne', (Nat.cast_pos.mpr hend_pos).ne']
    have h2 : (2 * (i : ℝ) + 1) * (2 * (i : ℝ)) ≤ ((endV * (endV - 1) : ℕ) : ℝ) := by
      have ha : 2 * i + 1 ≤ endV := by dsimp [endV, baseVal, half]; lia
      have hb : 2 * i ≤ endV - 1 := by dsimp [endV, baseVal, half]; lia
      have hmul := Nat.mul_le_mul ha hb
      exact_mod_cast hmul
    exact h1.trans (one_div_le_one_div_of_le (by positivity) h2)
  · -- sqHi_ge
    have hbase_pos : 0 < baseVal * dLo := Nat.mul_pos (by dsimp [baseVal]; lia) hdLo_pos
    have hsum_eq : ((c * ceilDivNat PREC20 (baseVal * dLo) : ℕ) : ℝ) / (PREC20 : ℝ) =
        ∑ _i ∈ oddPrimesIdx cur cur', ((ceilDivNat PREC20 (baseVal * dLo) : ℕ) : ℝ) / (PREC20 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hc]; push_cast; ring
    rw [hsum_eq]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    have h1 : 1 / ((baseVal * dLo : ℕ) : ℝ) ≤ ((ceilDivNat PREC20 (baseVal * dLo) : ℕ) : ℝ) / (PREC20 : ℝ) := by
      calc 1 / ((baseVal * dLo : ℕ) : ℝ)
          = ((PREC20 : ℝ) / ((baseVal * dLo : ℕ) : ℝ)) / (PREC20 : ℝ) := by
              field_simp [hP.ne', (Nat.cast_pos.mpr hbase_pos).ne']
        _ ≤ _ := div_le_div_of_nonneg_right (le_ceilDivNat_real PREC20 _ hbase_pos) hP.le
    have h2 : ((baseVal * dLo : ℕ) : ℝ) ≤ (2 * (i : ℝ) + 1) * (2 * (i : ℝ)) := by
      have ha : baseVal ≤ 2 * i + 1 := by dsimp [baseVal]; lia
      have hb : dLo ≤ 2 * i := by lia
      have hmul := Nat.mul_le_mul ha hb
      exact_mod_cast hmul
    exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr hbase_pos) h2).trans h1

private lemma scanSwarInner_valid {L0 L1 ch : ℕ}
    (hL0_pos : 1 ≤ L0) (hch_pos : 1 ≤ ch) (hch_div : ch ≤ 64 ∨ 64 ∣ ch) :
    ∀ (n cur blk cnt mLoP mLoN mHiP mHiN sqLo sqHi : ℕ),
      L0 ≤ cur →
      blk < 2 ^ (L1 - cur) →
      (∀ j < min (ch * n) (L1 - cur), blk.testBit j = decide (2 * (cur + j) + 1).Prime) →
      SwarAccValidIdx L0 (min cur L1) ⟨cnt, mLoP, mLoN, mHiP, mHiN, sqLo, sqHi⟩ →
      SwarAccValidIdx L0 (min (cur + ch * n) L1)
        (scanSwarInner ch (ch - 1) ((1 <<< ch) - 1) (2 * cur + 1) n blk cnt mLoP mLoN mHiP mHiN sqLo sqHi)
  | 0, cur, _, _, _, _, _, _, _, _, _, _, _, hv => by simpa [scanSwarInner] using hv
  | n + 1, cur, blk, cnt, mLoP, mLoN, mHiP, mHiN, sqLo, sqHi, hL0, hblk_lt, htb, hv => by
    unfold scanSwarInner
    by_cases hblk0 : blk = 0
    · simp only [beq_iff_eq, hblk0, ↓reduceIte]
      by_cases hcur : L1 ≤ cur
      · rw [min_eq_right hcur] at hv; rw [min_eq_right (by lia)]; exact hv
      · rw [min_eq_left (by lia)] at hv
        have hskip := swarAccValidIdx_skip_zero (k := min (cur + ch * (n + 1)) L1 - cur) hL0 (fun j hj => by
          have hj' : j < min (ch * (n + 1)) (L1 - cur) := by lia
          have := htb j hj'
          rw [hblk0, Nat.zero_testBit] at this
          exact of_decide_eq_false this.symm) hv
        rwa [Nat.add_sub_of_le (by lia)] at hskip
    · simp only [beq_iff_eq, hblk0, ↓reduceIte]
      have hcur_lt : cur < L1 := by
        by_contra hge
        have : L1 - cur = 0 := by lia
        rw [this, pow_zero] at hblk_lt; lia
      rw [min_eq_left hcur_lt.le] at hv
      set cur' := min (cur + ch) L1
      have hcur'_le : cur ≤ cur' := by dsimp [cur']; lia
      set w := blk &&& ((1 <<< ch) - 1)
      have hw_lt_ch : w < 2 ^ ch := by
        dsimp [w]
        exact lt_of_le_of_lt Nat.and_le_right (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos ch) (by decide))
      have hw_lt_cur' : w < 2 ^ (cur' - cur) := by
        have h1 : w < 2 ^ (L1 - cur) := lt_of_le_of_lt Nat.and_le_left hblk_lt
        by_cases hle : cur + ch ≤ L1
        · have : cur' - cur = ch := by dsimp [cur']; lia
          rwa [this]
        · have : cur' - cur = L1 - cur := by dsimp [cur']; lia
          rwa [this]
      have hch_mul : ch + ch * n = ch * (n + 1) := by ring
      have hw_tb : ∀ j < cur' - cur, w.testBit j = decide (2 * (cur + j) + 1).Prime := by
        intro j hj
        dsimp [w]
        rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
          decide_eq_true (by dsimp [cur'] at hj; lia), Bool.and_true]
        exact htb j (by dsimp [cur'] at hj; lia)
      have hpop := popChunk_eq hch_div hw_lt_ch
      have hc_eq : (popChunk ch w).1 = (oddPrimesIdx cur cur').card := by
        rw [hpop]; exact bitCount_eq_oddPrimesIdx_card hcur'_le (by dsimp [cur']; lia) hw_lt_cur' hw_tb
      have hsw_eq : (popChunk ch w).2 = ∑ i ∈ oddPrimesIdx cur cur', (i - cur) := by
        rw [hpop]; exact bitWeightedCount_eq_oddPrimesIdx_sum hcur'_le (by dsimp [cur']; lia) hw_lt_cur' hw_tb
      have hblk_next : blk >>> ch < 2 ^ (L1 - (cur + ch)) := by
        simpa [show L1 - cur - ch = L1 - (cur + ch) by lia] using shiftRight_lt_two_pow (b := ch) hblk_lt
      have htb_next : ∀ j < min (ch * n) (L1 - (cur + ch)),
          (blk >>> ch).testBit j = decide (2 * ((cur + ch) + j) + 1).Prime := by
        intro j hj
        rw [Nat.testBit_shiftRight, htb (ch + j) (by lia)]
        congr 1; ring_nf
      by_cases hc0 : (popChunk ch w).1 = 0
      · simp only [hc0, ↓reduceIte]
        have hzero : ∀ j < cur' - cur, ¬ (2 * (cur + j) + 1).Prime := by
          intro j hj hpr
          have hmem : cur + j ∈ oddPrimesIdx cur cur' :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by lia, by lia⟩, hpr⟩
          have hpos : 0 < (oddPrimesIdx cur cur').card := Finset.card_pos.mpr ⟨cur + j, hmem⟩
          lia
        have hskip : SwarAccValidIdx L0 cur' ⟨cnt, mLoP, mLoN, mHiP, mHiN, sqLo, sqHi⟩ := by
          simpa [Nat.add_sub_of_le hcur'_le] using swarAccValidIdx_skip_zero hL0 hzero hv
        have hrec := scanSwarInner_valid hL0_pos hch_pos hch_div n (cur + ch) (blk >>> ch)
          cnt mLoP mLoN mHiP mHiN sqLo sqHi (by lia) hblk_next htb_next hskip
        simpa [show 2 * cur + 1 + 2 * ch = 2 * (cur + ch) + 1 by ring,
          show cur + ch + ch * n = cur + ch * (n + 1) by ring] using hrec
      · simp only [hc0, ↓reduceIte]
        have hstep := swarChunk_step_valid (hL0_pos.trans hL0) hch_pos hcur'_le (by dsimp [cur']; lia) hc_eq hsw_eq
        have hadd : SwarAccValidIdx L0 cur' _ :=
          addSwarAcc_validIdx hL0 hcur'_le hv hstep
        have hrec := scanSwarInner_valid hL0_pos hch_pos hch_div n (cur + ch) (blk >>> ch)
          _ _ _ _ _ _ _ (by lia) hblk_next htb_next hadd
        simpa [add_assoc, show 2 * cur + 1 + 2 * ch = 2 * (cur + ch) + 1 by ring,
          show cur + ch + ch * n = cur + ch * (n + 1) by ring] using hrec

private lemma scanSwarOuter_valid {L0 L1 ch innerN blkBits : ℕ}
    (hL0_pos : 1 ≤ L0) (hch_pos : 1 ≤ ch) (hch_div : ch ≤ 64 ∨ 64 ∣ ch)
    (hblk_eq : ch * innerN = blkBits) (hblk_pos : 1 ≤ blkBits) :
    ∀ (n cur pm : ℕ) (acc : SwarNatAcc),
      L0 ≤ cur →
      pm < 2 ^ (L1 - cur) →
      L1 ≤ cur + blkBits * n →
      (∀ j < L1 - cur, pm.testBit j = decide (2 * (cur + j) + 1).Prime) →
      SwarAccValidIdx L0 (min cur L1) acc →
      SwarAccValidIdx L0 L1
        (scanSwarOuter ch (ch - 1) ((1 <<< ch) - 1) innerN blkBits ((1 <<< blkBits) - 1) (2 * cur + 1) n pm acc)
  | 0, cur, _, acc, _, _, hL1cur, _, hv => by
    rw [min_eq_right (by lia)] at hv
    simpa [scanSwarOuter] using hv
  | n + 1, cur, pm, acc, hL0, hpm_lt, hL1cur, htb, hv => by
    unfold scanSwarOuter
    by_cases hpm0 : pm = 0
    · simp only [beq_iff_eq, hpm0, ↓reduceIte]
      by_cases hcur : L1 ≤ cur
      · rwa [min_eq_right hcur] at hv
      · rw [min_eq_left (by lia)] at hv
        have hzero : ∀ j < L1 - cur, ¬ (2 * (cur + j) + 1).Prime := by
          intro j hj
          have := htb j hj
          rw [hpm0, Nat.zero_testBit] at this
          exact of_decide_eq_false this.symm
        simpa [Nat.add_sub_of_le (by lia : cur ≤ L1)] using swarAccValidIdx_skip_zero hL0 hzero hv
    · simp only [beq_iff_eq, hpm0, ↓reduceIte]
      have hcur_lt : cur < L1 := by
        by_contra hge
        have : L1 - cur = 0 := by lia
        rw [this, pow_zero] at hpm_lt; lia
      rw [min_eq_left hcur_lt.le] at hv
      set cur' := min (cur + blkBits) L1
      have hcur'_le : cur ≤ cur' := by dsimp [cur']; lia
      set blk := pm &&& ((1 <<< blkBits) - 1)
      have hblk_lt : blk < 2 ^ (cur' - cur) := by
        have h1 : blk < 2 ^ (L1 - cur) := lt_of_le_of_lt Nat.and_le_left hpm_lt
        have h2 : blk < 2 ^ blkBits := by
          dsimp [blk]
          exact lt_of_le_of_lt Nat.and_le_right (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos blkBits) (by decide))
        by_cases hle : cur + blkBits ≤ L1
        · have : cur' - cur = blkBits := by dsimp [cur']; lia
          rwa [this]
        · have : cur' - cur = L1 - cur := by dsimp [cur']; lia
          rwa [this]
      have hblk_tb : ∀ j < cur' - cur, blk.testBit j = decide (2 * (cur + j) + 1).Prime := by
        intro j hj
        dsimp [blk]
        rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
          decide_eq_true (by dsimp [cur'] at hj; lia), Bool.and_true]
        exact htb j (by dsimp [cur'] at hj; lia)
      have hacc' : SwarAccValidIdx L0 cur'
          (if blk == 0 then acc else addSwarAcc acc (scanSwarInner ch (ch - 1) ((1 <<< ch) - 1) (2 * cur + 1) innerN blk 0 0 0 0 0 0 0)) := by
        by_cases hblk0 : blk = 0
        · simp only [beq_iff_eq, hblk0, ↓reduceIte]
          have hzero : ∀ j < cur' - cur, ¬ (2 * (cur + j) + 1).Prime := by
            intro j hj
            have h1 := hblk_tb j hj
            rw [hblk0, Nat.zero_testBit] at h1
            exact of_decide_eq_false h1.symm
          simpa [Nat.add_sub_of_le hcur'_le] using swarAccValidIdx_skip_zero hL0 hzero hv
        · simp only [beq_iff_eq, hblk0, ↓reduceIte]
          have hinit : SwarAccValidIdx cur (min cur cur') emptySwarAcc := by
            rw [min_eq_left hcur'_le]; exact emptySwarAcc_validIdx le_rfl
          have hinner := scanSwarInner_valid (L0 := cur) (L1 := cur') (hL0_pos.trans hL0) hch_pos hch_div
            innerN cur blk 0 0 0 0 0 0 0 le_rfl hblk_lt (fun j hj => hblk_tb j (by lia)) hinit
          have hmin_eq : min (cur + ch * innerN) cur' = cur' := by rw [hblk_eq]; dsimp [cur']; lia
          rw [hmin_eq] at hinner
          exact addSwarAcc_validIdx hL0 hcur'_le hv hinner
      have hpm_next : pm >>> blkBits < 2 ^ (L1 - (cur + blkBits)) := by
        simpa [show L1 - cur - blkBits = L1 - (cur + blkBits) by lia] using shiftRight_lt_two_pow (b := blkBits) hpm_lt
      have htb_next : ∀ j < L1 - (cur + blkBits),
          (pm >>> blkBits).testBit j = decide (2 * ((cur + blkBits) + j) + 1).Prime := by
        intro j hj
        rw [Nat.testBit_shiftRight, htb (blkBits + j) (by lia)]
        congr 1; ring_nf
      have hrec := scanSwarOuter_valid hL0_pos hch_pos hch_div hblk_eq hblk_pos n (cur + blkBits)
        (pm >>> blkBits) _ (by lia) hpm_next (by nlinarith) htb_next hacc'
      simpa [show 2 * cur + 1 + 2 * blkBits = 2 * (cur + blkBits) + 1 by ring] using hrec

private lemma evalSwarSeg_validIdx {ch L0 W : ℕ}
    (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512)
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + W) ≤ 13368 * 13368) :
    SwarAccValidIdx L0 (L0 + W) (evalSwarSeg ch L0 W) := by
  unfold evalSwarSeg
  have hspec := segPrimeMask_spec hL0 hhi
  rcases hch with rfl | rfl | rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte, BLOCK_MASK1024]
    have hnb : L0 + W ≤ L0 + 1024 * ((W + 1024 - 1) / 1024) := by
      have hmod := Nat.div_add_mod (W + 1024 - 1) 1024
      have hlt := Nat.mod_lt (W + 1024 - 1) (by decide : 0 < 1024); lia
    refine scanSwarOuter_valid (L0 := L0) (L1 := L0 + W) hL0 (by decide) (Or.inl (by decide))
      (by decide) (by decide) ((W + 1024 - 1) / 1024) L0 (segPrimeMask L0 W) emptySwarAcc
      le_rfl (by simpa [Nat.add_sub_cancel_left] using hspec.1) hnb (fun j hj => hspec.2 j (by lia)) ?_
    rw [min_eq_left (by lia)]; exact emptySwarAcc_validIdx le_rfl
  · simp only [show (64 == 16) = false by decide, Bool.false_eq_true, ↓reduceIte, BLOCK_MASK4096]
    have hnb : L0 + W ≤ L0 + 4096 * ((W + 4096 - 1) / 4096) := by
      have hmod := Nat.div_add_mod (W + 4096 - 1) 4096
      have hlt := Nat.mod_lt (W + 4096 - 1) (by decide : 0 < 4096); lia
    refine scanSwarOuter_valid (L0 := L0) (L1 := L0 + W) hL0 (by decide) (Or.inl (by decide))
      (by decide) (by decide) ((W + 4096 - 1) / 4096) L0 (segPrimeMask L0 W) emptySwarAcc
      le_rfl (by simpa [Nat.add_sub_cancel_left] using hspec.1) hnb (fun j hj => hspec.2 j (by lia)) ?_
    rw [min_eq_left (by lia)]; exact emptySwarAcc_validIdx le_rfl
  · simp only [show (256 == 16) = false by decide, Bool.false_eq_true, ↓reduceIte, BLOCK_MASK4096]
    have hnb : L0 + W ≤ L0 + 4096 * ((W + 4096 - 1) / 4096) := by
      have hmod := Nat.div_add_mod (W + 4096 - 1) 4096
      have hlt := Nat.mod_lt (W + 4096 - 1) (by decide : 0 < 4096); lia
    refine scanSwarOuter_valid (L0 := L0) (L1 := L0 + W) hL0 (by decide) (Or.inr (by decide))
      (by decide) (by decide) ((W + 4096 - 1) / 4096) L0 (segPrimeMask L0 W) emptySwarAcc
      le_rfl (by simpa [Nat.add_sub_cancel_left] using hspec.1) hnb (fun j hj => hspec.2 j (by lia)) ?_
    rw [min_eq_left (by lia)]; exact emptySwarAcc_validIdx le_rfl
  · simp only [show (512 == 16) = false by decide, Bool.false_eq_true, ↓reduceIte, BLOCK_MASK4096]
    have hnb : L0 + W ≤ L0 + 4096 * ((W + 4096 - 1) / 4096) := by
      have hmod := Nat.div_add_mod (W + 4096 - 1) 4096
      have hlt := Nat.mod_lt (W + 4096 - 1) (by decide : 0 < 4096); lia
    refine scanSwarOuter_valid (L0 := L0) (L1 := L0 + W) hL0 (by decide) (Or.inr (by decide))
      (by decide) (by decide) ((W + 4096 - 1) / 4096) L0 (segPrimeMask L0 W) emptySwarAcc
      le_rfl (by simpa [Nat.add_sub_cancel_left] using hspec.1) hnb (fun j hj => hspec.2 j (by lia)) ?_
    rw [min_eq_left (by lia)]; exact emptySwarAcc_validIdx le_rfl

private lemma runSwarSegs_validIdx {ch L0 L1 : ℕ}
    (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512)
    (hL0_pos : 1 ≤ L0) (hhi : 2 * L1 ≤ 13368 * 13368) :
    ∀ (fuel L : ℕ) (acc : SwarNatAcc),
      L0 ≤ L → L ≤ L1 → L1 ≤ L + fuel * segWForCh ch →
      SwarAccValidIdx L0 L acc →
      SwarAccValidIdx L0 L1 (runSwarSegs ch fuel L L1 acc)
  | 0, L, acc, _, hLL1, hfuel, hv => by
    have : L = L1 := by lia
    subst this; simpa [runSwarSegs] using hv
  | fuel + 1, L, acc, hL0L, hLL1, hfuel, hv => by
    unfold runSwarSegs
    by_cases hle : L1 ≤ L
    · have : L = L1 := by lia
      subst this; simpa [hle] using hv
    · simp only [hle, ↓reduceIte]
      set W := min (segWForCh ch) (L1 - L)
      have hseg := evalSwarSeg_validIdx (L0 := L) (W := W) hch (hL0_pos.trans hL0L) (by dsimp [W]; lia)
      have hadd := addSwarAcc_validIdx hL0L (by lia : L ≤ L + W) hv hseg
      have hfuel' : L1 ≤ L + W + fuel * segWForCh ch := by
        by_cases hm : segWForCh ch ≤ L1 - L
        · have hW : W = segWForCh ch := min_eq_left hm
          rw [hW]; rw [Nat.succ_mul] at hfuel; lia
        · have hW : W = L1 - L := min_eq_right (by lia)
          rw [hW]; lia
      exact runSwarSegs_validIdx hch hL0_pos hhi fuel (L + W) _ (by lia) (by dsimp [W]; lia) hfuel' hadd

/-! ### Alternating Taylor Enclosures for `exp(-t)` and `-log(1 - t)` & `finalizeSwarBin` -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) (h0 : 0 ≤ f 0) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hf u (interior_subset hu)).deriv]; exact hf' u (interior_subset hu))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma expNeg_taylor_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Real.exp (-t) ∧
      Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720 := by
  have hd_exp : ∀ x : ℝ, HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-x)) x := fun x => by
    have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    convert h using 1
    · ext u; rfl
    · ring
  have h1 : ∀ x ≥ 0, 0 ≤ Real.exp (-x) - (1 - x) :=
    nonneg_of_deriv_nonneg
      (f := fun x => Real.exp (-x) - (1 - x))
      (f' := fun x => 1 - Real.exp (-x))
      (fun x _ => by
        have := (hd_exp x).sub ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
        convert this using 1
        · ext u; simp
        · norm_num; ring)
      (fun x hx => by have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx); linarith)
      (by simp)
  have h2 : ∀ x ≥ 0, 0 ≤ (1 - x + x ^ 2 / 2) - Real.exp (-x) :=
    nonneg_of_deriv_nonneg
      (f := fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x))
      (f' := fun x => Real.exp (-x) - (1 - x))
      (fun x _ => by
        have := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub (hd_exp x)
        convert this using 1
        · ext u; simp
        · norm_num; ring)
      h1 (by simp)
  have h3 : ∀ x ≥ 0, 0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) :=
    nonneg_of_deriv_nonneg
      (f := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
      (f' := fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x))
      (fun x _ => by
        have := (hd_exp x).sub ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6))
        convert this using 1
        · ext u; simp
        · norm_num; ring)
      h2 (by simp)
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x) :=
    nonneg_of_deriv_nonneg
      (f := fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x))
      (f' := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
      (fun x _ => by
        have := (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (hd_exp x)
        convert this using 1
        · ext u; simp
        · norm_num; ring)
      h3 (by simp)
  have h5 : ∀ x ≥ 0, 0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) :=
    nonneg_of_deriv_nonneg
      (f := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120))
      (f' := fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x))
      (fun x _ => by
        have := (hd_exp x).sub ((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120))
        convert this using 1
        · ext u; simp
        · norm_num; ring)
      h4 (by simp)
  have h6 : ∀ x ≥ 0, 0 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) - Real.exp (-x) :=
    nonneg_of_deriv_nonneg
      (f := fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) - Real.exp (-x))
      (f' := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120))
      (fun x _ => by
        have := (((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120)).add
          ((hasDerivAt_pow 6 x).div_const 720)).sub (hd_exp x)
        convert this using 1
        · ext u; simp
        · norm_num; ring)
      h5 (by simp)
  exact ⟨by linarith only [h5 t ht], by linarith only [h6 t ht]⟩

private lemma expNegLo20_le (x : ℕ) :
    (expNegLo20 x : ℝ) / (PREC20 : ℝ) ≤ Real.exp (-((x : ℝ) / (PREC20 : ℝ))) := by
  have hP := PREC20_pos_real
  have hPn := PREC20_pos_nat
  set t : ℝ := (x : ℝ) / (PREC20 : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  set x2Lo := (x * x) / PREC20
  set x2Hi := ceilDivNat (x * x) PREC20
  set x3Hi := ceilDivNat (x2Hi * x) PREC20
  set x4Lo := (x2Lo * x2Lo) / PREC20
  set x5Hi := ceilDivNat (x3Hi * x2Hi) PREC20
  have hx2Lo : (x2Lo : ℝ) / (PREC20 : ℝ) ≤ t ^ 2 := by
    calc (x2Lo : ℝ) / (PREC20 : ℝ)
        ≤ (((x * x : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_real_le_sieve (x * x) PREC20 hPn) hP.le
      _ = t ^ 2 := by dsimp [t]; push_cast; ring
  have hx2Hi : t ^ 2 ≤ (x2Hi : ℝ) / (PREC20 : ℝ) := by
    calc t ^ 2
        = (((x * x : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by dsimp [t]; push_cast; ring
      _ ≤ (x2Hi : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat_real (x * x) PREC20 hPn) hP.le
  have hx3Hi : t ^ 3 ≤ (x3Hi : ℝ) / (PREC20 : ℝ) := by
    calc t ^ 3 = t ^ 2 * t := by ring
      _ ≤ ((x2Hi : ℝ) / (PREC20 : ℝ)) * ((x : ℝ) / (PREC20 : ℝ)) :=
          mul_le_mul_of_nonneg_right hx2Hi ht_nn
      _ = (((x2Hi * x : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
      _ ≤ (x3Hi : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat_real (x2Hi * x) PREC20 hPn) hP.le
  have hx4Lo : (x4Lo : ℝ) / (PREC20 : ℝ) ≤ t ^ 4 := by
    calc (x4Lo : ℝ) / (PREC20 : ℝ)
        ≤ (((x2Lo * x2Lo : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_real_le_sieve (x2Lo * x2Lo) PREC20 hPn) hP.le
      _ = ((x2Lo : ℝ) / (PREC20 : ℝ)) * ((x2Lo : ℝ) / (PREC20 : ℝ)) := by push_cast; ring
      _ ≤ t ^ 2 * t ^ 2 := mul_le_mul hx2Lo hx2Lo (by positivity) (sq_nonneg t)
      _ = t ^ 4 := by ring
  have hx5Hi : t ^ 5 ≤ (x5Hi : ℝ) / (PREC20 : ℝ) := by
    calc t ^ 5 = t ^ 3 * t ^ 2 := by ring
      _ ≤ ((x3Hi : ℝ) / (PREC20 : ℝ)) * ((x2Hi : ℝ) / (PREC20 : ℝ)) :=
          mul_le_mul hx3Hi hx2Hi (sq_nonneg t) (by positivity)
      _ = (((x3Hi * x2Hi : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
      _ ≤ (x5Hi : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat_real (x3Hi * x2Hi) PREC20 hPn) hP.le
  have hd2 : ((x2Lo / 2 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ t ^ 2 / 2 := by
    have h1 := nat_div_real_le_sieve x2Lo 2 (by decide)
    have h2 : ((x2Lo / 2 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ ((x2Lo : ℝ) / (PREC20 : ℝ)) / 2 := by
      calc ((x2Lo / 2 : ℕ) : ℝ) / (PREC20 : ℝ)
          ≤ ((x2Lo : ℝ) / 2) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
        _ = ((x2Lo : ℝ) / (PREC20 : ℝ)) / 2 := by ring
    linarith only [h2, hx2Lo]
  have hd3 : t ^ 3 / 6 ≤ ((ceilDivNat x3Hi 6 : ℕ) : ℝ) / (PREC20 : ℝ) := by
    have h1 := le_ceilDivNat_real x3Hi 6 (by decide)
    have h2 : ((x3Hi : ℝ) / (PREC20 : ℝ)) / 6 ≤ ((ceilDivNat x3Hi 6 : ℕ) : ℝ) / (PREC20 : ℝ) := by
      calc ((x3Hi : ℝ) / (PREC20 : ℝ)) / 6
          = ((x3Hi : ℝ) / 6) / (PREC20 : ℝ) := by ring
        _ ≤ ((ceilDivNat x3Hi 6 : ℕ) : ℝ) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
    linarith only [h2, hx3Hi]
  have hd4 : ((x4Lo / 24 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ t ^ 4 / 24 := by
    have h1 := nat_div_real_le_sieve x4Lo 24 (by decide)
    have h2 : ((x4Lo / 24 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ ((x4Lo : ℝ) / (PREC20 : ℝ)) / 24 := by
      calc ((x4Lo / 24 : ℕ) : ℝ) / (PREC20 : ℝ)
          ≤ ((x4Lo : ℝ) / 24) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
        _ = ((x4Lo : ℝ) / (PREC20 : ℝ)) / 24 := by ring
    linarith only [h2, hx4Lo]
  have hd5 : t ^ 5 / 120 ≤ ((ceilDivNat x5Hi 120 : ℕ) : ℝ) / (PREC20 : ℝ) := by
    have h1 := le_ceilDivNat_real x5Hi 120 (by decide)
    have h2 : ((x5Hi : ℝ) / (PREC20 : ℝ)) / 120 ≤ ((ceilDivNat x5Hi 120 : ℕ) : ℝ) / (PREC20 : ℝ) := by
      calc ((x5Hi : ℝ) / (PREC20 : ℝ)) / 120
          = ((x5Hi : ℝ) / 120) / (PREC20 : ℝ) := by ring
        _ ≤ ((ceilDivNat x5Hi 120 : ℕ) : ℝ) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
    linarith only [h2, hx5Hi]
  have hexp := (expNeg_taylor_bounds ht_nn).1
  unfold expNegLo20
  dsimp only
  have hcast : ((((PREC20 : ℤ) - (x : ℤ) + ((x2Lo / 2 : ℕ) : ℤ) - ((ceilDivNat x3Hi 6 : ℕ) : ℤ) +
        ((x4Lo / 24 : ℕ) : ℤ) - ((ceilDivNat x5Hi 120 : ℕ) : ℤ) : ℤ) : ℝ)) / (PREC20 : ℝ) =
      1 - t + ((x2Lo / 2 : ℕ) : ℝ) / (PREC20 : ℝ) - ((ceilDivNat x3Hi 6 : ℕ) : ℝ) / (PREC20 : ℝ) +
        ((x4Lo / 24 : ℕ) : ℝ) / (PREC20 : ℝ) - ((ceilDivNat x5Hi 120 : ℕ) : ℝ) / (PREC20 : ℝ) := by
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    dsimp [t]; field_simp [hP.ne']
  rw [show (x * x) / PREC20 = x2Lo from rfl, show ceilDivNat (x * x) PREC20 = x2Hi from rfl,
    show ceilDivNat (x2Hi * x) PREC20 = x3Hi from rfl, show (x2Lo * x2Lo) / PREC20 = x4Lo from rfl,
    show ceilDivNat (x3Hi * x2Hi) PREC20 = x5Hi from rfl, hcast]
  linarith only [hd2, hd3, hd4, hd5, hexp]

private lemma le_expNegHi20 (x : ℕ) :
    Real.exp (-((x : ℝ) / (PREC20 : ℝ))) ≤ (expNegHi20 x : ℝ) / (PREC20 : ℝ) := by
  have hP := PREC20_pos_real
  have hPn := PREC20_pos_nat
  set t : ℝ := (x : ℝ) / (PREC20 : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  set x2Lo := (x * x) / PREC20
  set x2Hi := ceilDivNat (x * x) PREC20
  set x3Lo := (x2Lo * x) / PREC20
  set x4Hi := ceilDivNat (x2Hi * x2Hi) PREC20
  set x5Lo := (x3Lo * x2Lo) / PREC20
  set x6Hi := ceilDivNat (x4Hi * x2Hi) PREC20
  have hx2Lo : (x2Lo : ℝ) / (PREC20 : ℝ) ≤ t ^ 2 := by
    calc (x2Lo : ℝ) / (PREC20 : ℝ)
        ≤ (((x * x : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_real_le_sieve (x * x) PREC20 hPn) hP.le
      _ = t ^ 2 := by dsimp [t]; push_cast; ring
  have hx2Hi : t ^ 2 ≤ (x2Hi : ℝ) / (PREC20 : ℝ) := by
    calc t ^ 2
        = (((x * x : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by dsimp [t]; push_cast; ring
      _ ≤ (x2Hi : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat_real (x * x) PREC20 hPn) hP.le
  have hx3Lo : (x3Lo : ℝ) / (PREC20 : ℝ) ≤ t ^ 3 := by
    calc (x3Lo : ℝ) / (PREC20 : ℝ)
        ≤ (((x2Lo * x : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_real_le_sieve (x2Lo * x) PREC20 hPn) hP.le
      _ = ((x2Lo : ℝ) / (PREC20 : ℝ)) * t := by dsimp [t]; push_cast; ring
      _ ≤ t ^ 2 * t := mul_le_mul_of_nonneg_right hx2Lo ht_nn
      _ = t ^ 3 := by ring
  have hx4Hi : t ^ 4 ≤ (x4Hi : ℝ) / (PREC20 : ℝ) := by
    calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
      _ ≤ ((x2Hi : ℝ) / (PREC20 : ℝ)) * ((x2Hi : ℝ) / (PREC20 : ℝ)) :=
          mul_le_mul hx2Hi hx2Hi (sq_nonneg t) (by positivity)
      _ = (((x2Hi * x2Hi : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
      _ ≤ (x4Hi : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat_real (x2Hi * x2Hi) PREC20 hPn) hP.le
  have hx5Lo : (x5Lo : ℝ) / (PREC20 : ℝ) ≤ t ^ 5 := by
    calc (x5Lo : ℝ) / (PREC20 : ℝ)
        ≤ (((x3Lo * x2Lo : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_real_le_sieve (x3Lo * x2Lo) PREC20 hPn) hP.le
      _ = ((x3Lo : ℝ) / (PREC20 : ℝ)) * ((x2Lo : ℝ) / (PREC20 : ℝ)) := by push_cast; ring
      _ ≤ t ^ 3 * t ^ 2 := mul_le_mul hx3Lo hx2Lo (by positivity) (by positivity)
      _ = t ^ 5 := by ring
  have hx6Hi : t ^ 6 ≤ (x6Hi : ℝ) / (PREC20 : ℝ) := by
    calc t ^ 6 = t ^ 4 * t ^ 2 := by ring
      _ ≤ ((x4Hi : ℝ) / (PREC20 : ℝ)) * ((x2Hi : ℝ) / (PREC20 : ℝ)) :=
          mul_le_mul hx4Hi hx2Hi (sq_nonneg t) (by positivity)
      _ = (((x4Hi * x2Hi : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
      _ ≤ (x6Hi : ℝ) / (PREC20 : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat_real (x4Hi * x2Hi) PREC20 hPn) hP.le
  have hd2 : t ^ 2 / 2 ≤ ((ceilDivNat x2Hi 2 : ℕ) : ℝ) / (PREC20 : ℝ) := by
    have h1 := le_ceilDivNat_real x2Hi 2 (by decide)
    have h2 : ((x2Hi : ℝ) / (PREC20 : ℝ)) / 2 ≤ ((ceilDivNat x2Hi 2 : ℕ) : ℝ) / (PREC20 : ℝ) := by
      calc ((x2Hi : ℝ) / (PREC20 : ℝ)) / 2 = ((x2Hi : ℝ) / 2) / (PREC20 : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h1 hP.le
    linarith only [h2, hx2Hi]
  have hd3 : ((x3Lo / 6 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ t ^ 3 / 6 := by
    have h1 := nat_div_real_le_sieve x3Lo 6 (by decide)
    have h2 : ((x3Lo / 6 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ ((x3Lo : ℝ) / (PREC20 : ℝ)) / 6 := by
      calc ((x3Lo / 6 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ ((x3Lo : ℝ) / 6) / (PREC20 : ℝ) :=
            div_le_div_of_nonneg_right h1 hP.le
        _ = _ := by ring
    linarith only [h2, hx3Lo]
  have hd4 : t ^ 4 / 24 ≤ ((ceilDivNat x4Hi 24 : ℕ) : ℝ) / (PREC20 : ℝ) := by
    have h1 := le_ceilDivNat_real x4Hi 24 (by decide)
    have h2 : ((x4Hi : ℝ) / (PREC20 : ℝ)) / 24 ≤ ((ceilDivNat x4Hi 24 : ℕ) : ℝ) / (PREC20 : ℝ) := by
      calc ((x4Hi : ℝ) / (PREC20 : ℝ)) / 24 = ((x4Hi : ℝ) / 24) / (PREC20 : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h1 hP.le
    linarith only [h2, hx4Hi]
  have hd5 : ((x5Lo / 120 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ t ^ 5 / 120 := by
    have h1 := nat_div_real_le_sieve x5Lo 120 (by decide)
    have h2 : ((x5Lo / 120 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ ((x5Lo : ℝ) / (PREC20 : ℝ)) / 120 := by
      calc ((x5Lo / 120 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ ((x5Lo : ℝ) / 120) / (PREC20 : ℝ) :=
            div_le_div_of_nonneg_right h1 hP.le
        _ = _ := by ring
    linarith only [h2, hx5Lo]
  have hd6 : t ^ 6 / 720 ≤ ((ceilDivNat x6Hi 720 : ℕ) : ℝ) / (PREC20 : ℝ) := by
    have h1 := le_ceilDivNat_real x6Hi 720 (by decide)
    have h2 : ((x6Hi : ℝ) / (PREC20 : ℝ)) / 720 ≤ ((ceilDivNat x6Hi 720 : ℕ) : ℝ) / (PREC20 : ℝ) := by
      calc ((x6Hi : ℝ) / (PREC20 : ℝ)) / 720 = ((x6Hi : ℝ) / 720) / (PREC20 : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h1 hP.le
    linarith only [h2, hx6Hi]
  have hexp := (expNeg_taylor_bounds ht_nn).2
  unfold expNegHi20
  dsimp only
  have hcast : ((((PREC20 : ℤ) - (x : ℤ) + ((ceilDivNat x2Hi 2 : ℕ) : ℤ) - ((x3Lo / 6 : ℕ) : ℤ) +
        ((ceilDivNat x4Hi 24 : ℕ) : ℤ) - ((x5Lo / 120 : ℕ) : ℤ) + ((ceilDivNat x6Hi 720 : ℕ) : ℤ) : ℤ) : ℝ)) /
        (PREC20 : ℝ) =
      1 - t + ((ceilDivNat x2Hi 2 : ℕ) : ℝ) / (PREC20 : ℝ) - ((x3Lo / 6 : ℕ) : ℝ) / (PREC20 : ℝ) +
        ((ceilDivNat x4Hi 24 : ℕ) : ℝ) / (PREC20 : ℝ) - ((x5Lo / 120 : ℕ) : ℝ) / (PREC20 : ℝ) +
        ((ceilDivNat x6Hi 720 : ℕ) : ℝ) / (PREC20 : ℝ) := by
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    dsimp [t]; field_simp [hP.ne']
  rw [show (x * x) / PREC20 = x2Lo from rfl, show ceilDivNat (x * x) PREC20 = x2Hi from rfl,
    show (x2Lo * x) / PREC20 = x3Lo from rfl, show ceilDivNat (x2Hi * x2Hi) PREC20 = x4Hi from rfl,
    show (x3Lo * x2Lo) / PREC20 = x5Lo from rfl, show ceilDivNat (x4Hi * x2Hi) PREC20 = x6Hi from rfl, hcast]
  linarith only [hd2, hd3, hd4, hd5, hd6, hexp]

private lemma neg_log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t + t ^ 2 / 2 ≤ -Real.log (1 - t) ∧ -Real.log (1 - t) ≤ t + t ^ 2 / (2 * (1 - t)) := by
  have hd_sub : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 1 - u) (-1) x := fun x => by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    convert h using 1
    · ext u; rfl
    · norm_num
  have hd_log : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt (fun u => -Real.log (1 - u)) (1 / (1 - x)) x := by
    intro x hx
    have h1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog := (Real.hasDerivAt_log h1).comp x (hd_sub x)
    have hneg := hlog.neg
    convert hneg using 1
    · ext u; rfl
    · field_simp [h1]
  have hlo : 0 ≤ -Real.log (1 - t) - (t + t ^ 2 / 2) := by
    let F : ℝ → ℝ := fun u => -Real.log (1 - u) - (u + u ^ 2 / 2)
    have hF : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt F (x ^ 2 / (1 - x)) x := by
      intro x hx
      have h1 : 1 - x ≠ 0 := by linarith [hx.2]
      have hd := (hd_log x hx).sub ((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2))
      convert hd using 1
      · ext u; simp [F]
      · norm_num; field_simp [h1]; ring
    have hmono : MonotoneOn F (Set.Ico 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun u hu => (hF u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hF u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' : u ∈ Set.Ico (0 : ℝ) 1 := interior_subset hu
          rw [(hF u hu').deriv]
          exact div_nonneg (sq_nonneg u) (by linarith [hu'.2]))
    have h0 : F 0 = 0 := by simp [F]
    simpa [F, h0] using hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  have hhi : 0 ≤ (t + t ^ 2 / (2 * (1 - t))) - (-Real.log (1 - t)) := by
    let G : ℝ → ℝ := fun u => u + u ^ 2 / (2 * (1 - u)) + Real.log (1 - u)
    have hG : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt G (x ^ 2 / (2 * (1 - x) ^ 2)) x := by
      intro x hx
      have h1 : 1 - x ≠ 0 := by linarith [hx.2]
      have hden : HasDerivAt (fun u : ℝ => 2 * (1 - u)) (-2) x := by
        simpa using (hd_sub x).const_mul 2
      have hq := (hasDerivAt_pow 2 x).div hden (mul_ne_zero two_ne_zero h1)
      have hlog := (Real.hasDerivAt_log h1).comp x (hd_sub x)
      have hd := ((hasDerivAt_id x).add hq).add hlog
      convert hd using 1
      · ext u; simp [G]
      · norm_num; field_simp [h1]; ring
    have hmono : MonotoneOn G (Set.Ico 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun u hu => (hG u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hG u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' : u ∈ Set.Ico (0 : ℝ) 1 := interior_subset hu
          rw [(hG u hu').deriv]
          exact div_nonneg (sq_nonneg u) (by positivity))
    have h0 : G 0 = 0 := by simp [G]
    have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
    dsimp [G] at hge h0; linarith only [hge, h0]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private lemma finalizeSwarBin_valid {A B : ℕ} {ma : SwarNatAcc}
    (hA : 3 ≤ A) (hv : SwarAccValidIdx ((A + 1) / 2) ((B + 1) / 2) ma) :
    ElemSummaryValid A B (finalizeSwarBin A ma) := by
  have himg := oddPrimesIoc_eq_image_idx (B := B) (by lia : 1 ≤ A)
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := fun _ _ h => by lia
  have hcast : ∀ i : ℕ, (((2 * i + 1 : ℕ) : ℝ) - 1) = 2 * (i : ℝ) := fun i => by push_cast; ring
  have hcast2 : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ℝ) = 2 * (i : ℝ) + 1 := fun i => by push_cast; ring
  have hcnt : ma.cnt = (oddPrimesIoc A B).card := by
    rw [himg, Finset.card_image_of_injective _ hinj]; exact hv.cnt_eq
  have hmLo : (((ma.mLoP : ℤ) - (ma.mLoN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) ≤
      ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast] using hv.mLo_le
  have hmHi : ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1) ≤
      (((ma.mHiP : ℤ) - (ma.mHiN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast] using hv.mHi_ge
  have hsqLo : (ma.sqLo : ℝ) / (PREC20 : ℝ) ≤
      ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast, hcast2] using hv.sqLo_le
  have hsqHi : ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      (ma.sqHi : ℝ) / (PREC20 : ℝ) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast, hcast2] using hv.sqHi_ge
  have hP := PREC20_pos_real
  -- Express survival product as `exp (- ∑ (-log (1 - 1/(p-1))))`
  have hprod_eq : ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1)) =
      Real.exp (-(∑ p ∈ oddPrimesIoc A B, -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)))) := by
    rw [Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show 4 ≤ p by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; lia)
    have hpos : 0 < 1 - (1 : ℝ) / ((p : ℝ) - 1) := by
      have : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    exact (Real.exp_log hpos).symm
  set mLo : ℤ := (ma.mLoP : ℤ) - (ma.mLoN : ℤ)
  set mHi : ℤ := (ma.mHiP : ℤ) - (ma.mHiN : ℤ)
  set pmin : ℕ := A + 1
  set xHi : ℕ := mHi.toNat + ceilDivNat (ma.sqHi * pmin) (2 * (pmin - 2))
  set xLo : ℕ := (mLo + ((ma.sqLo / 2 : ℕ) : ℤ)).toNat
  refine ⟨hcnt, hmLo, hmHi, hsqLo, hsqHi, ?_, ?_⟩
  · -- sLo_le
    change (expNegLo20 xHi : ℝ) / (PREC20 : ℝ) ≤ ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1))
    rw [hprod_eq]
    refine (expNegLo20_le xHi).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hm_nn : 0 ≤ ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1) :=
      Finset.sum_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2.2; lia)
        exact div_nonneg zero_le_one (by linarith)
    have hmHi_nn : 0 ≤ mHi := by
      have h1 : (0 : ℝ) ≤ (mHi : ℝ) / (PREC20 : ℝ) := hm_nn.trans hmHi
      have h2 : (0 : ℝ) ≤ (mHi : ℝ) := (div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith)
      exact_mod_cast h2
    have hterm_le : ∀ p ∈ oddPrimesIoc A B,
        -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
          (1 : ℝ) / ((p : ℝ) - 1) +
            ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp_ge : pmin ≤ p := by dsimp [pmin]; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; lia
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by dsimp [pmin] at hp_ge; lia)
      have ht0 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      have ht1 : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hlog := (neg_log_one_sub_bounds ht0 ht1).2
      have hq_eq : (1 / ((p : ℝ) - 1)) ^ 2 / (2 * (1 - 1 / ((p : ℝ) - 1))) =
          ((p : ℝ) / (2 * ((p : ℝ) - 2))) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
        have h3 : (p : ℝ) ≠ 0 := by linarith
        have h12 : (p : ℝ) - 1 - 1 = (p : ℝ) - 2 := by ring
        field_simp [h1, h2, h3]
        rw [h12, div_self h2]
      have hmono : (p : ℝ) / (2 * ((p : ℝ) - 2)) ≤ (pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ)) := by
        have hpmin_ge : (4 : ℝ) ≤ (pmin : ℝ) := by exact_mod_cast (show 4 ≤ pmin by dsimp [pmin]; lia)
        have hcast_pm : ((pmin - 2 : ℕ) : ℝ) = (pmin : ℝ) - 2 := by rw [Nat.cast_sub (by dsimp [pmin]; lia)]; norm_num
        rw [hcast_pm, div_le_div_iff₀ (by linarith) (by linarith)]
        have hp_geR : (pmin : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
        nlinarith only [hp_geR]
      rw [hq_eq] at hlog
      have hfac_nn : 0 ≤ (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      exact hlog.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmono hfac_nn))
    have hsum_le : ∑ p ∈ oddPrimesIoc A B, -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
        (mHi : ℝ) / (PREC20 : ℝ) +
          ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) * ((ma.sqHi : ℝ) / (PREC20 : ℝ)) := by
      calc ∑ p ∈ oddPrimesIoc A B, -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1))
          ≤ ∑ p ∈ oddPrimesIoc A B, ((1 : ℝ) / ((p : ℝ) - 1) +
              ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1)) +
            ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) *
              ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := add_le_add hmHi (mul_le_mul_of_nonneg_left hsqHi (by positivity))
    have hcd := le_ceilDivNat_real (ma.sqHi * pmin) (2 * (pmin - 2)) (by dsimp [pmin]; lia)
    have hsq_term : ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) * ((ma.sqHi : ℝ) / (PREC20 : ℝ)) ≤
        ((ceilDivNat (ma.sqHi * pmin) (2 * (pmin - 2)) : ℕ) : ℝ) / (PREC20 : ℝ) := by
      calc _ = (((ma.sqHi * pmin : ℕ) : ℝ) / ((2 * (pmin - 2) : ℕ) : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcd hP.le
    have hxHi_R : (xHi : ℝ) / (PREC20 : ℝ) =
        (mHi : ℝ) / (PREC20 : ℝ) +
          ((ceilDivNat (ma.sqHi * pmin) (2 * (pmin - 2)) : ℕ) : ℝ) / (PREC20 : ℝ) := by
      dsimp [xHi]; push_cast
      rw [show (mHi.toNat : ℝ) = (mHi : ℝ) by exact_mod_cast Int.toNat_of_nonneg hmHi_nn, add_div]
    linarith only [hsum_le, hsq_term, hxHi_R]
  · -- sHi_ge
    change ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ (expNegHi20 xLo : ℝ) / (PREC20 : ℝ)
    by_cases hx0 : 0 ≤ mLo + ((ma.sqLo / 2 : ℕ) : ℤ)
    · rw [hprod_eq]
      refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans (le_expNegHi20 xLo)
      have hterm_ge : ∀ p ∈ oddPrimesIoc A B,
          (1 : ℝ) / ((p : ℝ) - 1) + (1 / 2 : ℝ) * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
            -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
        intro p hp
        have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show 4 ≤ p by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; lia)
        have ht0 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have ht1 : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hlog := (neg_log_one_sub_bounds ht0 ht1).1
        have hsq_cmp : (1 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (1 / ((p : ℝ) - 1)) ^ 2 / 2 := by
          have : (1 / ((p : ℝ) - 1)) ^ 2 / 2 = (1 / 2 : ℝ) * (1 / (((p : ℝ) - 1) * ((p : ℝ) - 1))) := by
            field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
          rw [this]
          refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) ?_) (by norm_num)
          nlinarith only [hp4]
        linarith only [hlog, hsq_cmp]
      have hdiv2 : ((ma.sqLo / 2 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ (1 / 2 : ℝ) * ((ma.sqLo : ℝ) / (PREC20 : ℝ)) := by
        have h1 := nat_div_real_le_sieve ma.sqLo 2 (by decide)
        calc ((ma.sqLo / 2 : ℕ) : ℝ) / (PREC20 : ℝ)
            ≤ ((ma.sqLo : ℝ) / 2) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
          _ = (1 / 2 : ℝ) * ((ma.sqLo : ℝ) / (PREC20 : ℝ)) := by ring
      have hxLo_R : (xLo : ℝ) / (PREC20 : ℝ) =
          (mLo : ℝ) / (PREC20 : ℝ) + ((ma.sqLo / 2 : ℕ) : ℝ) / (PREC20 : ℝ) := by
        dsimp [xLo]
        have hdivZ : ((ma.sqLo : ℤ) / 2) = ((ma.sqLo / 2 : ℕ) : ℤ) := by
          have hm : (2 : ℤ) * ((ma.sqLo / 2 : ℕ) : ℤ) + ((ma.sqLo % 2 : ℕ) : ℤ) = (ma.sqLo : ℤ) := by
            exact_mod_cast Nat.div_add_mod ma.sqLo 2
          have hr := Nat.mod_lt ma.sqLo (by decide : 0 < 2)
          lia
        have hZ : (((mLo + ((ma.sqLo / 2 : ℕ) : ℤ)).toNat : ℕ) : ℤ) = mLo + ((ma.sqLo / 2 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg hx0
        have h1 : (((mLo + ((ma.sqLo / 2 : ℕ) : ℤ)).toNat : ℕ) : ℝ) =
            (mLo : ℝ) + ((ma.sqLo / 2 : ℕ) : ℝ) := by
          have hR : ((((mLo + ((ma.sqLo / 2 : ℕ) : ℤ)).toNat : ℕ) : ℤ) : ℝ) =
              ((mLo + ((ma.sqLo / 2 : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
          simp only [Int.cast_natCast, Int.cast_add] at hR
          exact hR
        rw [hdivZ, h1, add_div]
      calc (xLo : ℝ) / (PREC20 : ℝ)
          ≤ (∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1)) +
              (1 / 2 : ℝ) * ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            linarith only [hxLo_R, hmLo, hsqLo, hdiv2]
        _ = ∑ p ∈ oddPrimesIoc A B, ((1 : ℝ) / ((p : ℝ) - 1) +
              (1 / 2 : ℝ) * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ ∑ p ∈ oddPrimesIoc A B, -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
            Finset.sum_le_sum hterm_ge
    · have hxLo0 : xLo = 0 := by
        dsimp [xLo]; exact Int.toNat_of_nonpos (by lia)
      rw [hxLo0]
      have hexp0 : (expNegHi20 0 : ℝ) / (PREC20 : ℝ) = 1 := by
        have h0 : expNegHi20 0 = (PREC20 : ℤ) := by decide +kernel
        rw [h0]; push_cast; exact div_self hP.ne'
      rw [hexp0, hprod_eq, Real.exp_le_one_iff, neg_nonpos]
      refine Finset.sum_nonneg fun p hp => ?_
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 4 ≤ p by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; lia)
      have hpos : 0 < 1 - (1 : ℝ) / ((p : ℝ) - 1) := by
        have : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hle1 : 1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        linarith
      exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)

/-! ## Section 6: `eps16` Floor Certification, `certElemBin_valid`, & All 6 `u ≤ 19` Grids -/

private lemma eps16_step_mono {j : ℕ} (hj : j < 304) : eps16 j ≤ eps16 (j + 1) := by
  have h := List.all_eq_true.mp eps16_mono_0_304 j (List.mem_range.mpr hj)
  exact Nat.ble_eq.mp h

private lemma eps16_mono_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 304) : eps16 a ≤ eps16 b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih => exact (ih (by lia)).trans (eps16_step_mono (by lia))

private lemma chForBin_cases (j : ℕ) :
    chForBin j = 16 ∨ chForBin j = 64 ∨ chForBin j = 256 ∨ chForBin j = 512 := by
  unfold chForBin
  split_ifs <;> simp

private lemma segWForCh_pos {ch : ℕ} (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512) :
    0 < segWForCh ch := by
  rcases hch with rfl | rfl | rfl | rfl <;> decide

/-- Master soundness of `certElemBin j` for every `1 ≤ j ≤ 304`. -/
theorem certElemBin_valid {j : ℕ} (hj1 : 1 ≤ j) (hj304 : j ≤ 304) :
    ElemSummaryValid (eps16 (j - 1)) (eps16 j) (certElemBin j) := by
  have hA1 : 1 ≤ eps16 (j - 1) := by
    rw [← eps16_0_eq]; exact eps16_mono_le (Nat.zero_le _) (by lia)
  have hAB : eps16 (j - 1) ≤ eps16 j := by
    simpa [Nat.sub_add_cancel hj1] using eps16_step_mono (j := j - 1) (by lia)
  have hB_le : eps16 j ≤ 178482300 := by
    rw [← eps16_304_eq]; exact eps16_mono_le hj304 le_rfl
  unfold certElemBin
  dsimp only
  set A := eps16 (j - 1)
  set B := eps16 j
  set L0 := (A + 1) / 2
  set L1 := (B + 1) / 2
  have hL0_pos : 1 ≤ L0 := by dsimp [L0]; lia
  have hL0L1 : L0 ≤ L1 := by dsimp [L0, L1]; lia
  have hL1_hi : 2 * L1 ≤ 13368 * 13368 := by dsimp [L1]; lia
  by_cases hle : L1 ≤ L0
  · simp only [hle, ↓reduceIte]
    exact elemSummaryValid_of_idx hA1 (emptySummary_validIdx hle)
  · simp only [hle, ↓reduceIte]
    by_cases hj224 : j ≤ 224
    · simp only [hj224, ↓reduceIte]
      have hfuel : L1 ≤ L0 + ((L1 - L0) / SEG_W_EXACT + 2) * SEG_W_EXACT := by
        have hmod := Nat.div_add_mod (L1 - L0) SEG_W_EXACT
        have hlt := Nat.mod_lt (L1 - L0) (by decide : 0 < SEG_W_EXACT)
        rw [Nat.add_mul, mul_comm] at *; lia
      exact elemSummaryValid_of_idx hA1
        (runExactSegs_validIdx hL0_pos hL1_hi _ L0 emptySummary le_rfl hL0L1 hfuel (emptySummary_validIdx le_rfl))
    · simp only [hj224, ↓reduceIte]
      have hA_ge3 : 3 ≤ A := by
        have h224 : eps16 224 ≤ A := eps16_mono_le (by lia) (by lia)
        rw [eps16_224_eq] at h224; lia
      have hch := chForBin_cases j
      have hsw_pos := segWForCh_pos hch
      have hfuel : L1 ≤ L0 + ((L1 - L0) / segWForCh (chForBin j) + 2) * segWForCh (chForBin j) := by
        have hmod := Nat.div_add_mod (L1 - L0) (segWForCh (chForBin j))
        have hlt := Nat.mod_lt (L1 - L0) hsw_pos
        rw [Nat.add_mul, mul_comm (segWForCh (chForBin j))] at *; lia
      exact finalizeSwarBin_valid hA_ge3
        (runSwarSegs_validIdx hch hL0_pos hL1_hi _ L0 emptySwarAcc le_rfl hL0L1 hfuel (emptySwarAcc_validIdx le_rfl))

/-! ### Self-Contained 15-Term Taylor Bound for `exp (1/16)` & `eps16_eq_floor_exp` -/

private lemma sum_pow_div_fact_le_exp_sieve {x : ℝ} (hx : 0 ≤ x) :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x
  | 0 => by simp [(Real.exp_pos x).le]
  | N + 1 => by
    have ih : ∀ t ≥ 0, ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ) ≤ Real.exp t :=
      fun t ht => sum_pow_div_fact_le_exp_sieve ht N
    let F : ℝ → ℝ := fun t => Real.exp t - ∑ k ∈ Finset.range (N + 1), t ^ k / (Nat.factorial k : ℝ)
    have hF : ∀ t ≥ 0, HasDerivAt F (Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
      intro t _
      have hsum : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
        have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
            (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) / (Nat.factorial k : ℝ)) t := by
          exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).div_const (Nat.factorial k : ℝ)
        convert h1 using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk]
      exact (Real.hasDerivAt_exp t).sub hsum
    have h0 : 0 ≤ F 0 := by
      dsimp [F]
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp [Nat.factorial]
    have hge := nonneg_of_deriv_nonneg hF (fun t ht => sub_nonneg.mpr (ih t ht)) h0 x hx
    dsimp [F] at hge; linarith only [hge]

private lemma exp_le_sum_pow_div_fact_add_sieve {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    Real.exp x ≤ (∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ)) +
      3 * x ^ N / (Nat.factorial N : ℝ) := by
  induction N generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, zero_add]
    exact (Real.exp_le_exp.mpr hx1).trans (by linarith [Real.exp_one_lt_d9])
  | succ N ih =>
    let G : ℝ → ℝ := fun t =>
      (∑ k ∈ Finset.range (N + 1), t ^ k / (Nat.factorial k : ℝ)) +
        3 * t ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) - Real.exp t
    have hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G
        ((∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) +
          3 * t ^ N / (Nat.factorial N : ℝ) - Real.exp t) t := by
      intro t _
      have hsum : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
        have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
            (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) / (Nat.factorial k : ℝ)) t :=
          HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).div_const (Nat.factorial k : ℝ)
        convert h1 using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk]
      have hrem : HasDerivAt (fun u : ℝ => 3 * u ^ (N + 1) / (Nat.factorial (N + 1) : ℝ))
          (3 * t ^ N / (Nat.factorial N : ℝ)) t := by
        have h1 := ((hasDerivAt_pow (N + 1) t).const_mul 3).div_const (Nat.factorial (N + 1) : ℝ)
        convert h1 using 1
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        field_simp [hk]
      exact (hsum.add hrem).sub (Real.hasDerivAt_exp t)
    have hmono : MonotoneOn G (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hG t ht').deriv]
          exact sub_nonneg.mpr (ih ht'.1 ht'.2))
    have h0 : G 0 = 0 := by
      dsimp [G]
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp [Nat.factorial]
    have hge := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
    dsimp [G] at hge h0; linarith only [hge, h0]

private lemma exp_sixteenth_bounds :
    (E16_LO : ℝ) / (PREC20 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧
      Real.exp (1 / 16 : ℝ) ≤ (E16_HI : ℝ) / (PREC20 : ℝ) := by
  have hlo := sum_pow_div_fact_le_exp_sieve (x := (1 / 16 : ℝ)) (by norm_num) 15
  have hhi := exp_le_sum_pow_div_fact_add_sieve (x := (1 / 16 : ℝ)) (by norm_num) (by norm_num) 15
  have hlo_num : (E16_LO : ℝ) / (PREC20 : ℝ) ≤
      ∑ k ∈ Finset.range 15, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    unfold E16_LO PREC20; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hhi_num : (∑ k ∈ Finset.range 15, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
      3 * (1 / 16 : ℝ) ^ 15 / (Nat.factorial 15 : ℝ) ≤
      (E16_HI : ℝ) / (PREC20 : ℝ) := by
    unfold E16_HI PREC20; norm_num [Finset.sum_range_succ, Nat.factorial]
  exact ⟨hlo_num.trans hlo, hhi.trans hhi_num⟩

private lemma checkEps16Loop_valid :
    ∀ (steps j lo hi : ℕ),
      (lo : ℝ) / (PREC20 : ℝ) ≤ Real.exp ((j : ℝ) / 16) →
      Real.exp ((j : ℝ) / 16) ≤ (hi : ℝ) / (PREC20 : ℝ) →
      checkEps16Loop steps j lo hi = true →
      ∀ k, j ≤ k → k ≤ j + steps → eps16 k = Nat.floor (Real.exp ((k : ℝ) / 16))
  | 0, j, lo, hi, hlo, hhi, hchk, k, hjk, hkj => by
    have rflk : k = j := by lia
    subst rflk
    unfold checkEps16Loop at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    have hP := PREC20_pos_real
    have h1 : (eps16 k : ℝ) ≤ (lo : ℝ) / (PREC20 : ℝ) := by
      rw [le_div_iff₀ hP]; exact_mod_cast hchk.1
    have h2 : (hi : ℝ) / (PREC20 : ℝ) < ((eps16 k + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hP]; exact_mod_cast hchk.2
    exact (Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨h1.trans hlo, lt_of_le_of_lt hhi (by push_cast at h2 ⊢; exact h2)⟩ |>.symm
  | steps + 1, j, lo, hi, hlo, hhi, hchk, k, hjk, hkj => by
    unfold checkEps16Loop at hchk
    dsimp only at hchk
    split_ifs at hchk with hok
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
      have hP := PREC20_pos_real
      have hPn := PREC20_pos_nat
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · have h1 : (eps16 j : ℝ) ≤ (lo : ℝ) / (PREC20 : ℝ) := by
          rw [le_div_iff₀ hP]; exact_mod_cast hok.1
        have h2 : (hi : ℝ) / (PREC20 : ℝ) < ((eps16 j + 1 : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hP]; exact_mod_cast hok.2
        exact (Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨h1.trans hlo, lt_of_le_of_lt hhi (by push_cast at h2 ⊢; exact h2)⟩ |>.symm
      · have hexp16 := exp_sixteenth_bounds
        have hsplit : Real.exp (((j + 1 : ℕ) : ℝ) / 16) = Real.exp ((j : ℝ) / 16) * Real.exp (1 / 16 : ℝ) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have hlo' : (((lo * E16_LO) / PREC20 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ Real.exp (((j + 1 : ℕ) : ℝ) / 16) := by
          rw [hsplit]
          calc (((lo * E16_LO) / PREC20 : ℕ) : ℝ) / (PREC20 : ℝ)
              ≤ (((lo * E16_LO : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_real_le_sieve (lo * E16_LO) PREC20 hPn) hP.le
            _ = ((lo : ℝ) / (PREC20 : ℝ)) * ((E16_LO : ℝ) / (PREC20 : ℝ)) := by push_cast; ring
            _ ≤ Real.exp ((j : ℝ) / 16) * Real.exp (1 / 16 : ℝ) :=
                mul_le_mul hlo hexp16.1 (by positivity) (Real.exp_pos _).le
        have hhi' : Real.exp (((j + 1 : ℕ) : ℝ) / 16) ≤ ((ceilDivNat (hi * E16_HI) PREC20 : ℕ) : ℝ) / (PREC20 : ℝ) := by
          rw [hsplit]
          calc Real.exp ((j : ℝ) / 16) * Real.exp (1 / 16 : ℝ)
              ≤ ((hi : ℝ) / (PREC20 : ℝ)) * ((E16_HI : ℝ) / (PREC20 : ℝ)) :=
                mul_le_mul hhi hexp16.2 (Real.exp_pos _).le (by positivity)
            _ = (((hi * E16_HI : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
            _ ≤ _ := div_le_div_of_nonneg_right (le_ceilDivNat_real (hi * E16_HI) PREC20 hPn) hP.le
        exact checkEps16Loop_valid steps (j + 1) _ _ hlo' hhi' hchk k (by lia) (by lia)

/-- Exact exponential floor certification: `eps16 j = Nat.floor (exp (j / 16))` for all `j ≤ 304`. -/
theorem eps16_eq_floor_exp {j : ℕ} (hj : j ≤ 304) :
    eps16 j = Nat.floor (Real.exp ((j : ℝ) / 16)) := by
  have hP := PREC20_pos_real
  exact checkEps16Loop_valid 304 0 PREC20 PREC20
    (by simp [div_self hP.ne']) (by simp [div_self hP.ne']) check_eps16_0_304 j (Nat.zero_le _) (by lia)

private lemma primeBinValid_of_checkElemBox {stepInv j A B : ℕ} {s : ElemSummary} {box : PrimeBinData}
    (hA : Nat.floor (Real.exp (binLo stepInv j)) = A)
    (hB : Nat.floor (Real.exp (binHi stepInv j)) = B)
    (hv : ElemSummaryValid A B s)
    (hchk : checkElemBox s box = true) :
    PrimeBinValid stepInv j box := by
  unfold checkElemBox at hchk
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hokCnt, hokMass⟩, hokSq⟩, hokS0⟩, hokSLoNN⟩, hokSLo⟩, hokSHi⟩
  have hbin_eq : oddPrimesInBin (binLo stepInv j) (binHi stepInv j) = oddPrimesIoc A B := by
    unfold oddPrimesInBin; rw [hA, hB]
  have hP_eq : (PREC20 : ℝ) = (SCALE : ℝ) * (EXTRA10 : ℝ) := by
    have := PREC20_eq_scale_extra10
    exact_mod_cast this
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := SCALE_real_pos
  have hcnt0 : 0 ≤ box.countSci.mant := by
    by_cases hb0 : 0 ≤ box.countSci.mant
    · exact hb0
    · simp only [hb0, ↓reduceIte] at hokCnt
      exact absurd hokCnt Bool.false_ne_true
  refine ⟨?_, ?_, ?_, hokS0, ?_⟩
  · -- countSci
    refine ⟨hcnt0, ?_⟩
    unfold oddPrimeBinCount SciHi.val
    rw [hbin_eq, ← hv.cnt_eq]
    simp only [hcnt0, ↓reduceIte] at hokCnt
    have h10_pos : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hmant_eq : (box.countSci.mant.toNat : ℝ) = (box.countSci.mant : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hcnt0
    split_ifs at hokCnt with he0
    · rw [Nat.ble_eq] at hokCnt
      have hR : (s.cnt : ℝ) ≤ (box.countSci.mant.toNat : ℝ) * (10 : ℝ) ^ box.countSci.exp10.toNat := by
        exact_mod_cast hokCnt
      rw [hmant_eq, ← zpow_natCast, Int.toNat_of_nonneg he0] at hR
      exact hR
    · rw [Nat.ble_eq] at hokCnt
      have hR : (s.cnt : ℝ) * (10 : ℝ) ^ (-box.countSci.exp10).toNat ≤ (box.countSci.mant.toNat : ℝ) := by
        exact_mod_cast hokCnt
      have hneg : 0 ≤ -box.countSci.exp10 := by lia
      rw [hmant_eq, ← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg] at hR
      have hpos : (0 : ℝ) < (10 : ℝ) ^ box.countSci.exp10 := zpow_pos h10_pos _
      calc (s.cnt : ℝ) = ((s.cnt : ℝ) * ((10 : ℝ) ^ box.countSci.exp10)⁻¹) * (10 : ℝ) ^ box.countSci.exp10 := by
            field_simp [hpos.ne']
        _ ≤ (box.countSci.mant : ℝ) * (10 : ℝ) ^ box.countSci.exp10 :=
            mul_le_mul_of_nonneg_right hR hpos.le
  · -- massHi
    unfold oddPrimeBinMass; rw [hbin_eq]
    have hcd := le_ceilDiv_real s.mHi EXTRA10_pos_int
    have h1 : (s.mHi : ℝ) / (PREC20 : ℝ) ≤ ((ceilDiv s.mHi (EXTRA10 : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hP_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right hcd hS_pos.le
    exact (hv.mHi_ge.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hokMass) hS_pos.le)
  · -- squareMassHi
    unfold oddPrimeBinSquareMass; rw [hbin_eq]
    have hcd := le_ceilDiv_real s.sqHi EXTRA10_pos_int
    have h1 : (s.sqHi : ℝ) / (PREC20 : ℝ) ≤ ((ceilDiv s.sqHi (EXTRA10 : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hP_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right hcd hS_pos.le
    exact (hv.sqHi_ge.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hokSq) hS_pos.le)
  · -- survivalLo & survivalHi
    unfold GridI.Mem oddPrimeBinSurvival; rw [hbin_eq]
    constructor
    · have hed := ediv_real_le s.sLo EXTRA10_pos_int
      have h1 : ((s.sLo / (EXTRA10 : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) ≤ (s.sLo : ℝ) / (PREC20 : ℝ) := by
        rw [hP_eq, div_mul_eq_div_div, div_right_comm]
        exact div_le_div_of_nonneg_right hed hS_pos.le
      exact ((div_le_div_of_nonneg_right (by exact_mod_cast hokSLo) hS_pos.le).trans h1).trans hv.sLo_le
    · have hcd := le_ceilDiv_real s.sHi EXTRA10_pos_int
      have h1 : (s.sHi : ℝ) / (PREC20 : ℝ) ≤ ((ceilDiv s.sHi (EXTRA10 : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [hP_eq, div_mul_eq_div_div, div_right_comm]
        exact div_le_div_of_nonneg_right hcd hS_pos.le
      exact (hv.sHi_ge.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hokSHi) hS_pos.le)

private lemma takeMerge_valid :
    ∀ (k eStart cur : ℕ) (xs : List ElemSummary) (acc s : ElemSummary) (rest : List ElemSummary),
      eStart ≤ cur →
      cur + k ≤ 304 →
      (∀ t < xs.length, xs[t]? = some (certElemBin (cur + 1 + t))) →
      (∀ x ∈ xs, 0 ≤ x.sLo) →
      ElemSummaryValid (eps16 eStart) (eps16 cur) acc →
      0 ≤ acc.sLo →
      takeMerge k xs acc = some (s, rest) →
      ElemSummaryValid (eps16 eStart) (eps16 (cur + k)) s ∧
        0 ≤ s.sLo ∧
        (∀ t < rest.length, rest[t]? = some (certElemBin (cur + k + 1 + t))) ∧
        (∀ x ∈ rest, 0 ≤ x.sLo)
  | 0, eStart, cur, xs, acc, s, rest, _, _, hxs, hnn, hacc, hacc_nn, htm => by
    unfold takeMerge at htm
    injection htm with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    simpa [Nat.add_zero] using ⟨hacc, hacc_nn, hxs, hnn⟩
  | k + 1, _, _, [], _, _, _, _, _, _, _, _, _, htm => by cases htm
  | k + 1, eStart, cur, x :: xs, acc, s, rest, hec, hk304, hxs, hnn, hacc, hacc_nn, htm => by
    unfold takeMerge at htm
    have hx_eq : x = certElemBin (cur + 1) := by
      have h0 := hxs 0 (Nat.zero_lt_succ _)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at h0
      exact h0
    have hx_valid : ElemSummaryValid (eps16 cur) (eps16 (cur + 1)) x := by
      rw [hx_eq]
      simpa [Nat.add_sub_cancel] using certElemBin_valid (j := cur + 1) (by lia) (by lia)
    have hx_nn : 0 ≤ x.sLo := hnn x List.mem_cons_self
    have hmerge := mergeSummary_valid
      (eps16_mono_le hec (by lia)) (eps16_step_mono (by lia)) hacc_nn hx_nn hacc hx_valid
    have hxs' : ∀ t < xs.length, xs[t]? = some (certElemBin (cur + 1 + 1 + t)) := by
      intro t ht
      have h1 := hxs (t + 1) (Nat.succ_lt_succ ht)
      simpa [List.getElem?_cons_succ, show cur + 1 + (t + 1) = cur + 1 + 1 + t by lia] using h1
    have hnn' : ∀ y ∈ xs, 0 ≤ y.sLo := fun y hy => hnn y (List.mem_cons_of_mem x hy)
    have hrec := takeMerge_valid k eStart (cur + 1) xs (mergeSummary acc x) s rest
      (by lia) (by lia) hxs' hnn' hmerge.1 hmerge.2 htm
    simpa [show cur + 1 + k = cur + (k + 1) by lia] using hrec

private lemma checkGridFromElems_valid {stepInv groupSize : ℕ} {bins : BinTab}
    (hs_pos : 0 < stepInv) (hprod : stepInv * groupSize = 16) :
    ∀ (numBins j : ℕ) (xs : List ElemSummary),
      1 ≤ j →
      (j - 1 + numBins) * groupSize ≤ 304 →
      (∀ t < xs.length, xs[t]? = some (certElemBin ((j - 1) * groupSize + 1 + t))) →
      (∀ x ∈ xs, 0 ≤ x.sLo) →
      checkGridFromElems groupSize bins numBins j xs = true →
      ∀ k, j ≤ k → k < j + numBins →
        ∃ box : PrimeBinData, bins.get k = some box ∧ PrimeBinValid stepInv k box
  | 0, _, _, _, _, _, _, _, _, hjk, hlt => by lia
  | numBins + 1, j, xs, hj1, hbound, hxs, hnn, hchk, k, hjk, hlt => by
    unfold checkGridFromElems at hchk
    cases htm : takeMerge groupSize xs emptySummary with
    | none => rw [htm] at hchk; cases hchk
    | some sr =>
      rcases sr with ⟨s, rest⟩
      rw [htm] at hchk
      cases hget : bins.get j with
      | none => rw [hget] at hchk; cases hchk
      | some box =>
        rw [hget] at hchk
        dsimp only at hchk
        split_ifs at hchk with hbox
        · have htm_v := takeMerge_valid groupSize ((j - 1) * groupSize) ((j - 1) * groupSize) xs
            emptySummary s rest le_rfl (by nlinarith) hxs hnn (emptySummary_valid le_rfl)
            (by unfold emptySummary PREC20; decide) htm
          rcases eq_or_lt_of_le hjk with rfl | hlt_jk
          · have hA : Nat.floor (Real.exp (binLo stepInv j)) = eps16 ((j - 1) * groupSize) := by
              rw [eps16_eq_floor_exp (by nlinarith)]
              congr 2; unfold binLo
              have hpR : (stepInv : ℝ) * (groupSize : ℝ) = 16 := by exact_mod_cast hprod
              have hsR : (stepInv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
              push_cast; field_simp [hsR]; nlinarith only [hpR]
            have hB : Nat.floor (Real.exp (binHi stepInv j)) = eps16 ((j - 1) * groupSize + groupSize) := by
              rw [eps16_eq_floor_exp (by nlinarith)]
              congr 2; unfold binHi
              have hpR : (stepInv : ℝ) * (groupSize : ℝ) = 16 := by exact_mod_cast hprod
              have hsR : (stepInv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
              have hj_eq : ((j - 1) * groupSize + groupSize : ℕ) = j * groupSize := by
                have := Nat.sub_add_cancel hj1
                calc (j - 1) * groupSize + groupSize = (j - 1 + 1) * groupSize := by ring
                  _ = j * groupSize := by rw [this]
              rw [hj_eq]; push_cast; field_simp [hsR]; nlinarith only [hpR]
            exact ⟨box, hget, primeBinValid_of_checkElemBox hA hB htm_v.1 hbox⟩
          · have hj_step : (j + 1 - 1) * groupSize = (j - 1) * groupSize + groupSize := by
              have := Nat.sub_add_cancel hj1
              calc (j + 1 - 1) * groupSize = j * groupSize := by simp
                _ = (j - 1 + 1) * groupSize := by rw [this]
                _ = (j - 1) * groupSize + groupSize := by ring
            have hxs' : ∀ t < rest.length, rest[t]? = some (certElemBin ((j + 1 - 1) * groupSize + 1 + t)) := by
              rw [hj_step]; exact htm_v.2.2.1
            exact checkGridFromElems_valid hs_pos hprod numBins (j + 1) rest (by lia)
              (by nlinarith) hxs' htm_v.2.2.2 hchk k (by lia) (by lia)

private lemma evalShardRange_go_getElem? :
    ∀ (n cur t : ℕ), t < n →
      (evalShardRange.go cur n)[t]? = some (certElemBin (cur + t))
  | 0, _, _, ht => by lia
  | n + 1, cur, 0, _ => by simp [evalShardRange.go]
  | n + 1, cur, t + 1, ht => by
    simp only [evalShardRange.go, List.getElem?_cons_succ]
    simpa [show cur + 1 + t = cur + (t + 1) by lia] using evalShardRange_go_getElem? n (cur + 1) t (by lia)

private lemma evalShardRange_go_length :
    ∀ (n cur : ℕ), (evalShardRange.go cur n).length = n
  | 0, _ => rfl
  | n + 1, cur => by simp [evalShardRange.go, evalShardRange_go_length n (cur + 1)]

private lemma allShardSummaries_spec :
    (∀ t < allShardSummaries.length, allShardSummaries[t]? = some (certElemBin (1 + t))) ∧
    (∀ x ∈ allShardSummaries, 0 ≤ x.sLo) := by
  constructor
  · intro t ht
    rw [← evalShardRange_1_304] at ht ⊢
    unfold evalShardRange at ht ⊢
    simp only [show ¬ (304 < 1) by decide, ↓reduceIte] at ht ⊢
    rw [evalShardRange_go_length] at ht
    exact evalShardRange_go_getElem? 304 1 t ht
  · intro x hx
    have h := List.all_eq_true.mp allShardSummaries_sLo_nonneg x hx
    rw [bleInt_eq, decide_eq_true_eq] at h
    exact h

private theorem primeGridValid_of_checkGridFromElems {grid : SharedPrimeGrid} {groupSize numBins : ℕ}
    (hs_pos : 0 < grid.stepInv) (hprod : grid.stepInv * groupSize = 16)
    (hbound : numBins * groupSize ≤ 304)
    (hchk : checkGridFromElems groupSize grid.bins numBins 1 allShardSummaries = true) :
    PrimeGridValid grid numBins := by
  refine ⟨hs_pos, fun k hk1 hkn => ?_⟩
  have hspec := allShardSummaries_spec
  exact checkGridFromElems_valid hs_pos hprod numBins 1 allShardSummaries le_rfl (by simpa using hbound)
    (by simpa using hspec.1) hspec.2 hchk k hk1 (by lia)

/-- **100% Certified Exact Validity of `sharedGrid16` (`1..285`, ALL `285 / 285` bins, `u ≤ 17.8125`)**
    directly from `Shard01..16` + `PrimeBitmaskSieveCore` (`0` GRH hypothesis needed!). -/
theorem sharedGrid16_valid : PrimeGridValid SharedDataInternal.sharedGrid16 285 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid16_u19

/-- **Certified Exact `u ≤ 19` Validity of `sharedGrid8` (`1..152`, `152 / 152` bins, `p ≤ 178,482,300`)**. -/
theorem sharedGrid8_u19_valid : PrimeGridValid SharedDataInternal.sharedGrid8 152 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid8_u19

/-- **Certified Exact `u ≤ 19` Validity of `sharedGrid4` (`1..76`, `76 / 76` bins, `p ≤ 178,482,300`)**. -/
theorem sharedGrid4_u19_valid : PrimeGridValid SharedDataInternal.sharedGrid4 76 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid4_u19

/-- **Certified Exact `u ≤ 19` Validity of `sharedGrid2` (`1..38`, `38 / 38` bins, `p ≤ 178,482,300`)**. -/
theorem sharedGrid2_u19_valid : PrimeGridValid SharedDataInternal.sharedGrid2 38 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid2_u19

/-- **Certified Exact `u ≤ 19` Validity of `sharedGrid1` (`1..19`, `19 / 19` bins, `p ≤ 178,482,300`)**. -/
theorem sharedGrid1_u19_valid : PrimeGridValid SharedDataInternal.sharedGrid1 19 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid1_u19

/-- **Certified Exact `u ≤ 19` Validity of `sharedGridExt1` (`1..19`, `19 / 19` bins, `p ≤ 178,482,300`)**. -/
theorem sharedGridExt1_u19_valid : PrimeGridValid sharedGridExt1 19 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGridExt1_u19

end BuchstabSwitchingK2.FiniteSlabs
