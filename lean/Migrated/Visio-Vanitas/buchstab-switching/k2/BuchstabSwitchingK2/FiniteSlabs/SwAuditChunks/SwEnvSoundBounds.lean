import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvAll

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Finite Domain & Table Bounds for `SwEnvAll` (`SwEnvSoundBounds.lean`)

Zero-Mathlib (`Init`-only) `decide +kernel` verification of uniform well-formedness and range
bounds on all `21,849` `EnvWin` entries in `envLookupAll`, all `20` choices in `swEnvChoice`,
and all `206` entries in `hppPolyTab`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-- Uniform domain & numeric range bounds for an `EnvWin` `(bCell, a, b, wLo, wHi)`. -/
def envWinBounded (w : EnvWin) : Bool :=
  let bCell := w.1; let a := w.2.1; let b := w.2.2.1; let wLo := w.2.2.2.1; let wHi := w.2.2.2.2
  let lo := a.sub wLo
  bCell.isPos && a.isPos && b.isPos && wLo.isPos && wHi.isPos &&
  RatQ.le ⟨8, 1⟩ lo && RatQ.le a b &&
  RatQ.le bCell ⟨10000, 1⟩ && RatQ.le a ⟨10000, 1⟩ && RatQ.le b ⟨10000, 1⟩ &&
  RatQ.le wLo ⟨10000, 1⟩ && RatQ.le wHi ⟨10000, 1⟩

private theorem envTree_01_bd : envTree_01.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_02_bd : envTree_02.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_03_bd : envTree_03.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_04_bd : envTree_04.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_05_bd : envTree_05.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_06_bd : envTree_06.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_07_bd : envTree_07.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_08_bd : envTree_08.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_09_bd : envTree_09.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_10_bd : envTree_10.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_11_bd : envTree_11.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_12_bd : envTree_12.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_13_bd : envTree_13.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_14_bd : envTree_14.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_15_bd : envTree_15.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_16_bd : envTree_16.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_17_bd : envTree_17.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel
private theorem envTree_18_bd : envTree_18.allAt (fun _ p => envWinBounded p.1) 0 1 = true := by decide +kernel

theorem envTreeOfChunk_bounded (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 18) :
    (envTreeOfChunk k).allAt (fun _ p => envWinBounded p.1) 0 1 = true := by
  match k with
  | 1 => exact envTree_01_bd | 2 => exact envTree_02_bd | 3 => exact envTree_03_bd
  | 4 => exact envTree_04_bd | 5 => exact envTree_05_bd | 6 => exact envTree_06_bd
  | 7 => exact envTree_07_bd | 8 => exact envTree_08_bd | 9 => exact envTree_09_bd
  | 10 => exact envTree_10_bd | 11 => exact envTree_11_bd | 12 => exact envTree_12_bd
  | 13 => exact envTree_13_bd | 14 => exact envTree_14_bd | 15 => exact envTree_15_bd
  | 16 => exact envTree_16_bd | 17 => exact envTree_17_bd | 18 => exact envTree_18_bd
  | 0 => contradiction
  | _ + 19 => exfalso; lia

def envSpecEntryOk (e : Nat × Nat × EnvWin × Nat × Nat) : Bool :=
  let w := e.2.2.1
  let lo := w.2.1.sub w.2.2.2.1
  envWinBounded w &&
  bltInt (expNegHi18 (2 * lo.num.toNat) lo.den) SW18 &&
  bltInt (expNegHi22 (2 * lo.num.toNat) lo.den) SW22

private theorem envSpecEntries_0_bd : envSpecEntries_0.all envSpecEntryOk = true := by decide +kernel
private theorem envSpecEntries_1_bd : envSpecEntries_1.all envSpecEntryOk = true := by decide +kernel
private theorem envSpecEntries_2_bd : envSpecEntries_2.all envSpecEntryOk = true := by decide +kernel
private theorem envSpecEntries_3_bd : envSpecEntries_3.all envSpecEntryOk = true := by decide +kernel

private theorem envSpecLookupAux_prop (p : Nat × Nat × EnvWin × Nat × Nat → Bool) :
    ∀ (l : List (Nat × Nat × EnvWin × Nat × Nat)) (k idx : Nat) (w : EnvWin) (ci mode : Nat),
      l.all p = true → envSpecLookupAux l k idx = some (w, ci, mode) →
      p (k, idx, w, ci, mode) = true
  | [], _, _, _, _, _, _, h => by cases h
  | (k', i', w', ci', m') :: rest, k, idx, w, ci, mode, hall, hget => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold envSpecLookupAux at hget
    by_cases hki : (k' == k && i' == idx) = true
    · simp only [hki, ↓reduceIte] at hget
      have hkeq : k' = k := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hki).1
      have hieq : i' = idx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hki).2
      injection hget with h1; injection h1 with hw h2; injection h2 with hci hm
      subst hkeq hieq hw hci hm
      exact hall.1
    · simp only [hki, Bool.false_eq_true, ↓reduceIte] at hget
      exact envSpecLookupAux_prop p rest k idx w ci mode hall.2 hget

theorem envSpecLookup_bounded {k idx : Nat} {w : EnvWin} {ci mode : Nat}
    (hget : envSpecLookup k idx = some (w, ci, mode)) :
    envSpecEntryOk (k, idx, w, ci, mode) = true := by
  unfold envSpecLookup at hget
  cases h0 : envSpecLookupAux envSpecEntries_0 k idx with
  | some v =>
    rw [h0] at hget; injection hget with hv; rw [hv] at h0
    exact envSpecLookupAux_prop envSpecEntryOk envSpecEntries_0 k idx w ci mode envSpecEntries_0_bd h0
  | none =>
    rw [h0] at hget
    cases h1 : envSpecLookupAux envSpecEntries_1 k idx with
    | some v =>
      rw [h1] at hget; injection hget with hv; rw [hv] at h1
      exact envSpecLookupAux_prop envSpecEntryOk envSpecEntries_1 k idx w ci mode envSpecEntries_1_bd h1
    | none =>
      rw [h1] at hget
      cases h2 : envSpecLookupAux envSpecEntries_2 k idx with
      | some v =>
        rw [h2] at hget; injection hget with hv; rw [hv] at h2
        exact envSpecLookupAux_prop envSpecEntryOk envSpecEntries_2 k idx w ci mode envSpecEntries_2_bd h2
      | none =>
        rw [h2] at hget
        exact envSpecLookupAux_prop envSpecEntryOk envSpecEntries_3 k idx w ci mode envSpecEntries_3_bd hget

/-- Master lookup combining `envLookupAll_sound` with `envWinBounded` and `eTwo < SW18/SW22`. -/
theorem envLookupAll_sound_bounded {k idx : Nat} {w : EnvWin} {ci mode : Nat}
    (hk : 1 ≤ k ∧ k ≤ 18)
    (hget : envLookupAll k idx = some (w, ci, mode)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧ envWinBounded w = true ∧
      (checkEnvFast4 ci w e = true ∨
       ((checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) ∧
        bltInt (expNegHi18 (2 * (w.2.1.sub w.2.2.2.1).num.toNat) (w.2.1.sub w.2.2.2.1).den) SW18 = true ∧
        bltInt (expNegHi22 (2 * (w.2.1.sub w.2.2.2.1).num.toNat) (w.2.1.sub w.2.2.2.1).den) SW22 = true)) := by
  unfold envLookupAll at hget
  cases ht : (envTreeOfChunk k).get idx with
  | some p =>
    rw [ht] at hget
    obtain ⟨e, he, hok⟩ := envTreeOfChunk_get_ok k idx p.1 p.2 hk ht
    have hbd := MapTree.get_of_allAt_root (envTreeOfChunk_bounded k hk.1 hk.2) ht
    have hp : p = (w, ci) := by
      cases p; injection hget with h1; injection h1 with h2 h3; injection h3 with h4 _; rw [h2, h4]
    rw [hp] at hok hbd
    exact ⟨e, he, hbd, Or.inl hok⟩
  | none =>
    rw [ht] at hget
    obtain ⟨e, he, hok⟩ := envSpecLookup_sound k idx w ci mode hget
    have hbd := envSpecLookup_bounded hget
    unfold envSpecEntryOk at hbd
    simp only [Bool.and_eq_true] at hbd
    rcases hok with h4 | h3 | h22
    · exact ⟨e, he, hbd.1.1, Or.inl h4⟩
    · exact ⟨e, he, hbd.1.1, Or.inr ⟨Or.inl h3, hbd.1.2, hbd.2⟩⟩
    · exact ⟨e, he, hbd.1.1, Or.inr ⟨Or.inr h22, hbd.1.2, hbd.2⟩⟩

/-- All 206 entries in `hppPolyTab` have `eTwoHi < SW18`. -/
theorem hppPolyTab_eTwoHi_lt_all :
    (List.range 206).all (fun i => bltInt (hppPolyTab.get i).eTwoHi SW18) = true := by
  decide +kernel

/-- Auxiliary constant check for `higherPrimePowerFeeHi18` tail denominator positivity. -/
theorem hpp_oneMinusRatioLo_pos :
    let log2Lo := ((LOG2_LO22 / 10000 : Nat) : Int)
    bltInt 0 (SW18 - expNegHi18 log2Lo.toNat (2 * SW18_NAT)) = true := by
  decide +kernel

/-- Uniform parameter validity for all 20 choices in `swEnvChoice` / `swEnvParams`. -/
def swChoiceParamOk (i : Nat) : Bool :=
  let p := swEnvParams i
  let ch := swEnvChoice i
  let al := p.1; let rad := p.2.1; let wid := p.2.2.1; let m := p.2.2.2
  al.isPos && rad.isNonneg && wid.isPos &&
  RatQ.lt ⟨1, 2⟩ al && RatQ.le al ⟨5, 2⟩ &&
  RatQ.le rad ⟨100, 1⟩ && RatQ.le wid ⟨100, 1⟩ &&
  Nat.ble m 2 &&
  RatQ.le ⟨1, 1⟩ ch.endQ && RatQ.le ch.endQ ⟨10000, 1⟩ &&
  ch.endQ.isPos && ch.multQ.isPos && ch.halfW.isPos &&
  bltInt 0 ch.endQ.to18Lo && bltInt 0 (mulLo18 ch.endQ.to18Lo ch.endQ.to18Lo) &&
  bltInt 0 (to22Lo ch.endQ) && bltInt 0 (mulLo22 (to22Lo ch.endQ) (to22Lo ch.endQ)) &&
  bleInt 0 ch.gAlpha18 && bleInt 0 ch.short0Mul18

private theorem swChoiceParamOk_20 :
    (List.range 20).all swChoiceParamOk = true := by decide +kernel

theorem swChoiceParamOk_all (i : Nat) : swChoiceParamOk i = true := by
  by_cases hi : i < 20
  · exact List.all_eq_true.mp swChoiceParamOk_20 i (List.mem_range.mpr hi)
  · have h0 : swChoiceParamOk 0 = true :=
      List.all_eq_true.mp swChoiceParamOk_20 0 (List.mem_range.mpr (by decide))
    have hch : swEnvChoice i = swEnvChoice 0 := by
      cases i with
      | zero => rfl
      | succ n =>
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => exfalso; lia
        | _ + 19 => rfl
    have hp : swEnvParams i = swEnvParams 0 := by
      cases i with
      | zero => rfl
      | succ n =>
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => exfalso; lia
        | _ + 19 => rfl
    simpa [swChoiceParamOk, hch, hp] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
