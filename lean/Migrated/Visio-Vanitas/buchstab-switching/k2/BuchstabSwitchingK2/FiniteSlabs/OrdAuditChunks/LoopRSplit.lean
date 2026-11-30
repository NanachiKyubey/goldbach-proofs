import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Intra-Bin `loopR` Checkpointing Combinators (`OrdAuditChunks/LoopRSplit.lean`)

Zero-Mathlib (`Init`-only) lemmas splitting `addGapBin18.loopR` and `addCountBin18.loopR`
across sub-slices of `coeffs`, so high-capacity bins (`si = 1, cap = 1962, j = 7..30`)
evaluate in small `< 1.2 GB` pure-kernel `decide +kernel` chunks!
-/

namespace BuchstabSwitchingK2.FiniteSlabs

theorem addGapBin18_loopR_append (states : List Int × List Int) (cost : Nat) :
    ∀ (r : Nat) (cs₁ cs₂ : List Int) (cur : List Int × List Int),
      addGapBin18.loopR states cost r (cs₁ ++ cs₂) cur =
        addGapBin18.loopR states cost (r + cs₁.length) cs₂
          (addGapBin18.loopR states cost r cs₁ cur)
  | r, [], cs₂, cur => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    rfl
  | r, c :: rest, cs₂, cur => by
    simp only [List.cons_append, List.length_cons, addGapBin18.loopR]
    split
    · rw [addGapBin18_loopR_append states cost (r + 1) rest cs₂ cur]
      have h : r + 1 + rest.length = r + (rest.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
      rw [h]
    · rw [addGapBin18_loopR_append states cost (r + 1) rest cs₂ _]
      have h : r + 1 + rest.length = r + (rest.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
      rw [h]

theorem addCountBin18_loopR_append (states : List SciHi18 × List SciHi18) (cost : Nat) :
    ∀ (r : Nat) (cs₁ cs₂ : List SciHi18) (cur : List SciHi18 × List SciHi18),
      addCountBin18.loopR states cost r (cs₁ ++ cs₂) cur =
        addCountBin18.loopR states cost (r + cs₁.length) cs₂
          (addCountBin18.loopR states cost r cs₁ cur)
  | r, [], cs₂, cur => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    rfl
  | r, c :: rest, cs₂, cur => by
    simp only [List.cons_append, List.length_cons, addCountBin18.loopR]
    rw [addCountBin18_loopR_append states cost (r + 1) rest cs₂ _]
    have h : r + 1 + rest.length = r + (rest.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
    rw [h]

/-- Exact one-bin gap step from a pre-verified `addGapBin18.loopR` raw state. -/
theorem runGapDp18_oneBin_of_loopR {si cap z : Nat} {st raw stNext : List Int × List Int}
    {coeffsTail : List Int}
    (hPrev : runGapDp18 (bins18For si) z cap = st)
    (hNonEmpty : st.1.isEmpty = false)
    (hActive : (cap / (z + 1) == 0 ||
      ((bins18For si (z + 1)).smallPrimes.isEmpty &&
       bleInt (bins18For si (z + 1)).restMassHi 0)) = false)
    (hSurvPos : bleInt (bins18For si (z + 1)).survLo18 0 = false)
    (hCoeffs : (binElemCoeffs18 (bins18For si (z + 1)) (cap / (z + 1))).tail = coeffsTail)
    (hRaw : addGapBin18.loopR st (z + 1) 1 coeffsTail st = raw)
    (hFin : (raw.1.map fun v => ceilDiv (v * S28) (bins18For si (z + 1)).survLo18,
             raw.2.map fun v => ceilDiv (v * S28) (bins18For si (z + 1)).survLo18) = stNext) :
    runGapDp18 (bins18For si) (z + 1) cap = stNext := by
  refine runGapDp18_step (Nat.le_succ z) hPrev ?_
  have hsub : z + 1 - z = 1 := Nat.add_sub_cancel_left z 1
  rw [hsub]
  simp only [runGapDp18.go, hActive, Bool.false_eq_true, ↓reduceIte, addGapBin18,
    Nat.succ_ne_zero, beq_iff_eq, hNonEmpty, hSurvPos, Bool.or_false]
  rw [hCoeffs, hRaw, hFin]

/-- Exact one-bin count step from a pre-verified `addCountBin18.loopR` state. -/
theorem runCountDp18_oneBin_of_loopR {si cap z : Nat} {st stNext : List SciHi18 × List SciHi18}
    {coeffs : List SciHi18}
    (hPrev : runCountDp18 (bins18For si) z cap = st)
    (hNonEmpty : st.1.isEmpty = false)
    (hRMax : ((st.1.length - 1) / (z + 1) == 0) = false)
    (hCoeffs : binCountCoeffs18 (bins18For si (z + 1)) ((st.1.length - 1) / (z + 1)) = coeffs)
    (hLoop : addCountBin18.loopR st (z + 1) 1 coeffs st = stNext) :
    runCountDp18 (bins18For si) (z + 1) cap = stNext := by
  refine runCountDp18_step (Nat.le_succ z) hPrev ?_
  have hsub : z + 1 - z = 1 := Nat.add_sub_cancel_left z 1
  rw [hsub]
  simp only [runCountDp18.go, addCountBin18, Nat.succ_ne_zero, beq_iff_eq,
    hNonEmpty, hRMax, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hCoeffs, hLoop]

/-- Chained `loopR` step for `addGapBin18.loopR` over a prefix `pref` + chunk `seg`. -/
theorem gap_loopR_step {states : List Int × List Int} {cost : Nat}
    {pref seg : List Int} {cur next : List Int × List Int}
    (hPref : addGapBin18.loopR states cost 1 pref states = cur)
    (hStep : addGapBin18.loopR states cost (1 + pref.length) seg cur = next) :
    addGapBin18.loopR states cost 1 (pref ++ seg) states = next := by
  rw [addGapBin18_loopR_append, hPref, hStep]

/-- Chained `loopR` step for `addCountBin18.loopR` over a prefix `pref` + chunk `seg`. -/
theorem cnt_loopR_step {states : List SciHi18 × List SciHi18} {cost : Nat}
    {pref seg : List SciHi18} {cur next : List SciHi18 × List SciHi18}
    (hPref : addCountBin18.loopR states cost 1 pref states = cur)
    (hStep : addCountBin18.loopR states cost (1 + pref.length) seg cur = next) :
    addCountBin18.loopR states cost 1 (pref ++ seg) states = next := by
  rw [addCountBin18_loopR_append, hPref, hStep]

end BuchstabSwitchingK2.FiniteSlabs
