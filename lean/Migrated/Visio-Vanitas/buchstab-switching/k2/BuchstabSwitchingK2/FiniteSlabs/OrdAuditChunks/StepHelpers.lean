import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Checkpointed DP Step & Slice Helpers (`OrdAuditChunks/StepHelpers.lean`)

Zero-Mathlib (`Init`-only) one-line step combinators used by all generated
`OrdAuditChunks/Traj*.lean` and `OrdAuditChunks/OrdCh01..18.lean` witness files.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

theorem runGapDp18_step {si cap z1 z2 : Nat} {st1 st2 : List Int × List Int}
    (hle : z1 ≤ z2)
    (h1 : runGapDp18 (bins18For si) z1 cap = st1)
    (hstep : runGapDp18.go (bins18For si) cap (z2 - z1) (z1 + 1) st1 = st2) :
    runGapDp18 (bins18For si) z2 cap = st2 := by
  have hadd : z1 + (z2 - z1) = z2 := Nat.add_sub_of_le hle
  calc runGapDp18 (bins18For si) z2 cap
      = runGapDp18 (bins18For si) (z1 + (z2 - z1)) cap := by rw [hadd]
    _ = runGapDp18.go (bins18For si) cap (z2 - z1) (1 + z1)
          (runGapDp18 (bins18For si) z1 cap) := by
        rw [runGapDp18_eq_go, runGapDp18_go_add, ← runGapDp18_eq_go]
    _ = st2 := by rw [h1, Nat.add_comm 1 z1, hstep]

theorem runCountDp18_step {si cap z1 z2 : Nat} {st1 st2 : List SciHi18 × List SciHi18}
    (hle : z1 ≤ z2)
    (h1 : runCountDp18 (bins18For si) z1 cap = st1)
    (hstep : runCountDp18.go (bins18For si) (z2 - z1) (z1 + 1) st1 = st2) :
    runCountDp18 (bins18For si) z2 cap = st2 := by
  have hadd : z1 + (z2 - z1) = z2 := Nat.add_sub_of_le hle
  calc runCountDp18 (bins18For si) z2 cap
      = runCountDp18 (bins18For si) (z1 + (z2 - z1)) cap := by rw [hadd]
    _ = runCountDp18.go (bins18For si) (z2 - z1) (1 + z1)
          (runCountDp18 (bins18For si) z1 cap) := by
        rw [runCountDp18_eq_go, runCountDp18_go_add, ← runCountDp18_eq_go]
    _ = st2 := by rw [h1, Nat.add_comm 1 z1, hstep]

theorem runFoldedDp18_step {si fp cap z1 z2 : Nat} {prim td : Bool}
    {st1 st2 : (List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18)}
    (hhb : (ordFoldBlock si fp).1 ≤ z1) (hle : z1 ≤ z2)
    (h1 : runFoldedDp18 (bins18For si) (ordFoldBlock si fp).1 z1 cap
      (headProf18 si fp prim).2.1 (headProf18 si fp prim).2.2 (-18) td = st1)
    (hstep : runFoldedDp18.go (bins18For si) td (z2 - z1) (z1 + 1) st1.1 st1.2 = st2) :
    runFoldedDp18 (bins18For si) (ordFoldBlock si fp).1 z2 cap
      (headProf18 si fp prim).2.1 (headProf18 si fp prim).2.2 (-18) td = st2 := by
  have hhb2 : (ordFoldBlock si fp).1 ≤ z2 := Nat.le_trans hhb hle
  have hadd : z1 + (z2 - z1) = z2 := Nat.add_sub_of_le hle
  have hsub : z2 - (ordFoldBlock si fp).1 = (z1 - (ordFoldBlock si fp).1) + (z2 - z1) := by
    have h_1 := Nat.add_sub_of_le hhb
    have h_2 := Nat.add_sub_of_le hhb2
    have h_3 : (ordFoldBlock si fp).1 + ((z1 - (ordFoldBlock si fp).1) + (z2 - z1)) =
        (ordFoldBlock si fp).1 + (z2 - (ordFoldBlock si fp).1) := by
      rw [← Nat.add_assoc, h_1, hadd, h_2]
    exact (Nat.add_left_cancel h_3).symm
  have hjf : (ordFoldBlock si fp).1 + 1 + (z1 - (ordFoldBlock si fp).1) = z1 + 1 := by
    have h_1 := Nat.add_sub_of_le hhb
    calc (ordFoldBlock si fp).1 + 1 + (z1 - (ordFoldBlock si fp).1)
        = (ordFoldBlock si fp).1 + (z1 - (ordFoldBlock si fp).1) + 1 := by
          rw [Nat.add_assoc, Nat.add_comm 1 _, ← Nat.add_assoc]
      _ = z1 + 1 := by rw [h_1]
  rw [runFoldedDp18_eq_go]
  simp only [hhb2, ↓reduceIte, hsub]
  rw [runFoldedDp18_go_add, hjf]
  have h1u : runFoldedDp18.go (bins18For si) td (z1 - (ordFoldBlock si fp).1)
      ((ordFoldBlock si fp).1 + 1)
      ((seedFromHeadProfile (headProf18 si fp prim).2.1 (-18) cap).1,
       (seedFromHeadProfile (headProf18 si fp prim).2.2 (-18) cap).1)
      ((seedFromHeadProfile (headProf18 si fp prim).2.1 (-18) cap).2,
       (seedFromHeadProfile (headProf18 si fp prim).2.2 (-18) cap).2) = st1 := by
    simpa [runFoldedDp18_eq_go, hhb] using h1
  rw [h1u, hstep]

theorem mem_take_or_drop {α : Type} (n : Nat) (l : List α) {x : α} (h : x ∈ l) :
    x ∈ l.take n ∨ x ∈ l.drop n := by
  have heq : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← heq] at h
  exact List.mem_append.mp h

end BuchstabSwitchingK2.FiniteSlabs
