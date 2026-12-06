import Goldbach.DoubleSieve4SignAuxMassTerm

/-!
# Double sieve 4 sign certificate (module S2-core): interfaces for the certificate shards

Storage format, evaluator and enumerator: `Goldbach/DoubleSieve4SignAuxCompute.lean` (namespace `Goldbach.DS4Sign`, no
imports, natural numbers only, kernel recursors). A data shard imports only that file and the words file: import
baseline 0.82 GB (with Mathlib 7.2 GB).

## Storage

A table is `T1 : ℕ`, `T2 T3 T4 : List ℕ`; the table is `ds4TableOf T1 T2 T3 T4 : DSTable`. Fields have 39 bits
(`ds4Dig T i = ⌊T / 2^(39 i)⌋ mod 2^39`); the field of an eligible sorted cell list `b` is `2^38 + 5·10^8 + τ b`; the
neutral field (entry `0`, and every slot that is not an eligible list) is `275377906944`. With `x = c - 83`:

* singles `[a]`: field `x_a` of `T1` (279 fields);
* pairs `[a,b]`: field `x_b` of the row `x_a` of `T2` (98 rows of 196 fields);
* triples `[a,b,c]`: field `113 x_b + x_c` of the row `x_a` of `T3` (38 rows of 6441 fields);
* quadruples `[a,b,c,d]`: field `450 x_b + 30 x_c + x_d` of the row `x_a` of `T4` (8 rows of 4500 fields).

`ds4TableOf` clamps (`ds4FieldVal f = min (f - 2^38) 10^9 - 5·10^8`), so `ds4TableOK_of_storage` needs no data check.
The evaluator needs `ds4TabWF T1 T2 T3 T4 = true` (every slot of the layout in `[2^38, 2^38 + 10^9]`).
The certificate data files pack the checked table into `def tabM1 : Nat`, `tabM2 tabM3 tabM4 :
List Nat` (minorant) and `tabP1 … tabP4` (majorant) in `namespace Goldbach.DS4Sign`; the tables of the certificate are
`dsTau4Minus := ds4TableOf tabM1 tabM2 tabM3 tabM4` and `dsTau4Plus := ds4TableOf tabP1 tabP2 tabP3 tabP4`.

## What the certificate shards prove (by `decide +kernel`, in chunks, joined with the lemmas below)

Each shard: `set_option Elab.async false`; before each theorem `set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in`.
`plus = true` is the majorant, `T` stands for the four table arguments `T1 T2 T3 T4`.

* `ds4TabWF T = true`, one per table (under 1 s);
* `ds4Chunk0 T plus lo hi = true`: every valid list with first cell in `[lo, hi)` passes the test;
  `ds4Chunk1 T plus c1 lo hi = true`: first cell `c1`, second cell in `[lo, hi)` (use `c1 ≤ lo`);
  `ds4Chunk T plus c1 c2 lo hi = true`: first two cells `c1 ≤ c2`, third cell in `[lo, hi)` (use `c2 ≤ lo`; the two-label
  list `[c1, c2]` itself is tested iff `lo ≤ c2`). Joined by `ds4Chunk_join`, `ds4Chunk1_one`, `ds4Chunk1_join`,
  `ds4Chunk0_one`, `ds4Chunk0_join` (no order hypotheses) into `ds4Chunk0 T plus 83 641 = true`;
* `ds4RChunk T b1 lo hi = N`: five cells, the sum of the per-list ceilings (scale `10^30`) over the boxes with first cell `b1`
  and second cell in `[lo, hi)`; joined by `ds4RChunk_join` (`lo ≤ mid ≤ hi`), `ds4RChunk_top`
  (`ds4RChunk T b1 lo 641 = ds4RChunk T b1 lo ((640 - b1)/4 + 1)`), `ds4RChunk0_one` (`b < 129`), `ds4RChunk0_join` into
  `ds4RChunk0 T 83 129 = N5`; `ds4RChunk2 T = N2`: the two-cell boxes (`b1 + b2 = 640`), one chunk.

Then `ds4TableOK_of_storage`, `ds4SignPlus_of_chunks`, `ds4SignMinus_of_chunks`, `ds4RMassK_five_le_of_chunks`,
`ds4RMassK_two_le_of_chunk` and `ds4RMass_le_of_chunks` give the frozen statements; the evaluator alone is `ds4PolyFast_eq`.
Join and chunk equations have numeral arguments: write the joins as term proofs (`Eq.trans`, `congrArg₂`, `norm_num` on pure
numerals), never `rw` (a mismatched candidate makes the elaborator evaluate the chunk sums).
The shards and their joins are generated mechanically. The largest sign prefixes use `ds4Chunk3`
to split on the fourth cell. The largest overshoot prefixes use `ds4RChunk3` to split on the third cell.
`DoubleSieve4SignAuxSplit.lean` joins these ranges to the checks above.
-/

namespace Goldbach.DS4Sign

open Goldbach

/-- Every stored table satisfies `ds4TableOK` (the fields are clamped). -/
theorem ds4TableOK_of_storage (T1 : ℕ) (T2 T3 T4 : List ℕ) : ds4TableOK (ds4TableOf T1 T2 T3 T4) :=
  ds4TableOK_ds4TableOf T1 T2 T3 T4

/-- Sign certificate of the majorant from the chunk checks. -/
theorem ds4SignPlus_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (h : ds4Chunk0 T1 T2 T3 T4 true 83 641 = true) : ds4SignPlus (ds4TableOf T1 T2 T3 T4) := by
  intro v hv
  exact (ds4TestN_sound hwf true v hv (ds4Chunk0_all T1 T2 T3 T4 true h v hv)).1 rfl

/-- Sign certificate of the minorant from the chunk checks (lists of the overshoot shape are skipped). -/
theorem ds4SignMinus_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (h : ds4Chunk0 T1 T2 T3 T4 false 83 641 = true) : ds4SignMinus (ds4TableOf T1 T2 T3 T4) := by
  intro v hv hover
  exact (ds4TestN_sound hwf false v hv (ds4Chunk0_all T1 T2 T3 T4 false h v hv)).2 rfl hover

/-- Overshoot mass of the five-cell lists from the chunk sums of the per-list ceilings. -/
theorem ds4RMassK_five_le_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (N : ℕ) (hN : ds4RChunk0 T1 T2 T3 T4 83 129 = N) :
    ds4RMassK (ds4TableOf T1 T2 T3 T4) 5 ≤ (N : ℝ) / 10 ^ 30 := by
  rw [← hN]; exact ds4RMassK_five_le hwf

/-- Overshoot mass of the two-cell lists from the sum of the per-list ceilings. -/
theorem ds4RMassK_two_le_of_chunk {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (N : ℕ) (hN : ds4RChunk2 T1 T2 T3 T4 = N) :
    ds4RMassK (ds4TableOf T1 T2 T3 T4) 2 ≤ (N : ℝ) / 10 ^ 30 := by
  rw [← hN]; exact ds4RMassK_two_le hwf

/-- Total overshoot mass. -/
theorem ds4RMass_le_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (N2 N5 : ℕ) (h2 : ds4RChunk2 T1 T2 T3 T4 = N2) (h5 : ds4RChunk0 T1 T2 T3 T4 83 129 = N5) :
    ds4RMass (ds4TableOf T1 T2 T3 T4) ≤ ((N2 + N5 : ℕ) : ℝ) / 10 ^ 30 := by
  unfold ds4RMass
  have a := ds4RMassK_two_le_of_chunk hwf N2 h2
  have b := ds4RMassK_five_le_of_chunks hwf N5 h5
  push_cast
  rw [add_div]
  linarith

/-! ## The numerators of a stored table (for the mean certificates)

`ds4Num (ds4TableOf T1 T2 T3 T4) b` of a sorted eligible cell list is the clamped field
`ds4FieldVal f = min (f - 2^38) 10^9 - 5·10^8`, with `f` the field of the storage format. No
well-formedness is needed (the clamp makes the statement unconditional). -/

theorem ds4Num_single (T1 : ℕ) (T2 T3 T4 : List ℕ) (a : ℕ) (ha : 83 ≤ a) (ha' : a < 362) :
    ds4Num (ds4TableOf T1 T2 T3 T4) [a] = ds4FieldVal (ds4F1 T1 a) := by
  rw [ds4Num_sorted _ [a] (by simp) (by simpa using ha), if_pos (by simp; omega)]
  rfl

theorem ds4Num_pair (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b : ℕ) (ha : 83 ≤ a) (hab : a ≤ b)
    (hs : a + b < 362) :
    ds4Num (ds4TableOf T1 T2 T3 T4) [a, b] = ds4FieldVal (ds4F2 (ds4Nth T2 (a - 83)) b) := by
  rw [ds4Num_sorted _ [a, b] (by simpa using hab) (by simp; omega), if_pos (by simp; omega)]
  rfl

theorem ds4Num_triple (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b c : ℕ) (ha : 83 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hs : a + b + c < 362) :
    ds4Num (ds4TableOf T1 T2 T3 T4) [a, b, c] =
      ds4FieldVal (ds4F3 (ds4Nth T3 (a - 83)) (113 * (b - 83)) c) := by
  rw [ds4Num_sorted _ [a, b, c] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  rfl

theorem ds4Num_quad (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b c d : ℕ) (ha : 83 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hs : a + b + c + d < 362) :
    ds4Num (ds4TableOf T1 T2 T3 T4) [a, b, c, d] =
      ds4FieldVal (ds4F4 (ds4Nth T4 (a - 83)) (450 * (b - 83) + 30 * (c - 83)) d) := by
  rw [ds4Num_sorted _ [a, b, c, d] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  rfl

end Goldbach.DS4Sign
