import Goldbach.DoubleSieve3SignAuxMassTerm

/-!
# Double sieve 3 sign certificate (module S2-core): interfaces for the certificate shards

Storage format, evaluator and enumerator: `Goldbach/DoubleSieve3SignAuxCompute.lean` (namespace `Goldbach.DS3Sign`, no
imports, natural numbers only, kernel recursors). A data shard imports only that file and the words file: import
baseline 0.82 GB (with Mathlib 7.2 GB).

## Storage

A table is `T1 : ℕ`, `T2 T3 T4 : List ℕ`; the table is `ds3TableOf T1 T2 T3 T4 : DSTable`. Fields have 39 bits
(`ds3Dig T i = ⌊T / 2^(39 i)⌋ mod 2^39`); the field of an eligible sorted cell list `b` is `2^38 + 5·10^8 + τ b`; the
neutral field (entry `0`, and every slot that is not an eligible list) is `275377906944`. With `x = c - 68`:

* singles `[a]`: field `x_a` of `T1` (228 fields);
* pairs `[a,b]`: field `x_b` of the row `x_a` of `T2` (80 rows of 160 fields);
* triples `[a,b,c]`: field `92 x_b + x_c` of the row `x_a` of `T3` (31 rows of 4232 fields);
* quadruples `[a,b,c,d]`: field `288 x_b + 24 x_c + x_d` of the row `x_a` of `T4` (6 rows of 2304 fields).

`ds3TableOf` clamps (`ds3FieldVal f = min (f - 2^38) 10^9 - 5·10^8`), so `ds3TableOK_of_storage` needs no data check.
The evaluator needs `ds3TabWF T1 T2 T3 T4 = true` (every slot of the layout in `[2^38, 2^38 + 10^9]`).
The certificate data files pack the checked table into `def tabM1 : Nat`, `tabM2 tabM3 tabM4 :
List Nat` (minorant) and `tabP1 … tabP4` (majorant) in `namespace Goldbach.DS3Sign`; the tables of the certificate are
`dsTau3Minus := ds3TableOf tabM1 tabM2 tabM3 tabM4` and `dsTau3Plus := ds3TableOf tabP1 tabP2 tabP3 tabP4`.

## What the certificate shards prove (by `decide +kernel`, in chunks, joined with the lemmas below)

Each shard: `set_option Elab.async false`; before each theorem `set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in`.
`plus = true` is the majorant, `T` stands for the four table arguments `T1 T2 T3 T4`.

* `ds3TabWF T = true`, one per table (under 1 s);
* `ds3Chunk0 T plus lo hi = true`: every valid list with first cell in `[lo, hi)` passes the test;
  `ds3Chunk1 T plus c1 lo hi = true`: first cell `c1`, second cell in `[lo, hi)` (use `c1 ≤ lo`);
  `ds3Chunk T plus c1 c2 lo hi = true`: first two cells `c1 ≤ c2`, third cell in `[lo, hi)` (use `c2 ≤ lo`; the two-label
  list `[c1, c2]` itself is tested iff `lo ≤ c2`). Joined by `ds3Chunk_join`, `ds3Chunk1_one`, `ds3Chunk1_join`,
  `ds3Chunk0_one`, `ds3Chunk0_join` (no order hypotheses) into `ds3Chunk0 T plus 68 524 = true`;
* `ds3RChunk T b1 lo hi = N`: five cells, the sum of the per-list ceilings (scale `10^30`) over the boxes with first cell `b1`
  and second cell in `[lo, hi)`; joined by `ds3RChunk_join` (`lo ≤ mid ≤ hi`), `ds3RChunk_top`
  (`ds3RChunk T b1 lo 524 = ds3RChunk T b1 lo ((523 - b1)/4 + 1)`), `ds3RChunk0_one` (`b < 105`), `ds3RChunk0_join` into
  `ds3RChunk0 T 68 105 = N5`; `ds3RChunk2 T = N2`: the two-cell boxes (`b1 + b2 = 523`), one chunk.

Then `ds3TableOK_of_storage`, `ds3SignPlus_of_chunks`, `ds3SignMinus_of_chunks`, `ds3RMassK_five_le_of_chunks`,
`ds3RMassK_two_le_of_chunk` and `ds3RMass_le_of_chunks` give the frozen statements; the evaluator alone is `ds3PolyFast_eq`.
Join and chunk equations have numeral arguments: write the joins as term proofs (`Eq.trans`, `congrArg₂`, `norm_num` on pure
numerals), never `rw` (a mismatched candidate makes the elaborator evaluate the chunk sums).
The shards and their joins are generated mechanically. The largest sign prefixes use `ds3Chunk3`
to split on the fourth cell. The largest overshoot prefixes use `ds3RChunk3` to split on the third cell.
`DoubleSieve3SignAuxSplit.lean` joins these ranges to the checks above.
-/

namespace Goldbach.DS3Sign

open Goldbach

/-- Every stored table satisfies `ds3TableOK` (the fields are clamped). -/
theorem ds3TableOK_of_storage (T1 : ℕ) (T2 T3 T4 : List ℕ) : ds3TableOK (ds3TableOf T1 T2 T3 T4) :=
  ds3TableOK_ds3TableOf T1 T2 T3 T4

/-- Sign certificate of the majorant from the chunk checks. -/
theorem ds3SignPlus_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true)
    (h : ds3Chunk0 T1 T2 T3 T4 true 68 524 = true) : ds3SignPlus (ds3TableOf T1 T2 T3 T4) := by
  intro v hv
  exact (ds3TestN_sound hwf true v hv (ds3Chunk0_all T1 T2 T3 T4 true h v hv)).1 rfl

/-- Sign certificate of the minorant from the chunk checks (lists of the overshoot shape are skipped). -/
theorem ds3SignMinus_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true)
    (h : ds3Chunk0 T1 T2 T3 T4 false 68 524 = true) : ds3SignMinus (ds3TableOf T1 T2 T3 T4) := by
  intro v hv hover
  exact (ds3TestN_sound hwf false v hv (ds3Chunk0_all T1 T2 T3 T4 false h v hv)).2 rfl hover

/-- Overshoot mass of the five-cell lists from the chunk sums of the per-list ceilings. -/
theorem ds3RMassK_five_le_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true)
    (N : ℕ) (hN : ds3RChunk0 T1 T2 T3 T4 68 105 = N) :
    ds3RMassK (ds3TableOf T1 T2 T3 T4) 5 ≤ (N : ℝ) / 10 ^ 30 := by
  rw [← hN]; exact ds3RMassK_five_le hwf

/-- Overshoot mass of the two-cell lists from the sum of the per-list ceilings. -/
theorem ds3RMassK_two_le_of_chunk {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true)
    (N : ℕ) (hN : ds3RChunk2 T1 T2 T3 T4 = N) :
    ds3RMassK (ds3TableOf T1 T2 T3 T4) 2 ≤ (N : ℝ) / 10 ^ 30 := by
  rw [← hN]; exact ds3RMassK_two_le hwf

/-- Total overshoot mass. -/
theorem ds3RMass_le_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true)
    (N2 N5 : ℕ) (h2 : ds3RChunk2 T1 T2 T3 T4 = N2) (h5 : ds3RChunk0 T1 T2 T3 T4 68 105 = N5) :
    ds3RMass (ds3TableOf T1 T2 T3 T4) ≤ ((N2 + N5 : ℕ) : ℝ) / 10 ^ 30 := by
  unfold ds3RMass
  have a := ds3RMassK_two_le_of_chunk hwf N2 h2
  have b := ds3RMassK_five_le_of_chunks hwf N5 h5
  push_cast
  rw [add_div]
  linarith

/-! ## The numerators of a stored table (for the mean certificates)

`ds3Num (ds3TableOf T1 T2 T3 T4) b` of a sorted eligible cell list is the clamped field
`ds3FieldVal f = min (f - 2^38) 10^9 - 5·10^8`, with `f` the field of the storage format. No
well-formedness is needed (the clamp makes the statement unconditional). -/

theorem ds3Num_single (T1 : ℕ) (T2 T3 T4 : List ℕ) (a : ℕ) (ha : 68 ≤ a) (ha' : a < 296) :
    ds3Num (ds3TableOf T1 T2 T3 T4) [a] = ds3FieldVal (ds3F1 T1 a) := by
  rw [ds3Num_sorted _ [a] (by simp) (by simpa using ha), if_pos (by simp; omega)]
  rfl

theorem ds3Num_pair (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b : ℕ) (ha : 68 ≤ a) (hab : a ≤ b)
    (hs : a + b < 296) :
    ds3Num (ds3TableOf T1 T2 T3 T4) [a, b] = ds3FieldVal (ds3F2 (ds3Nth T2 (a - 68)) b) := by
  rw [ds3Num_sorted _ [a, b] (by simpa using hab) (by simp; omega), if_pos (by simp; omega)]
  rfl

theorem ds3Num_triple (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b c : ℕ) (ha : 68 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hs : a + b + c < 296) :
    ds3Num (ds3TableOf T1 T2 T3 T4) [a, b, c] =
      ds3FieldVal (ds3F3 (ds3Nth T3 (a - 68)) (92 * (b - 68)) c) := by
  rw [ds3Num_sorted _ [a, b, c] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  rfl

theorem ds3Num_quad (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b c d : ℕ) (ha : 68 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hs : a + b + c + d < 296) :
    ds3Num (ds3TableOf T1 T2 T3 T4) [a, b, c, d] =
      ds3FieldVal (ds3F4 (ds3Nth T4 (a - 68)) (288 * (b - 68) + 24 * (c - 68)) d) := by
  rw [ds3Num_sorted _ [a, b, c, d] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  rfl

end Goldbach.DS3Sign
