import Goldbach.DoubleSieve2SignAuxMassTerm

/-!
# Double sieve 2 sign certificate (module S2-core): interfaces for the certificate shards

Storage format, evaluator and enumerator: `Goldbach/DoubleSieve2SignAuxCompute.lean` (namespace `Goldbach.DS2Sign`, no
imports, natural numbers only, kernel recursors). A data shard imports only that file and the words file: import
baseline 0.82 GB (with Mathlib 7.2 GB).

## Storage

A table is `T1 : ℕ`, `T2 T3 T4 : List ℕ`; the table is `ds2TableOf T1 T2 T3 T4 : DSTable`. Fields have 39 bits
(`ds2Dig T i = ⌊T / 2^(39 i)⌋ mod 2^39`); the field of an eligible sorted cell list `b` is `2^38 + 5·10^8 + τ b`; the
neutral field (entry `0`, and every slot that is not an eligible list) is `275377906944`. With `x = c - 44`:

* singles `[a]`: field `x_a` of `T1` (146 fields);
* pairs `[a,b]`: field `x_b` of the row `x_a` of `T2` (51 rows of 102 fields);
* triples `[a,b,c]`: field `58 x_b + x_c` of the row `x_a` of `T3` (20 rows of 1682 fields);
* quadruples `[a,b,c,d]`: field `98 x_b + 14 x_c + x_d` of the row `x_a` of `T4` (4 rows of 490 fields).

`ds2TableOf` clamps (`ds2FieldVal f = min (f - 2^38) 10^9 - 5·10^8`), so `ds2TableOK_of_storage` needs no data check.
The evaluator needs `ds2TabWF T1 T2 T3 T4 = true` (every slot of the layout in `[2^38, 2^38 + 10^9]`).
The certificate data files pack the table into `def tabM1 : Nat`, `tabM2 tabM3 tabM4 :
List Nat` (minorant) and `tabP1 … tabP4` (majorant) in `namespace Goldbach.DS2Sign`; the tables of the certificate are
`dsTau2Minus := ds2TableOf tabM1 tabM2 tabM3 tabM4` and `dsTau2Plus := ds2TableOf tabP1 tabP2 tabP3 tabP4`.

## What the certificate shards prove (by `decide +kernel`, in chunks, joined with the lemmas below)

Each shard: `set_option Elab.async false`; before each theorem `set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in`.
`plus = true` is the majorant, `T` stands for the four table arguments `T1 T2 T3 T4`.

* `ds2TabWF T = true`, one per table (under 1 s);
* `ds2Chunk0 T plus lo hi = true`: every valid list with first cell in `[lo, hi)` passes the test;
  `ds2Chunk1 T plus c1 lo hi = true`: first cell `c1`, second cell in `[lo, hi)` (use `c1 ≤ lo`);
  `ds2Chunk T plus c1 c2 lo hi = true`: first two cells `c1 ≤ c2`, third cell in `[lo, hi)` (use `c2 ≤ lo`; the two-label
  list `[c1, c2]` itself is tested iff `lo ≤ c2`). Joined by `ds2Chunk_join`, `ds2Chunk1_one`, `ds2Chunk1_join`,
  `ds2Chunk0_one`, `ds2Chunk0_join` (no order hypotheses) into `ds2Chunk0 T plus 44 336 = true`;
* `ds2RChunk T b1 lo hi = N`: five cells, the sum of the per-list ceilings (scale `10^30`) over the boxes with first cell `b1`
  and second cell in `[lo, hi)`; joined by `ds2RChunk_join` (`lo ≤ mid ≤ hi`), `ds2RChunk_top`
  (`ds2RChunk T b1 lo 336 = ds2RChunk T b1 lo ((335 - b1)/4 + 1)`), `ds2RChunk0_one` (`b < 68`), `ds2RChunk0_join` into
  `ds2RChunk0 T 44 68 = N5`; `ds2RChunk2 T = N2`: the two-cell boxes (`b1 + b2 = 335`), one chunk.

Then `ds2TableOK_of_storage`, `ds2SignPlus_of_chunks`, `ds2SignMinus_of_chunks`, `ds2RMassK_five_le_of_chunks`,
`ds2RMassK_two_le_of_chunk` and `ds2RMass_le_of_chunks` give the frozen statements; the evaluator alone is `ds2PolyFast_eq`.
Join and chunk equations have numeral arguments: write the joins as term proofs (`Eq.trans`, `congrArg₂`, `norm_num` on pure
numerals), never `rw` (a mismatched candidate makes the elaborator evaluate the chunk sums).
The shards, joins, and assembly are generated mechanically.
On the 11/84 witness: 583,338 valid lists, 13,899,444 visited marks per polarity; about 16 µs and 5–7 KB of
kernel memory per cost unit (visited marks + 8 per list; an overshoot box costs 35 more). The shard layout uses
101 sign chunks per polarity in 9 files (each at most 50 s and 1.9 GB peak RSS), 60 overshoot chunks in 5 files (each at most
62 s and 2.2 GB) and the assembly (3 s, 7.3 GB): all 25 files compile in 14 minutes.
-/

namespace Goldbach.DS2Sign

open Goldbach

/-- Every stored table satisfies `ds2TableOK` (the fields are clamped). -/
theorem ds2TableOK_of_storage (T1 : ℕ) (T2 T3 T4 : List ℕ) : ds2TableOK (ds2TableOf T1 T2 T3 T4) :=
  ds2TableOK_ds2TableOf T1 T2 T3 T4

/-- Sign certificate of the majorant from the chunk checks. -/
theorem ds2SignPlus_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true)
    (h : ds2Chunk0 T1 T2 T3 T4 true 44 336 = true) : ds2SignPlus (ds2TableOf T1 T2 T3 T4) := by
  intro v hv
  exact (ds2TestN_sound hwf true v hv (ds2Chunk0_all T1 T2 T3 T4 true h v hv)).1 rfl

/-- Sign certificate of the minorant from the chunk checks (lists of the overshoot shape are skipped). -/
theorem ds2SignMinus_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true)
    (h : ds2Chunk0 T1 T2 T3 T4 false 44 336 = true) : ds2SignMinus (ds2TableOf T1 T2 T3 T4) := by
  intro v hv hover
  exact (ds2TestN_sound hwf false v hv (ds2Chunk0_all T1 T2 T3 T4 false h v hv)).2 rfl hover

/-- Overshoot mass of the five-cell lists from the chunk sums of the per-list ceilings. -/
theorem ds2RMassK_five_le_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true)
    (N : ℕ) (hN : ds2RChunk0 T1 T2 T3 T4 44 68 = N) :
    ds2RMassK (ds2TableOf T1 T2 T3 T4) 5 ≤ (N : ℝ) / 10 ^ 30 := by
  rw [← hN]; exact ds2RMassK_five_le hwf

/-- Overshoot mass of the two-cell lists from the sum of the per-list ceilings. -/
theorem ds2RMassK_two_le_of_chunk {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true)
    (N : ℕ) (hN : ds2RChunk2 T1 T2 T3 T4 = N) :
    ds2RMassK (ds2TableOf T1 T2 T3 T4) 2 ≤ (N : ℝ) / 10 ^ 30 := by
  rw [← hN]; exact ds2RMassK_two_le hwf

/-- Total overshoot mass. -/
theorem ds2RMass_le_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true)
    (N2 N5 : ℕ) (h2 : ds2RChunk2 T1 T2 T3 T4 = N2) (h5 : ds2RChunk0 T1 T2 T3 T4 44 68 = N5) :
    ds2RMass (ds2TableOf T1 T2 T3 T4) ≤ ((N2 + N5 : ℕ) : ℝ) / 10 ^ 30 := by
  unfold ds2RMass
  have a := ds2RMassK_two_le_of_chunk hwf N2 h2
  have b := ds2RMassK_five_le_of_chunks hwf N5 h5
  push_cast
  rw [add_div]
  linarith

/-! ## The numerators of a stored table (for the mean certificates)

`ds2Num (ds2TableOf T1 T2 T3 T4) b` of a sorted eligible cell list is the clamped field
`ds2FieldVal f = min (f - 2^38) 10^9 - 5·10^8`, with `f` the field of the storage format. No
well-formedness is needed (the clamp makes the statement unconditional). -/

theorem ds2Num_single (T1 : ℕ) (T2 T3 T4 : List ℕ) (a : ℕ) (ha : 44 ≤ a) (ha' : a < 190) :
    ds2Num (ds2TableOf T1 T2 T3 T4) [a] = ds2FieldVal (ds2F1 T1 a) := by
  rw [ds2Num_sorted _ [a] (by simp) (by simpa using ha), if_pos (by simp; omega)]
  rfl

theorem ds2Num_pair (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b : ℕ) (ha : 44 ≤ a) (hab : a ≤ b)
    (hs : a + b < 190) :
    ds2Num (ds2TableOf T1 T2 T3 T4) [a, b] = ds2FieldVal (ds2F2 (ds2Nth T2 (a - 44)) b) := by
  rw [ds2Num_sorted _ [a, b] (by simpa using hab) (by simp; omega), if_pos (by simp; omega)]
  rfl

theorem ds2Num_triple (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b c : ℕ) (ha : 44 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hs : a + b + c < 190) :
    ds2Num (ds2TableOf T1 T2 T3 T4) [a, b, c] =
      ds2FieldVal (ds2F3 (ds2Nth T3 (a - 44)) (58 * (b - 44)) c) := by
  rw [ds2Num_sorted _ [a, b, c] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  rfl

theorem ds2Num_quad (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b c d : ℕ) (ha : 44 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hs : a + b + c + d < 190) :
    ds2Num (ds2TableOf T1 T2 T3 T4) [a, b, c, d] =
      ds2FieldVal (ds2F4 (ds2Nth T4 (a - 44)) (98 * (b - 44) + 14 * (c - 44)) d) := by
  rw [ds2Num_sorted _ [a, b, c, d] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  rfl

end Goldbach.DS2Sign
