import Goldbach.SieveRange4SignAuxTableData
import Goldbach.SieveRange3SignAuxPackedData

/-!
# Stage 4 sign certificate: block enumeration and the packed test (definitions)

A *block* `(m, c, r)` is an ordered composition `m` of the number of prime factors, a nondecreasing
list `c` of coarse cells (cell `b = 143 + 8 c + e`, residue `e < 8`) and `r = 1001 - Σ m_i (143 + 8 c_i)`.
`signTest4 m c r` is the packed check of all residue vectors `e` with `r - n_f < Σ m_i e_i < r`.

Per mark (sublist of at most three labels) the lane digit is `80000 + sr4MarkValue`: the broadcast
tile digit if the mark is *sure*, `80000` if it is *absent*, `max(tile digit, 80000)` if it *straddles*.
Statuses are threshold tests on the lane sums `E = Σ_{i ∈ mark} e_i` and `V' = Σ_i (m_i - [i ∈ mark]) e_i`
(`geMask`, `spread`, `markWord`).
-/

namespace Goldbach.SieveRange4Sign

open Goldbach.SieveRange3Sign
  (digit radix residues copies insertAxis select axes markedAxes liftFrom units weightedDigits
    activeMask compositions)

/-- High bit of lane `i` is set iff digit `i` of `sums` is at least `q`
(all digits of `sums` below `2^23`, `q ≤ 2^23`). -/
def geMask (U sums q : ℕ) : ℕ := (sums + (2^23 - q) * U) &&& (U <<< 23)

/-- Spread the high bit of each lane over the whole 24-bit lane. -/
def spread (U m : ℕ) : ℕ := ((m &&& (U <<< 23)) >>> 23) * (2^24 - 1)

/-- Contribution word of one mark. `T` is the broadcast tile word, `E` and `V` the lane sums
`E_a` and `V'_a`, `C` the coarse cell weight of the mark, `j` its size, `n` the number of prime
factors and `r` the remainder of the block.
Sure: `E + C + j ≤ 572` or `r + C ≤ 572 + V`. Absent (and not sure): `572 ≤ C + E` or
`572 + n + V ≤ r + C + j`. -/
def markWord (U T E V C j n r : ℕ) : ℕ :=
  let all := U <<< 23
  let sure := (all ^^^ geMask U E (573 - j - C)) ||| geMask U V (r + C - 572)
  let gone := geMask U E (572 - C) ||| (all ^^^ geMask U V (r + C + j + 1 - (572 + n)))
  let take := sure ||| (geMask U T 80000 &&& (all ^^^ gone))
  (T &&& spread U take) + ((80000 * U) &&& spread U (all ^^^ take))

/-- A verified upper bound of `80000 + sr4MarkValue` over all lanes of a mark with coarse cells `c`:
the tile cap if the mark is sure in every lane, else the cap or `80000`. -/
def markCap (c : List ℕ) : ℕ :=
  if (c.map fun x => 143 + 8 * x).sum + 8 * c.length ≤ 572 then tileCap4 c
  else max (tileCap4 c) 80000

/-- The scalar fast path: the sum of the mark caps already gives `-2`. -/
def capsPass (c : List ℕ) : Bool :=
  let marks := markedAxes c.length
  (marks.map fun a => markCap (select a c)).sum ≤ 80000 * marks.length - 10002

def packedTest (m c : List ℕ) (r : ℕ) : Bool :=
  let marks := markedAxes c.length
  let target := 80000 * marks.length - 10002
  let U := units c.length
  let n := m.sum
  let words := marks.map fun a =>
    let cs := select a c
    markWord U (liftFrom 0 a (sr4Tile cs)) (weightedDigits (a.map Bool.toNat))
      (weightedDigits ((m.zip a).map fun p => p.1 - p.2.toNat))
      (cs.map fun x => 143 + 8 * x).sum cs.length n r
  let word := (2^23 - 1 - target) * U + words.sum
  (word &&& activeMask n r U (weightedDigits m)) == 0

def signTest4 (m c : List ℕ) (r : ℕ) : Bool :=
  capsPass c || packedTest m c r

/-- Coarse blocks of a composition `m`: coarse cells (nondecreasing; at least 17 if repeated)
with `Σ m_i (143 + 8 c_i) < 1001 < Σ m_i (143 + 8 c_i) + 8 n` and the remainder `r`. -/
def blocksFrom4 (n : ℕ) : List ℕ → ℕ → ℕ → List (List ℕ × ℕ)
  | [], used, _ =>
    if used < 1001 && 1001 < used + 8 * n then [([], 1001 - used)] else []
  | m :: ms, used, lo =>
    let remaining := m + ms.sum
    let first := max lo (if 1 < m then 17 else 0)
    if 1001 ≤ used + 143 * remaining then [] else
      let last := (1000 - used - 143 * remaining) / (8 * remaining)
      (List.range' first (last + 1 - first)).flatMap fun a =>
        (blocksFrom4 n ms (used + (143 + 8 * a) * m) a).map fun (bs, r) => (a :: bs, r)

def signBlocks4 (n : ℕ) : List (List ℕ × List ℕ × ℕ) :=
  (compositions n).flatMap fun m =>
    if 2 ≤ m.length then (blocksFrom4 n m 0 0).map (m, ·) else []

/-- Shard of the sign check: blocks `start, ..., start + count - 1` of `signBlocks4 n`. -/
def signRange4 (n start count : ℕ) : Bool :=
  (((signBlocks4 n).drop start).take count).all fun (m, c, r) => signTest4 m c r

theorem sign_join4 (n start a b : ℕ) (ha : signRange4 n start a = true)
    (hb : signRange4 n (start + a) b = true) : signRange4 n start (a + b) = true := by
  unfold signRange4 at *
  rw [List.take_add, List.drop_drop, List.all_append, ha, hb]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Number of blocks for `n = 2, ..., 6` prime factors. -/
theorem signCounts4 :
    (signBlocks4 2).length = 90 ∧ (signBlocks4 3).length = 1389 ∧
    (signBlocks4 4).length = 5210 ∧ (signBlocks4 5).length = 4628 ∧
    (signBlocks4 6).length = 628 := by
  decide +kernel

end Goldbach.SieveRange4Sign
