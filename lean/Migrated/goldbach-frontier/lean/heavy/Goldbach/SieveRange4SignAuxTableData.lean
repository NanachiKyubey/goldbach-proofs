import Goldbach.SieveRange4Defs
import Goldbach.SieveRange3SignAuxTableData

/-!
# Stage 4 sign certificate: the layout check (definitions)

Stage 3 (`SieveRange3SignAuxTableData`) with the stage-4 constants: base cell 143, tile bias 80000
(so every digit of a tile lies in `[0, 160000]`), coarse cutoff 53, 633 tiles.
The generic digit machinery (`digit`, `radix`, `residues`, `coarseOfKey`, `treeRows`) is the stage-3 one.
-/

namespace Goldbach.SieveRange4Sign

open Goldbach.SieveRange3Sign (digit radix residues coarseOfKey treeRows)

/-- Cells of a coarse tuple `c` and a residue tuple `e`. -/
def cells4 (c e : List ℕ) : List ℕ :=
  List.zipWith (fun a v => 143 + 8 * a + v) c e

def coarseCell4 (b : ℕ) : ℕ := (b - 143) / 8

def residueCell4 (b : ℕ) : ℕ := (b - 143) % 8

def tableRows4 : List (ℕ × ℕ) := treeRows sr4Table

/- Elaboration proposes caps from the same file used in the frozen definition.
The row checks below compare the caps to the digits of the actual Lean tree. -/
elab "sr4CapLiterals%" : term => do
  let src := include_str "../../Goldbach/Assets/sr4-tiles.hex"
  let mut rows : Array (ℕ × ℕ) := #[]
  for line in src.splitOn "\n" do
    if !line.isEmpty then
      let [a, b] := line.splitOn " " | throwError "invalid tile row"
      let some k := a.toNat? | throwError "invalid tile key"
      let some w := Lean.Syntax.decodeNatLitVal? ("0x" ++ b) | throwError "invalid tile word"
      let d := k / 64^3
      if d < 1 || 3 < d then throwError "invalid tile arity"
      let mut hi := 0
      for i in [:8^d] do
        hi := max hi (digit w i)
      rows := rows.push (k, hi)
  let rec tree (lo hi : ℕ) : ℕ → SR3TileTree
    | 0 => .empty
    | fuel + 1 =>
      if lo ≥ hi then .empty else
      let mid := (lo + hi) / 2
      let (k, v) := rows[mid]!
      .branch (tree lo mid fuel) k v (tree (mid + 1) hi fuel)
  return Lean.toExpr (tree 0 rows.size (rows.size + 1))

def capTree4 : SR3TileTree := sr4CapLiterals%

/-- A verified upper bound of the digits of a tile (`80000` for a missing, constant tile). -/
def tileCap4 (c : List ℕ) : ℕ :=
  let cap := if c.all (· ≤ 53) then capTree4.get (sr3Key c) else 0
  if cap = 0 then 80000 else cap

/-- One tile: every digit is at most `160000 = 2 · 80000`, at most the cap, and equals its
sorted, eligibility-guarded value (neutral `80000` outside the table). -/
def rowOK4 (row : ℕ × ℕ) : Bool :=
  let c := coarseOfKey row.1
  let cap := tileCap4 c
  (List.range (8^c.length)).all fun i =>
    let v := digit row.2 i
    let b := sr3Sort (cells4 c (residues c.length i))
    let expected := if sr4Eligible b then digit row.2 (sr4Lane b) else 80000
    v ≤ 160000 && v ≤ cap && v == expected

/-- Shard of the layout check: tiles `start, ..., start + count - 1` of the sorted tile list. -/
def layoutRange4 (start count : ℕ) : Bool :=
  ((tableRows4.drop start).take count).all rowOK4

theorem layout_join4 (start a b : ℕ) (ha : layoutRange4 start a = true)
    (hb : layoutRange4 (start + a) b = true) : layoutRange4 start (a + b) = true := by
  unfold layoutRange4 at *
  rw [List.take_add, List.drop_drop, List.all_append, ha, hb]
  rfl

set_option maxRecDepth 10000 in
theorem tableRows4_length : tableRows4.length = 633 := by decide +kernel

end Goldbach.SieveRange4Sign
