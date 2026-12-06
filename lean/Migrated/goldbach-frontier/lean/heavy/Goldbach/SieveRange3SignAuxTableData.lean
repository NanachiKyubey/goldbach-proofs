import Goldbach.SieveRange3Defs

namespace Goldbach.SieveRange3Sign

def digit (word lane : ℕ) : ℕ := (word >>> (24 * lane)) % 2^24

def radix (e : List ℕ) : ℕ := e.foldr (fun v j => v + 8 * j) 0

def residues : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, i => i % 8 :: residues d (i / 8)

def cells (c e : List ℕ) : List ℕ :=
  List.zipWith (fun a v => 138 + 8 * a + v) c e

def coarseCell (b : ℕ) : ℕ := (b - 138) / 8

def residueCell (b : ℕ) : ℕ := (b - 138) % 8

def coarseOfKey (k : ℕ) : List ℕ :=
  match k / 64^3 with
  | 1 => [k / 64^2 % 64]
  | 2 => [k / 64^2 % 64, k / 64 % 64]
  | 3 => [k / 64^2 % 64, k / 64 % 64, k % 64]
  | _ => []

def treeRows : SR3TileTree → List (ℕ × ℕ)
  | .empty => []
  | .branch l k w r => treeRows l ++ (k, w) :: treeRows r

def tableRows : List (ℕ × ℕ) := treeRows sr3Table

/- Elaboration proposes caps from the same file used in the frozen definition.
The row checks below compare the caps to the digits of the actual Lean tree. -/
elab "sr3CapLiterals%" : term => do
  let src := include_str "../../Goldbach/Assets/sr3-tiles.hex"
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

def capTree : SR3TileTree := sr3CapLiterals%

def tileCap (c : List ℕ) : ℕ :=
  let cap := if c.all (· ≤ 51) then capTree.get (sr3Key c) else 0
  if cap = 0 then 40000 else cap

def rowOK (row : ℕ × ℕ) : Bool :=
  let c := coarseOfKey row.1
  let cap := tileCap c
  (List.range (8^c.length)).all fun i =>
    let v := digit row.2 i
    let b := sr3Sort (cells c (residues c.length i))
    let expected := if sr3Eligible b then digit row.2 (sr3Lane b) else 40000
    v ≤ 80000 && v ≤ cap && v == expected

def layoutRange (start count : ℕ) : Bool :=
  ((tableRows.drop start).take count).all rowOK

end Goldbach.SieveRange3Sign
