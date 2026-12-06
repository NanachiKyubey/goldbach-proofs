import Goldbach.SieveRange3SignAuxTableData

namespace Goldbach.SieveRange3Sign

/-- Repeat a bit pattern by doubling the number of copies at each step. -/
def copies (v stride : ℕ) : ℕ → ℕ
  | 0 => v
  | n + 1 =>
    let prev := copies v stride n
    prev ||| (prev <<< (stride * 2^n))

def upperHalf (v width parents : ℕ) : ℕ :=
  v &&& copies (((1 <<< width) - 1) <<< width) (16 * width) parents

/-- Split each live parent chunk into two. Move the upper half by seven
child widths to leave seven free slots after each live child. -/
def stretch (stride : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | n + 1, parents, v =>
    let width := stride * 2^n
    let hi := upperHalf v width parents
    stretch stride n (parents + 1) ((v ^^^ hi) ||| (hi <<< (7 * width)))

def insertChunks (stride bits word : ℕ) : ℕ :=
  let compact := word % 2^(stride * 2^bits)
  copies (stretch stride bits 0 compact) stride 3

def insertAxis (before after word : ℕ) : ℕ :=
  insertChunks (24 * 8^before) (3 * after) word

def select {α : Type} : List Bool → List α → List α
  | a :: as, x :: xs => if a then x :: select as xs else select as xs
  | _, _ => []

def axes : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (axes d).flatMap fun a => [false :: a, true :: a]

def markedAxes (d : ℕ) : List (List Bool) :=
  (axes d).filter fun a => 1 ≤ a.count true && a.count true ≤ 3

/-- Broadcast across omitted axes in increasing order. -/
def liftFrom : ℕ → List Bool → ℕ → ℕ
  | _, [], word => word
  | before, true :: a, word => liftFrom (before + 1) a word
  | before, false :: a, word =>
    liftFrom (before + 1) a (insertAxis before (a.count true) word)

def units (d : ℕ) : ℕ := copies 1 24 (3 * d)

def axisDigits : ℕ := ((List.range 8).map fun i => i <<< (24 * i)).sum

def weightedDigits : List ℕ → ℕ
  | [] => 0
  | m :: ms =>
    let first := liftFrom 0 (true :: List.replicate ms.length false) axisDigits
    m * first + insertAxis 0 ms.length (weightedDigits ms)

def activeMask (n r units sums : ℕ) : ℕ :=
  let all := units <<< 23
  let low := r + 1 - n
  let atLeast q := (sums + (2^23 - q) * units) &&& all
  atLeast low &&& (all ^^^ atLeast r)

def signTest (m c : List ℕ) (r : ℕ) : Bool :=
  let marks := markedAxes c.length
  let target := 40000 * marks.length - 10002
  let caps := (marks.map fun a => tileCap (select a c)).sum
  if caps ≤ target then true else
    let all := units c.length
    let weights := (marks.map fun a => liftFrom 0 a (sr3Tile (select a c))).sum
    let word := (2^23 - 1 - target) * all + weights
    (word &&& activeMask m.sum r all (weightedDigits m)) == 0

def compositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (compositions n).flatMap fun
    | [] => [[1]]
    | m :: ms => [1 :: m :: ms, (m + 1) :: ms]

def blocksFrom (n : ℕ) : List ℕ → ℕ → ℕ → List (List ℕ × ℕ)
  | [], used, _ =>
    if used < 960 && 960 < used + 8 * n then [([], 960 - used)] else []
  | m :: ms, used, lo =>
    let remaining := m + ms.sum
    let first := max lo (if 1 < m then 17 else 0)
    if 960 ≤ used + 138 * remaining then [] else
      let last := (959 - used - 138 * remaining) / (8 * remaining)
      (List.range' first (last + 1 - first)).flatMap fun a =>
        (blocksFrom n ms (used + (138 + 8 * a) * m) a).map fun (bs, r) => (a :: bs, r)

def signBlocks (n : ℕ) : List (List ℕ × List ℕ × ℕ) :=
  (compositions n).flatMap fun m =>
    if 2 ≤ m.length then (blocksFrom n m 0 0).map (m, ·) else []

def signRange (n start count : ℕ) : Bool :=
  (((signBlocks n).drop start).take count).all fun (m, c, r) => signTest m c r

end Goldbach.SieveRange3Sign
