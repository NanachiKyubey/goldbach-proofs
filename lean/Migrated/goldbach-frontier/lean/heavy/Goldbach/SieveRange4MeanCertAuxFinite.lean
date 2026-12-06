import Goldbach.SieveRange4MeanCertAuxData

namespace Goldbach.SieveRange4MeanCert

/-- One step of the recurrence of `sr4GridOK`. -/
def gridStep (i : ℕ) : Bool :=
  let j := i - 2288
  decide (gridValue i = gridValue (i-1) +
    (j * gridValue (j-1) + (j-1) * gridValue j) / (2*j*(j-1)))

theorem rangeCheck {p : ℕ → Bool} {lo count i : ℕ}
    (h : (List.range' lo count).all p = true) (hlo : lo ≤ i) (hhi : i < lo + count) :
    p i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hlo, hhi⟩)

/-! ### Chunks of the frozen box enumeration

`sr4Boxes k 143 571` lists the sorted boxes with `k` labels by their outermost coordinate `b1`.
A chunk is a range of `b1` (`boxChunk`), or, for the triples with a large `b1`, the range of the second
coordinate `b2` inside one `b1` (`tripleChunk`).  The inner lists retain their original order and
bounds, so the chunks are literal sublists of `sr4MarkBoxes`. -/

/-- Boxes with `k` labels whose outermost coordinate lies in `[lo, lo+count)`. -/
def boxChunk (k lo count : ℕ) : List (List ℕ) :=
  (List.range' lo count).flatMap fun b =>
    (sr4Boxes (k-1) b (571-b)).map (b :: ·)

/-- The part `[b2, b3]` of `sr4Boxes 2 b1 (571 - b1)` with `b2` in `[lo, lo+count)`. -/
def pairBoxes (b1 lo count : ℕ) : List (List ℕ) :=
  (List.range' lo count).flatMap fun b2 =>
    (sr4Boxes 1 b2 (571 - b1 - b2)).map (b2 :: ·)

/-- Triples with first coordinate `b1` and second coordinate in `[lo, lo+count)`. -/
def tripleChunk (b1 lo count : ℕ) : List (List ℕ) :=
  (pairBoxes b1 lo count).map (b1 :: ·)

theorem boxChunk_append (k lo n m : ℕ) :
    boxChunk k lo (n+m) = boxChunk k lo n ++ boxChunk k (lo+n) m := by
  unfold boxChunk
  rw [← List.range'_append_1 (s := lo) (m := n) (n := m), List.flatMap_append]

theorem pairBoxes_append (b1 lo n m : ℕ) :
    pairBoxes b1 lo (n+m) = pairBoxes b1 lo n ++ pairBoxes b1 (lo+n) m := by
  unfold pairBoxes
  rw [← List.range'_append_1 (s := lo) (m := n) (n := m), List.flatMap_append]

theorem tripleChunk_append (b1 lo n m : ℕ) :
    tripleChunk b1 lo (n+m) = tripleChunk b1 lo n ++ tripleChunk b1 (lo+n) m := by
  unfold tripleChunk
  rw [pairBoxes_append, List.map_append]

/-- A one-element range of triples is the union of the second-coordinate chunks. -/
theorem boxChunk_three_one (b1 : ℕ) :
    boxChunk 3 b1 1 = tripleChunk b1 b1 ((571 - b1)/2 + 1 - b1) := by
  simp only [boxChunk, tripleChunk, pairBoxes, List.range'_one, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rfl

/-! ### The three certified sums over a list of boxes -/

/-- (midpoint terms of the cube boxes, error terms of the cube boxes, simplex terms of the
simplex boxes); the 1,728 triples with `Σ b = 570` are both cube and simplex boxes. -/
def listSums (L : List (List ℕ)) : ℤ × ℕ × ℤ :=
  let cube := L.filter sr4CubeBox
  let simp := L.filter sr4SimplexBox
  ((cube.map (sr4MidTerm gridValue)).sum, (cube.map sr4ErrorTerm).sum,
    (simp.map (sr4SimplexTerm gridValue)).sum)

def addSums (a b : ℤ × ℕ × ℤ) : ℤ × ℕ × ℤ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

theorem listSums_append (L M : List (List ℕ)) :
    listSums (L ++ M) = addSums (listSums L) (listSums M) := by
  simp only [listSums, List.filter_append, List.map_append, List.sum_append, addSums]

def rangeSums (k lo count : ℕ) : ℤ × ℕ × ℤ := listSums (boxChunk k lo count)

def tripleSums (b1 lo count : ℕ) : ℤ × ℕ × ℤ := listSums (tripleChunk b1 lo count)

theorem rangeSums_append (k lo n m : ℕ) :
    rangeSums k lo (n+m) = addSums (rangeSums k lo n) (rangeSums k (lo+n) m) := by
  unfold rangeSums
  rw [boxChunk_append, listSums_append]

theorem tripleSums_append (b1 lo n m : ℕ) :
    tripleSums b1 lo (n+m) = addSums (tripleSums b1 lo n) (tripleSums b1 (lo+n) m) := by
  unfold tripleSums
  rw [tripleChunk_append, listSums_append]

def chunkSums (k lo : ℕ) : List ℕ → ℤ × ℕ × ℤ
  | [] => (0, 0, 0)
  | n :: ns => addSums (rangeSums k lo n) (chunkSums k (lo+n) ns)

def tripleChunkSums (b1 lo : ℕ) : List ℕ → ℤ × ℕ × ℤ
  | [] => (0, 0, 0)
  | n :: ns => addSums (tripleSums b1 lo n) (tripleChunkSums b1 (lo+n) ns)

theorem rangeSums_chunks (k lo : ℕ) (sizes : List ℕ) :
    rangeSums k lo sizes.sum = chunkSums k lo sizes := by
  induction sizes generalizing lo with
  | nil => rfl
  | cons n sizes ih => rw [List.sum_cons, rangeSums_append, chunkSums, ih]

theorem tripleSums_chunks (b1 lo : ℕ) (sizes : List ℕ) :
    tripleSums b1 lo sizes.sum = tripleChunkSums b1 lo sizes := by
  induction sizes generalizing lo with
  | nil => rfl
  | cons n sizes ih => rw [List.sum_cons, tripleSums_append, tripleChunkSums, ih]

theorem rangeSums_chunks' (k lo n : ℕ) (sizes : List ℕ) (h : sizes.sum = n) :
    rangeSums k lo n = chunkSums k lo sizes := by
  subst h
  exact rangeSums_chunks k lo sizes

theorem tripleSums_chunks' (b1 lo n : ℕ) (sizes : List ℕ) (h : sizes.sum = n) :
    tripleSums b1 lo n = tripleChunkSums b1 lo sizes := by
  subst h
  exact tripleSums_chunks b1 lo sizes

theorem rangeSums_three_one (b1 n : ℕ) (h : (571 - b1)/2 + 1 - b1 = n) :
    rangeSums 3 b1 1 = tripleSums b1 b1 n := by
  subst h
  unfold rangeSums tripleSums
  rw [boxChunk_three_one]

end Goldbach.SieveRange4MeanCert
