import Goldbach.SieveRange3MeanCertAuxData

namespace Goldbach.SieveRange3MeanCert

def gridStep (i : ℕ) : Bool :=
  let j := i - 2208
  decide (gridValue i = gridValue (i-1) +
    (j * gridValue (j-1) + (j-1) * gridValue j) / (2*j*(j-1)))

theorem rangeCheck {p : ℕ → Bool} {lo count i : ℕ}
    (h : (List.range' lo count).all p = true) (hlo : lo ≤ i) (hhi : i < lo + count) :
    p i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hlo, hhi⟩)

/-- A range in the outermost coordinate of the frozen box enumeration. The
inner lists retain their original order and bounds. -/
def boxChunk (k lo count : ℕ) : List (List ℕ) :=
  (List.range' lo count).flatMap fun b =>
    (sr3Boxes (k-1) b (549-(b+1))).map (b :: ·)

def rangeSums (k lo count : ℕ) : ℤ × ℕ :=
  let chunk := boxChunk k lo count
  ((chunk.map (sr3MidTerm gridValue)).sum, (chunk.map sr3ErrorTerm).sum)

def addSums (a b : ℤ × ℕ) : ℤ × ℕ := (a.1 + b.1, a.2 + b.2)

theorem rangeSums_append (k lo n m : ℕ) :
    rangeSums k lo (n+m) = addSums (rangeSums k lo n) (rangeSums k (lo+n) m) := by
  have h : boxChunk k lo (n+m) = boxChunk k lo n ++ boxChunk k (lo+n) m := by
    unfold boxChunk
    rw [← List.range'_append_1 (s := lo) (m := n) (n := m), List.flatMap_append]
  simp only [rangeSums, h, List.map_append, List.sum_append, addSums]

def chunkSums (k lo : ℕ) : List ℕ → ℤ × ℕ
  | [] => (0, 0)
  | n :: ns => addSums (rangeSums k lo n) (chunkSums k (lo+n) ns)

theorem rangeSums_chunks (k lo : ℕ) (sizes : List ℕ) :
    rangeSums k lo sizes.sum = chunkSums k lo sizes := by
  induction sizes generalizing lo with
  | nil => rfl
  | cons n sizes ih => rw [List.sum_cons, rangeSums_append, chunkSums, ih]

end Goldbach.SieveRange3MeanCert
