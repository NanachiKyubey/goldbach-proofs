import Goldbach.DoubleSieve6ChambersPacket

/-! Small exact checks can certify successive slices of a large chamber. -/

namespace Goldbach.DS6.Finite

def sliceAll {α : Type} (xs : List α) (f : α → Bool) (start width : ℕ) : Bool :=
  ((xs.drop start).take width).all f

def sliceLedger {α : Type} (xs : List α) (f : α → Bool) (start : ℕ) : List ℕ → Bool
  | [] => decide (xs.length ≤ start)
  | width :: more => sliceAll xs f start width && sliceLedger xs f (start + width) more

theorem sliceLedger_sound {α : Type} {xs : List α} {f : α → Bool} {start : ℕ} {sizes : List ℕ}
    (h : sliceLedger xs f start sizes = true) : (xs.drop start).all f = true := by
  induction sizes generalizing start with
  | nil =>
    simp only [sliceLedger, decide_eq_true_eq] at h
    simp [List.drop_of_length_le h]
  | cons width more ih =>
    simp only [sliceLedger, Bool.and_eq_true] at h
    have htail := ih h.2
    rw [← List.drop_drop] at htail
    simpa only [sliceAll, ← List.all_append, List.take_append_drop] using (Bool.and_eq_true_iff.mpr ⟨h.1, htail⟩)

def ChamberPacket.vertexTest {n : ℕ} (C : ChamberPacket n) (g : Grid) (v : Point (n+1)) : Bool :=
  v.sortedCheck g && v.chamberCheck C.geometry.sample g

def ChamberPacket.miscTest {n : ℕ} (C : ChamberPacket n) (g : Grid) : Bool :=
  C.geometry.faces.all (fun f => (List.finRange (n+1)).all fun j => decide (f j < C.geometry.vertices.length)) &&
    decide (C.masses.length = C.geometry.faces.length) && decide (C.signature = C.geometry.sample.signatureNumber g)

def ChamberPacket.pairTests {n : ℕ} (C : ChamberPacket n) (i : ℕ) : Bool :=
  (List.range C.geometry.faces.length).all fun j =>
    if i < j then
      match C.geometry.planes[C.groupIndex i j]? with
      | none => false
      | some G => decide (i ∈ G.left ∧ j ∈ G.right)
    else true

def ChamberPacket.massTest {n : ℕ} (C : ChamberPacket n) (g : Grid) (orders : List ℕ) (i : Fin C.masses.length) : Bool :=
  let row := C.masses[i.val].row
  row.input.shapeCheck (n+1) && row.input.volumeCheck n &&
    row.input.matchCheck (C.geometry.simplex i.val) g && decide (row.order ∈ orders)

/-- Reassemble the original packet check from already verified slices. -/
theorem ChamberPacket.check_of_slices {n : ℕ} {C : ChamberPacket n} {g : Grid} {orders : List ℕ} {vs ps pairs ms : List ℕ}
    (hM : C.miscTest g = true)
    (hV : sliceLedger C.geometry.vertices (C.vertexTest g) 0 vs = true)
    (hP : sliceLedger C.geometry.planes (·.check C.geometry) 0 ps = true)
    (hC : sliceLedger (List.range C.geometry.faces.length) C.pairTests 0 pairs = true)
    (hR : sliceLedger (List.finRange C.masses.length) (C.massTest g orders) 0 ms = true) : C.check g orders = true := by
  simp only [ChamberPacket.check, ChamberCode.vertexCheck, ChamberCode.coverCheck, Bool.and_eq_true]
  simp only [ChamberPacket.miscTest, Bool.and_eq_true] at hM
  exact ⟨⟨⟨⟨⟨⟨sliceLedger_sound hV, hM.1.1⟩, sliceLedger_sound hP⟩, sliceLedger_sound hC⟩, hM.1.2⟩,
    hM.2⟩, sliceLedger_sound hR⟩

end Goldbach.DS6.Finite
