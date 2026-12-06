import Goldbach.DoubleSieve6ChambersSeparate

/-! Within one chamber, a plane may separate many simplices. Its closed
side checks are performed once per incident vertex. -/

namespace Goldbach.DS6.Finite

open MeasureTheory

structure PlaneGroup (n : ℕ) where
  plane : Separator n
  left : List ℕ
  right : List ℕ

structure ChamberCode (n : ℕ) where
  sample : Point (n + 1)
  vertices : List (Point (n + 1))
  faces : List (Fin (n + 1) → ℕ)
  planes : List (PlaneGroup n)

def ChamberCode.simplex {n : ℕ} (C : ChamberCode n) (i : ℕ) : Simplex n :=
  fun j => C.vertices.getD (C.faces.getD i (fun _ => 0) j) ⟨fun _ => 0, 0⟩

def ChamberCode.vertexCheck {n : ℕ} (C : ChamberCode n) (g : Grid) : Bool :=
  C.vertices.all (fun v => v.sortedCheck g && v.chamberCheck C.sample g) &&
    C.faces.all (fun f => (List.finRange (n+1)).all fun j => decide (f j < C.vertices.length))

def ChamberCode.faceVertices {n : ℕ} (C : ChamberCode n) (ids : List ℕ) : List ℕ :=
  (ids.flatMap fun i => (List.finRange (n+1)).map (C.faces.getD i (fun _ => 0))).eraseDups

def PlaneGroup.check {n : ℕ} (G : PlaneGroup n) (C : ChamberCode n) : Bool :=
  (List.finRange n).any (fun i => decide ((G.plane.coeff i).pos ≠ (G.plane.coeff i).neg)) &&
    (C.faceVertices G.left).all (fun j => G.plane.pointCheck (C.vertices.getD j ⟨fun _ => 0, 0⟩) true) &&
    (C.faceVertices G.right).all (fun j => G.plane.pointCheck (C.vertices.getD j ⟨fun _ => 0, 0⟩) false)

/-- Use a table of group indices to check that every unordered pair is
accounted for. The plane's left and right lists determine its orientation. -/
def ChamberCode.coverCheck {n : ℕ} (C : ChamberCode n) (assign : ℕ → ℕ → ℕ) : Bool :=
  (List.range C.faces.length).all (fun i => (List.range C.faces.length).all fun j =>
    if i < j then
      match C.planes[assign i j]? with
      | none => false
      | some G => decide (i ∈ G.left ∧ j ∈ G.right)
    else true)

theorem ChamberCode.cuts_sound {n : ℕ} {C : ChamberCode n} {g : Grid}
    (h : C.vertexCheck g = true) (i : Fin C.faces.length) :
    (C.simplex i.val).chamberCheck C.sample g = true := by
  simp only [ChamberCode.vertexCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq] at h
  apply List.all_eq_true.mpr
  intro j _
  have hf := h.2 C.faces[i.val] (List.getElem_mem _) j
  have hf' : C.faces.getD i.val (fun _ => 0) j < C.vertices.length := by
    simpa only [List.getD_eq_getElem _ _ i.isLt] using hf
  unfold ChamberCode.simplex
  rw [List.getD_eq_getElem _ _ hf']
  have hh := h.1 C.vertices[(C.faces.getD i.val (fun _ => 0)) j] (List.getElem_mem _)
  simp only [Bool.and_eq_true]
  exact hh

private theorem faceVertex_mem {n : ℕ} {C : ChamberCode n} {ids : List ℕ} {i : ℕ}
    (h : i ∈ ids) (j : Fin (n+1)) : C.faces.getD i (fun _ => 0) j ∈ C.faceVertices ids := by
  simp only [ChamberCode.faceVertices, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  exact ⟨i, h, j, List.mem_finRange _, rfl⟩

theorem PlaneGroup.check_sound {n : ℕ} {G : PlaneGroup n} {C : ChamberCode n}
    (h : G.check C = true) {i j : ℕ} (hi : i ∈ G.left) (hj : j ∈ G.right) :
    G.plane.check (C.simplex i) (C.simplex j) = true := by
  simp only [PlaneGroup.check, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Separator.check, Bool.and_eq_true]
  refine ⟨h.1.1, List.all_eq_true.mpr fun l _ => ?_⟩
  simp only [Bool.and_eq_true, ChamberCode.simplex]
  exact ⟨h.1.2 _ (faceVertex_mem hi l), h.2 _ (faceVertex_mem hj l)⟩

theorem ChamberCode.localDisjoint {n : ℕ} {C : ChamberCode n} {g : Grid} {t : ℚ}
    (hg : g.Valid t) (hv : C.vertexCheck g = true) (hplanes : C.planes.all (·.check C) = true)
    (assign : ℕ → ℕ → ℕ) (hc : C.coverCheck assign = true) :
    Pairwise (fun (i j : Fin C.faces.length) => AEDisjoint volume ((C.simplex i.val).hull g) ((C.simplex j.val).hull g)) := by
  have denPos (i : Fin C.faces.length) (l : Fin (n+1)) : 0 < (C.simplex i.val l).den := by
    have h := List.all_eq_true.mp (C.cuts_sound hv i) l (List.mem_finRange _)
    simp only [Bool.and_eq_true, Point.sortedCheck, decide_eq_true_eq, List.all_eq_true] at h
    exact h.1.1.1.1
  have oneSide (i j : Fin C.faces.length) (hij : i < j) :
      AEDisjoint volume ((C.simplex i.val).hull g) ((C.simplex j.val).hull g) := by
    unfold ChamberCode.coverCheck at hc
    have h₁ := List.all_eq_true.mp (List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt))
      j.val (List.mem_range.mpr j.isLt)
    rw [if_pos (show i.val < j.val from hij)] at h₁
    cases hp : C.planes[assign i.val j.val]? with
    | none => simp [hp] at h₁
    | some G =>
      rw [hp] at h₁
      simp only [decide_eq_true_eq] at h₁
      have hm : G ∈ C.planes := List.mem_of_getElem? hp
      exact G.plane.aedisjoint_of_check hg.denominator_pos (denPos i) (denPos j)
        (G.check_sound (List.all_eq_true.mp hplanes _ hm) h₁.1 h₁.2)
  intro i j hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact oneSide i j h
  · exact (oneSide j i h).symm

end Goldbach.DS6.Finite
