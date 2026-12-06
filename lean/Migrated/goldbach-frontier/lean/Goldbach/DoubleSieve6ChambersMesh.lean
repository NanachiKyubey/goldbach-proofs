import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Mass
import Goldbach.DoubleSieve6Finite

/-! Turn checked chamber, matching, volume and rule records into the
partition consumed by the signed mean and terminal-peak proofs. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory Set
open scoped Classical Function ENNReal

noncomputable section

theorem ChamberPacket.check_parts {n : ℕ} {C : ChamberPacket n} {g : Grid} {orders : List ℕ}
    (h : C.check g orders = true) :
    C.geometry.vertexCheck g = true ∧ C.geometry.planes.all (·.check C.geometry) = true ∧
    C.geometry.coverCheck C.groupIndex = true ∧ C.masses.length = C.geometry.faces.length ∧
    C.signature = C.geometry.sample.signatureNumber g ∧
    ∀ i : Fin C.masses.length, let row := C.masses[i.val].row
      row.input.shapeCheck (n+1) = true ∧ row.input.volumeCheck n = true ∧
        row.input.matchCheck (C.geometry.simplex i.val) g = true ∧ row.order ∈ orders := by
  simp only [ChamberPacket.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies] at h
  exact ⟨h.1.1.1.1.1, List.all_eq_true.mpr h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2,
    fun i => ⟨(h.2 i).1.1.1, (h.2 i).1.1.2, (h.2 i).1.2, (h.2 i).2⟩⟩

theorem ChamberPacket.cuts {n : ℕ} {C : ChamberPacket n} {g : Grid} {orders : List ℕ}
    (h : C.check g orders = true) (i : Fin C.masses.length) :
    (C.geometry.simplex i.val).chamberCheck C.geometry.sample g = true := by
  have hs := C.check_parts h
  exact C.geometry.cuts_sound hs.1 (i.cast hs.2.2.2.1)

private theorem ChamberPacket.sorted {n : ℕ} {C : ChamberPacket n} {g : Grid} {orders : List ℕ}
    (h : C.check g orders = true) (i : Fin C.masses.length) (j : Fin (n+1)) :
    (C.geometry.simplex i.val j).sortedCheck g = true := by
  have hv := List.all_eq_true.mp (C.cuts h i) j (List.mem_finRange _)
  simp only [Bool.and_eq_true] at hv
  exact hv.1

theorem ChamberPacket.mass_bound {n : ℕ} {C : ChamberPacket n} {g : Grid} {orders : List ℕ} {t : ℚ}
    (hg : g.Valid t) (h : C.check g orders = true) (i : Fin C.masses.length)
    (hRule : ∀ s ∈ orders, ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1)) :
    let row := C.masses[i.val].row
    let E := (C.geometry.simplex i.val).hull g
    (row.low : ℝ) / massUnit ≤ (∫ x in E, density x) ∧ (∫ x in E, density x) ≤ (row.high : ℝ) / massUnit := by
  have hh := (C.check_parts h).2.2.2.2.2 i
  exact massRow_sound _ hh.1 C.masses[i.val].checked (MassInput.volumeCheck_pos hh.2.1)
    (hRule _ hh.2.2.2) (MassInput.chart_mass_eq hg hh.2.1 hh.2.2.1 (C.sorted h i))

theorem ChamberPacket.volume_eq {n : ℕ} {C : ChamberPacket n} {g : Grid} {orders : List ℕ} {t : ℚ}
    (hg : g.Valid t) (h : C.check g orders = true) (i : Fin C.masses.length) :
    volume.real ((C.geometry.simplex i.val).hull g) = (C.masses[i.val].row.input.volumeNum : ℝ) /
      C.masses[i.val].row.input.volumeDen := by
  have hh := (C.check_parts h).2.2.2.2.2 i
  let M := C.masses[i.val].row.input
  have hv := M.volumeCheck_sound (g := g) hg.denominator_pos hh.2.1
  have he : (M.simplex (n := n) g).free g = (C.geometry.simplex i.val).free g := by
    funext j l
    exact (M.coordinates_eq hg.denominator_pos j l.castSucc).trans
      (MassInput.matchCheck_sound hg.denominator_pos hh.2.2.1 j l.castSucc).symm
  simpa only [Simplex.hull, he] using hv

abbrev MeshCell {ι : Type} {n : ℕ} (C : ι → ChamberPacket n) := Σ i : ι, Fin (C i).masses.length

abbrev cellMass {ι : Type} {n : ℕ} (C : ι → ChamberPacket n) (i : MeshCell C) :=
  (C i.1).masses[i.2.val].row

private abbrev cellSimplex {ι : Type} {n : ℕ} (C : ι → ChamberPacket n) (i : MeshCell C) :=
  (C i.1).geometry.simplex i.2.val

theorem mesh_disjoint {ι : Type} {n : ℕ} {g : Grid} {t : ℚ} {orders : List ℕ}
    (C : ι → ChamberPacket n) (hg : g.Valid t) (hn : 1 ≤ n) (hC : ∀ j, (C j).check g orders = true)
    (hSig : Function.Injective fun j => (C j).signature) :
    Pairwise (AEDisjoint volume on fun i : MeshCell C => (cellSimplex C i).hull g) := by
  intro i j hij
  rcases i with ⟨a, i⟩
  rcases j with ⟨b, j⟩
  by_cases hab : a = b
  · subst b
    have hh := (C a).check_parts (hC a)
    have h := (C a).geometry.localDisjoint hg hh.1 hh.2.1 (C a).groupIndex hh.2.2.1
    apply @h (i.cast hh.2.2.2.1) (j.cast hh.2.2.2.1)
    intro hne
    apply hij
    have hv := congrArg (fun z : Fin (C a).geometry.faces.length => z.val) hne
    have he : i = j := Fin.ext hv
    subst j
    rfl
  · let samp := fun i : MeshCell C => (C i.1).geometry.sample
    refine different_chambers_aedisjoint hg hn (cellSimplex C) samp
      (fun i => (C i.1).cuts (hC i.1) i.2) (i := ⟨a,i⟩) (j := ⟨b,j⟩) ?_
    intro u ha hb
    have hp := Point.signature_agrees ha hb
    apply hab (hSig ?_)
    change (C a).signature = (C b).signature
    rw [(C a).check_parts (hC a) |>.2.2.2.2.1, (C b).check_parts (hC b) |>.2.2.2.2.1]
    exact congrArg (fun l : List Bool => l.foldl (fun x z => 2*x + if z then 1 else 0) 0) hp

/-- Exact total volume and local certificates produce the global pointwise
cover and the reciprocal-density intervals on it. -/
def partitionOfMesh {ι : Type} [Fintype ι] {n : ℕ} {g : Grid} {t : ℚ} {orders : List ℕ}
    (C : ι → ChamberPacket n) (hg : g.Valid t) (hn : 1 ≤ n) (ht : ((n+1 : ℕ) : ℝ) * (t : ℝ) < 1)
    (hC : ∀ j, (C j).check g orders = true) (hSig : Function.Injective fun j => (C j).signature)
    (hRule : ∀ s ∈ orders, ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1))
    (hv : (∑ i : MeshCell C, ((cellMass C i).input.volumeNum : ℝ) / (cellMass C i).input.volumeDen) =
      (1 - ((n+1 : ℕ) : ℝ) * (t : ℝ))^n / ((n+1).factorial * n.factorial : ℕ)) :
    DegreePartition g t n := by
  let e := Fintype.equivFin (MeshCell C)
  let T := cellSimplex C ∘ e.symm
  have hD := mesh_disjoint C hg hn hC hSig
  have hDT : Pairwise (AEDisjoint volume on fun i => (T i).hull g) := by
    intro i j hij
    exact hD (e.symm.injective.ne hij)
  have hc (i : Fin (Fintype.card (MeshCell C))) := (C (e.symm i).1).cuts (hC (e.symm i).1) (e.symm i).2
  refine ⟨Fintype.card (MeshCell C), T, (fun i => (C (e.symm i).1).geometry.sample),
    (fun i => ⟨(cellMass C (e.symm i)).low / (massUnit : ℝ), (cellMass C (e.symm i)).high / (massUnit : ℝ)⟩),
    hc, hDT, ?_, ?_⟩
  · apply simplex_partition ht T
    · intro i
      apply Simplex.hull_subset_sorted hg
      exact (C (e.symm i).1).sorted (hC (e.symm i).1) (e.symm i).2
    · exact hDT
    · have hPos : 0 < volume.real (sortedSlice t n) := by
        rw [sortedSlice_volume t ht]
        exact div_pos (pow_pos (sub_pos.mpr ht) _) (by positivity)
      exact (ENNReal.toReal_pos_iff.mp hPos).1
    · rw [sortedSlice_volume t ht, ← hv]
      apply Fintype.sum_equiv e.symm
      intro i
      exact (C (e.symm i).1).volume_eq hg (hC (e.symm i).1) (e.symm i).2
  · intro i
    exact (C (e.symm i).1).mass_bound hg (hC (e.symm i).1) (e.symm i).2 hRule

end
end Goldbach.DS6.Finite
