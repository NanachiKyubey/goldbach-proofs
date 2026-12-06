import Goldbach.DoubleSieve6ChambersMesh

/-! Assemble the degree-wide test from checked chamber lists. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory
open scoped Classical

noncomputable section

def packetsToGeometry {n : ℕ} (packets : List (ChamberPacket n)) : List (GeometryRow n) :=
  packets.flatMap fun C => C.masses.map fun m => ⟨C.geometry.sample, m.row.input⟩

private theorem sum_index_list {α : Type} (xs : List α) (f : α → ℝ) :
    (∑ i : Fin xs.length, f xs[i.val]) = (xs.map f).sum := by
  calc
    _ = (List.ofFn (fun i : Fin xs.length => f xs[i.val])).sum := List.sum_ofFn.symm
    _ = _ := by
      have he := List.map_ofFn (f := fun i : Fin xs.length => xs[i.val]) (g := f)
      rw [List.ofFn_getElem] at he
      exact congrArg List.sum he.symm

def packetAt {n : ℕ} (packets : List (ChamberPacket n)) (i : Fin packets.length) : ChamberPacket n :=
  packets[i.val]

theorem packetAt_check {n : ℕ} {packets : List (ChamberPacket n)} {g : Grid} {orders : List ℕ}
    (h : packets.all (·.check g orders) = true) (i : Fin packets.length) : (packetAt packets i).check g orders = true :=
  List.all_eq_true.mp h _ (List.getElem_mem _)

theorem packetAt_signature_inj {n : ℕ} {packets : List (ChamberPacket n)}
    (h : (packets.map ChamberPacket.signature).Nodup) : Function.Injective (fun i => (packetAt packets i).signature) := by
  intro i j he
  apply Fin.ext
  have hi : i.val < (packets.map ChamberPacket.signature).length := by simp
  have hj : j.val < (packets.map ChamberPacket.signature).length := by simp
  have hEq : (packets.map ChamberPacket.signature)[i.val] = (packets.map ChamberPacket.signature)[j.val] := by
    simpa only [List.getElem_map, packetAt] using he
  exact List.Nodup.getElem_inj_iff h |>.mp hEq

theorem packetAt_volume {n : ℕ} {packets : List (ChamberPacket n)} {unit target : ℕ}
    (h : volumeSumCheck (packetsToGeometry packets) unit target = true) :
    (∑ i : MeshCell (packetAt packets), ((cellMass (packetAt packets) i).input.volumeNum : ℝ) /
      (cellMass (packetAt packets) i).input.volumeDen) = (target : ℝ) / unit := by
  rw [Fintype.sum_sigma]
  have he (C : ChamberPacket n) :
      (∑ i : Fin C.masses.length, (C.masses[i.val].row.input.volumeNum : ℝ) / C.masses[i.val].row.input.volumeDen) =
      (C.masses.map fun m => (m.row.input.volumeNum : ℝ) / m.row.input.volumeDen).sum :=
    sum_index_list C.masses (fun m => (m.row.input.volumeNum : ℝ) / m.row.input.volumeDen)
  let hc (C : ChamberPacket n) := (C.masses.map fun m => (m.row.input.volumeNum : ℝ) / m.row.input.volumeDen).sum
  calc
    _ = ∑ i : Fin packets.length, hc (packetAt packets i) := by
      apply sum_congr rfl
      intro i _
      simpa only [cellMass, hc] using he (packetAt packets i)
    _ = (packets.map hc).sum := sum_index_list packets hc
    _ = _ := by
      have hh := volumeSumCheck_sound h
      simp only [packetsToGeometry, List.map_flatMap, sum_flatMap, List.map_map, Function.comp_def] at hh
      exact hh

/-- The checked row manifests determine a full degree partition. -/
def partitionOfPackets {n : ℕ} (packets : List (ChamberPacket n)) {g : Grid} {t : ℚ} {orders : List ℕ}
    {unit target : ℕ} (hg : g.Valid t) (hn : 1 ≤ n) (ht : ((n+1 : ℕ) : ℝ) * (t : ℝ) < 1)
    (hC : packets.all (·.check g orders) = true) (hSig : (packets.map ChamberPacket.signature).Nodup)
    (hRule : ∀ s ∈ orders, ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1))
    (hV : volumeSumCheck (packetsToGeometry packets) unit target = true)
    (hRoot : (target : ℝ) / unit = (1 - ((n+1 : ℕ) : ℝ) * (t : ℝ))^n / ((n+1).factorial * n.factorial : ℕ)) :
    DegreePartition g t n :=
  partitionOfMesh (packetAt packets) hg hn ht (packetAt_check hC) (packetAt_signature_inj hSig) hRule
    ((packetAt_volume hV).trans hRoot)

end
end Goldbach.DS6.Finite
