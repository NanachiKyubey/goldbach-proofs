import Goldbach.DoubleSieve6ChambersAssembly

/-! Recombine volume checks made independently on blocks at the same unit. -/

namespace Goldbach.DS6.Finite

private theorem packetVolume_append {n unit a b : ℕ} {A B : List (ChamberPacket n)}
    (ha : volumeSumCheck (packetsToGeometry A) unit a = true)
    (hb : volumeSumCheck (packetsToGeometry B) unit b = true) :
    volumeSumCheck (packetsToGeometry (A ++ B)) unit (a + b) = true := by
  simp only [volumeSumCheck, packetsToGeometry, List.flatMap_append, List.all_append,
    List.map_append, List.sum_append, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
  exact ⟨⟨ha.1.1, ha.1.2, hb.1.2⟩, congrArg₂ Nat.add (of_decide_eq_true ha.2) (of_decide_eq_true hb.2)⟩

theorem volumeSumCheck_blocks {n unit : ℕ} (parts : List (List (ChamberPacket n) × ℕ))
    (hu : 0 < unit) (h : parts.all (fun p => volumeSumCheck (packetsToGeometry p.1) unit p.2) = true) :
    volumeSumCheck (packetsToGeometry (parts.flatMap Prod.fst)) unit (parts.map Prod.snd).sum = true := by
  induction parts with
  | nil => simp [volumeSumCheck, packetsToGeometry, hu]
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simpa only [List.flatMap_cons, List.map_cons, List.sum_cons] using packetVolume_append h.1 (ih h.2)

end Goldbach.DS6.Finite
