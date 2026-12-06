import Goldbach.DoubleSieve6ChambersLedger
import Batteries.Tactic.OpenPrivate

/-! Assemble packet pages through the checked page equalities. -/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite
open private packetVolume_append from Goldbach.DoubleSieve6ChambersLedger

theorem packetChecks_append {n : ℕ} {A B : List (List (ChamberPacket n) × ℕ)}
    {g : DS6.Grid} {orders : List ℕ}
    (hA : (A.flatMap Prod.fst).all (fun C => C.check g orders) = true)
    (hB : (B.flatMap Prod.fst).all (fun C => C.check g orders) = true) :
    ((A ++ B).flatMap Prod.fst).all (fun C => C.check g orders) = true := by
  simp only [List.flatMap_append, List.all_append, hA, hB, Bool.and_self]

theorem packetSignatures_append {n : ℕ} {A B : List (List (ChamberPacket n) × ℕ)}
    {a b : List ℕ} (hA : (A.flatMap Prod.fst).map ChamberPacket.signature = a)
    (hB : (B.flatMap Prod.fst).map ChamberPacket.signature = b) :
    ((A ++ B).flatMap Prod.fst).map ChamberPacket.signature = a ++ b := by
  rw [List.flatMap_append, List.map_append, hA, hB]

theorem packetVolumes_append {n unit : ℕ} {A B : List (List (ChamberPacket n) × ℕ)}
    (hA : A.all (fun p => volumeSumCheck (packetsToGeometry p.1) unit p.2) = true)
    (hB : B.all (fun p => volumeSumCheck (packetsToGeometry p.1) unit p.2) = true) :
    (A ++ B).all (fun p => volumeSumCheck (packetsToGeometry p.1) unit p.2) = true := by
  simp only [List.all_append, hA, hB, Bool.and_self]

theorem packetVolumeTotals_append {n unit a b : ℕ} {A B : List (List (ChamberPacket n) × ℕ)}
    (hA : volumeSumCheck (packetsToGeometry (A.flatMap Prod.fst)) unit a = true)
    (hB : volumeSumCheck (packetsToGeometry (B.flatMap Prod.fst)) unit b = true) :
    volumeSumCheck (packetsToGeometry ((A ++ B).flatMap Prod.fst)) unit (a + b) = true := by
  rw [List.flatMap_append]
  exact packetVolume_append hA hB

end Goldbach.DS7.Finite
