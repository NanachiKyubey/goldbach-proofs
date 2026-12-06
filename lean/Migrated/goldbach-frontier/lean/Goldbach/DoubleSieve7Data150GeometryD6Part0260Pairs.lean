import Goldbach.DoubleSieve7Data150GeometryD6Part0260Input

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packet0260_pairs01 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs02 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs03 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs04 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs05 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs06 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs07 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs08 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs09 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs10 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs11 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs12 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs13 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 48 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs14 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 52 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs15 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 56 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs16 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 60 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs17 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 64 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs18 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 68 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs19 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 72 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs20 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 76 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs21 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 80 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs22 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 84 4 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs23 : sliceAll (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 88 2 = true := by
  decide +kernel

theorem w150D6Packet0260_pairs_all : sliceLedger (List.range w150D6Packet0260Packet.geometry.faces.length) w150D6Packet0260Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0260_pairs01, w150D6Packet0260_pairs02, w150D6Packet0260_pairs03, w150D6Packet0260_pairs04, w150D6Packet0260_pairs05, w150D6Packet0260_pairs06, w150D6Packet0260_pairs07, w150D6Packet0260_pairs08, w150D6Packet0260_pairs09, w150D6Packet0260_pairs10, w150D6Packet0260_pairs11, w150D6Packet0260_pairs12, w150D6Packet0260_pairs13, w150D6Packet0260_pairs14, w150D6Packet0260_pairs15, w150D6Packet0260_pairs16, w150D6Packet0260_pairs17, w150D6Packet0260_pairs18, w150D6Packet0260_pairs19, w150D6Packet0260_pairs20, w150D6Packet0260_pairs21, w150D6Packet0260_pairs22, w150D6Packet0260_pairs23] <;> decide


end Goldbach.DS7.Finite
