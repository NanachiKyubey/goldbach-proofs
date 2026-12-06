import Goldbach.DoubleSieve7Data150GeometryD6Part0224Input

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packet0224_pairs01 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs02 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs03 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs04 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs05 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs06 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs07 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs08 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs09 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs10 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs11 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs12 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs13 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 48 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs14 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 52 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs15 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 56 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs16 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 60 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs17 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 64 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs18 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 68 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs19 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 72 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs20 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 76 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs21 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 80 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs22 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 84 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs23 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 88 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs24 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 92 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs25 : sliceAll (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 96 4 = true := by
  decide +kernel

theorem w150D6Packet0224_pairs_all : sliceLedger (List.range w150D6Packet0224Packet.geometry.faces.length) w150D6Packet0224Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0224_pairs01, w150D6Packet0224_pairs02, w150D6Packet0224_pairs03, w150D6Packet0224_pairs04, w150D6Packet0224_pairs05, w150D6Packet0224_pairs06, w150D6Packet0224_pairs07, w150D6Packet0224_pairs08, w150D6Packet0224_pairs09, w150D6Packet0224_pairs10, w150D6Packet0224_pairs11, w150D6Packet0224_pairs12, w150D6Packet0224_pairs13, w150D6Packet0224_pairs14, w150D6Packet0224_pairs15, w150D6Packet0224_pairs16, w150D6Packet0224_pairs17, w150D6Packet0224_pairs18, w150D6Packet0224_pairs19, w150D6Packet0224_pairs20, w150D6Packet0224_pairs21, w150D6Packet0224_pairs22, w150D6Packet0224_pairs23, w150D6Packet0224_pairs24, w150D6Packet0224_pairs25] <;> decide


end Goldbach.DS7.Finite
