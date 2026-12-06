import Goldbach.DoubleSieve7Data150GeometryD6Part0342Input

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packet0342_pairs01 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs02 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs03 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs04 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs05 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs06 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs07 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs08 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs09 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs10 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs11 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs12 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs13 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 48 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs14 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 52 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs15 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 56 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs16 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 60 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs17 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 64 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs18 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 68 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs19 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 72 4 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs20 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 76 3 = true := by
  decide +kernel

theorem w150D6Packet0342_pairs_all : sliceLedger (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0342_pairs01, w150D6Packet0342_pairs02, w150D6Packet0342_pairs03, w150D6Packet0342_pairs04, w150D6Packet0342_pairs05, w150D6Packet0342_pairs06, w150D6Packet0342_pairs07, w150D6Packet0342_pairs08, w150D6Packet0342_pairs09, w150D6Packet0342_pairs10, w150D6Packet0342_pairs11, w150D6Packet0342_pairs12, w150D6Packet0342_pairs13, w150D6Packet0342_pairs14, w150D6Packet0342_pairs15, w150D6Packet0342_pairs16, w150D6Packet0342_pairs17, w150D6Packet0342_pairs18, w150D6Packet0342_pairs19, w150D6Packet0342_pairs20] <;> decide


end Goldbach.DS7.Finite
