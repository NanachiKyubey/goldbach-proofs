import Goldbach.DoubleSieve7Data150GeometryD6Part0485Input

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packet0485_pairs01 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs02 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs03 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs04 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs05 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs06 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs07 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs08 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs09 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs10 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs11 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs12 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs13 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 48 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs14 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 52 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs15 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 56 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs16 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 60 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs17 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 64 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs18 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 68 4 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs19 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 72 2 = true := by
  decide +kernel

theorem w150D6Packet0485_pairs_all : sliceLedger (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0485_pairs01, w150D6Packet0485_pairs02, w150D6Packet0485_pairs03, w150D6Packet0485_pairs04, w150D6Packet0485_pairs05, w150D6Packet0485_pairs06, w150D6Packet0485_pairs07, w150D6Packet0485_pairs08, w150D6Packet0485_pairs09, w150D6Packet0485_pairs10, w150D6Packet0485_pairs11, w150D6Packet0485_pairs12, w150D6Packet0485_pairs13, w150D6Packet0485_pairs14, w150D6Packet0485_pairs15, w150D6Packet0485_pairs16, w150D6Packet0485_pairs17, w150D6Packet0485_pairs18, w150D6Packet0485_pairs19] <;> decide


end Goldbach.DS7.Finite
