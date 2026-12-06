import Goldbach.DoubleSieve7Data150GeometryD6Part0221Input

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packet0221_planes01 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes02 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes03 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes04 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes05 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes06 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes07 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes08 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes09 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes10 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0221_planes11 : sliceAll w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0221_planes_all : sliceLedger w150D6Packet0221Packet.geometry.planes (fun G => G.check w150D6Packet0221Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0221_planes01, w150D6Packet0221_planes02, w150D6Packet0221_planes03, w150D6Packet0221_planes04, w150D6Packet0221_planes05, w150D6Packet0221_planes06, w150D6Packet0221_planes07, w150D6Packet0221_planes08, w150D6Packet0221_planes09, w150D6Packet0221_planes10, w150D6Packet0221_planes11] <;> decide


end Goldbach.DS7.Finite
