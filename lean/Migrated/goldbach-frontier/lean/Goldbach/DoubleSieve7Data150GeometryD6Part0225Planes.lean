import Goldbach.DoubleSieve7Data150GeometryD6Part0225Input

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packet0225_planes01 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes02 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes03 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes04 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes05 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes06 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes07 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes08 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes09 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes10 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes11 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes12 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes13 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes14 : sliceAll w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0225_planes_all : sliceLedger w150D6Packet0225Packet.geometry.planes (fun G => G.check w150D6Packet0225Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0225_planes01, w150D6Packet0225_planes02, w150D6Packet0225_planes03, w150D6Packet0225_planes04, w150D6Packet0225_planes05, w150D6Packet0225_planes06, w150D6Packet0225_planes07, w150D6Packet0225_planes08, w150D6Packet0225_planes09, w150D6Packet0225_planes10, w150D6Packet0225_planes11, w150D6Packet0225_planes12, w150D6Packet0225_planes13, w150D6Packet0225_planes14] <;> decide


end Goldbach.DS7.Finite
