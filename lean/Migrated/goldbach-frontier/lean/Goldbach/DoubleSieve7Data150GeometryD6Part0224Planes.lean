import Goldbach.DoubleSieve7Data150GeometryD6Part0224Input

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packet0224_planes01 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes02 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes03 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes04 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes05 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes06 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes07 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes08 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes09 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes10 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes11 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes12 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes13 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes14 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes15 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes16 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes17 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 48 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes18 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 51 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes19 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 54 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes20 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 57 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes21 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 60 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes22 : sliceAll w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 63 3 = true := by
  decide +kernel

theorem w150D6Packet0224_planes_all : sliceLedger w150D6Packet0224Packet.geometry.planes (fun G => G.check w150D6Packet0224Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0224_planes01, w150D6Packet0224_planes02, w150D6Packet0224_planes03, w150D6Packet0224_planes04, w150D6Packet0224_planes05, w150D6Packet0224_planes06, w150D6Packet0224_planes07, w150D6Packet0224_planes08, w150D6Packet0224_planes09, w150D6Packet0224_planes10, w150D6Packet0224_planes11, w150D6Packet0224_planes12, w150D6Packet0224_planes13, w150D6Packet0224_planes14, w150D6Packet0224_planes15, w150D6Packet0224_planes16, w150D6Packet0224_planes17, w150D6Packet0224_planes18, w150D6Packet0224_planes19, w150D6Packet0224_planes20, w150D6Packet0224_planes21, w150D6Packet0224_planes22] <;> decide


end Goldbach.DS7.Finite
