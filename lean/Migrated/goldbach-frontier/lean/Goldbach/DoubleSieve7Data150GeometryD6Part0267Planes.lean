import Goldbach.DoubleSieve7Data150GeometryD6Part0267Input

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packet0267_planes01 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes02 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes03 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes04 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes05 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes06 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes07 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes08 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes09 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes10 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes11 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes12 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes13 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes14 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes15 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes16 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes17 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 48 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes18 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 51 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes19 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 54 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes20 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 57 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes21 : sliceAll w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 60 3 = true := by
  decide +kernel

theorem w150D6Packet0267_planes_all : sliceLedger w150D6Packet0267Packet.geometry.planes (fun G => G.check w150D6Packet0267Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0267_planes01, w150D6Packet0267_planes02, w150D6Packet0267_planes03, w150D6Packet0267_planes04, w150D6Packet0267_planes05, w150D6Packet0267_planes06, w150D6Packet0267_planes07, w150D6Packet0267_planes08, w150D6Packet0267_planes09, w150D6Packet0267_planes10, w150D6Packet0267_planes11, w150D6Packet0267_planes12, w150D6Packet0267_planes13, w150D6Packet0267_planes14, w150D6Packet0267_planes15, w150D6Packet0267_planes16, w150D6Packet0267_planes17, w150D6Packet0267_planes18, w150D6Packet0267_planes19, w150D6Packet0267_planes20, w150D6Packet0267_planes21] <;> decide


end Goldbach.DS7.Finite
