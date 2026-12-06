import Goldbach.DoubleSieve7Data150GeometryD6Part0267Input

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packet0267_misc : w150D6Packet0267Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0267_vertices01 : sliceAll w150D6Packet0267Packet.geometry.vertices (fastVertexTest w150D6Packet0267Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0267_vertices02 : sliceAll w150D6Packet0267Packet.geometry.vertices (fastVertexTest w150D6Packet0267Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0267_vertices03 : sliceAll w150D6Packet0267Packet.geometry.vertices (fastVertexTest w150D6Packet0267Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0267_vertices04 : sliceAll w150D6Packet0267Packet.geometry.vertices (fastVertexTest w150D6Packet0267Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0267_vertices05 : sliceAll w150D6Packet0267Packet.geometry.vertices (fastVertexTest w150D6Packet0267Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0267_vertices06 : sliceAll w150D6Packet0267Packet.geometry.vertices (fastVertexTest w150D6Packet0267Packet witness150Geometry) 20 4 = true := by
  decide +kernel

theorem w150D6Packet0267_vertices07 : sliceAll w150D6Packet0267Packet.geometry.vertices (fastVertexTest w150D6Packet0267Packet witness150Geometry) 24 2 = true := by
  decide +kernel

theorem w150D6Packet0267_vertices_all : sliceLedger w150D6Packet0267Packet.geometry.vertices (fastVertexTest w150D6Packet0267Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0267_vertices01, w150D6Packet0267_vertices02, w150D6Packet0267_vertices03, w150D6Packet0267_vertices04, w150D6Packet0267_vertices05, w150D6Packet0267_vertices06, w150D6Packet0267_vertices07] <;> decide

theorem w150D6Packet0267_vertices_all_standard : sliceLedger w150D6Packet0267Packet.geometry.vertices (w150D6Packet0267Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0267_vertices_all


end Goldbach.DS7.Finite
