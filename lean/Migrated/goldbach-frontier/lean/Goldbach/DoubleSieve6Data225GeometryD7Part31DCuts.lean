import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part31DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk154_misc : geometryD7Chunk154Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk154_vertices01 : sliceAll geometryD7Chunk154Packet.geometry.vertices (geometryD7Chunk154Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk154_vertices02 : sliceAll geometryD7Chunk154Packet.geometry.vertices (geometryD7Chunk154Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk154_vertices03 : sliceAll geometryD7Chunk154Packet.geometry.vertices (geometryD7Chunk154Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

theorem geometryD7Chunk154_vertices_all : sliceLedger geometryD7Chunk154Packet.geometry.vertices (geometryD7Chunk154Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk154_vertices01, geometryD7Chunk154_vertices02, geometryD7Chunk154_vertices03] <;> decide

theorem geometryD7Chunk154_planes01 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk154_planes02 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk154_planes03 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk154_planes04 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk154_planes05 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk154_planes06 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk154_planes07 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 24 2 = true := by
  decide +kernel

theorem geometryD7Chunk154_planes_all : sliceLedger geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk154_planes01, geometryD7Chunk154_planes02, geometryD7Chunk154_planes03, geometryD7Chunk154_planes04, geometryD7Chunk154_planes05, geometryD7Chunk154_planes06, geometryD7Chunk154_planes07] <;> decide

theorem geometryD7Chunk154_pairs01 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk154_pairs02 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk154_pairs03 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk154_pairs04 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk154_pairs05 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 20 3 = true := by
  decide +kernel

theorem geometryD7Chunk154_pairs_all : sliceLedger (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 0 [5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk154_pairs01, geometryD7Chunk154_pairs02, geometryD7Chunk154_pairs03, geometryD7Chunk154_pairs04, geometryD7Chunk154_pairs05] <;> decide

end Goldbach.DS6.Finite
