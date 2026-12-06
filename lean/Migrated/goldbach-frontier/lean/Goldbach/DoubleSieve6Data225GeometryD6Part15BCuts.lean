import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part15BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk072_misc : geometryD6Chunk072Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk072_vertices01 : sliceAll geometryD6Chunk072Packet.geometry.vertices (geometryD6Chunk072Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk072_vertices02 : sliceAll geometryD6Chunk072Packet.geometry.vertices (geometryD6Chunk072Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk072_vertices03 : sliceAll geometryD6Chunk072Packet.geometry.vertices (geometryD6Chunk072Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

theorem geometryD6Chunk072_vertices_all : sliceLedger geometryD6Chunk072Packet.geometry.vertices (geometryD6Chunk072Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk072_vertices01, geometryD6Chunk072_vertices02, geometryD6Chunk072_vertices03] <;> decide

theorem geometryD6Chunk072_planes01 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk072_planes02 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk072_planes03 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk072_planes04 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk072_planes05 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk072_planes06 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 20 2 = true := by
  decide +kernel

theorem geometryD6Chunk072_planes_all : sliceLedger geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk072_planes01, geometryD6Chunk072_planes02, geometryD6Chunk072_planes03, geometryD6Chunk072_planes04, geometryD6Chunk072_planes05, geometryD6Chunk072_planes06] <;> decide

theorem geometryD6Chunk072_pairs01 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk072_pairs02 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk072_pairs03 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk072_pairs04 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk072_pairs05 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk072_pairs06 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk072_pairs_all : sliceLedger (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk072_pairs01, geometryD6Chunk072_pairs02, geometryD6Chunk072_pairs03, geometryD6Chunk072_pairs04, geometryD6Chunk072_pairs05, geometryD6Chunk072_pairs06] <;> decide

end Goldbach.DS6.Finite
