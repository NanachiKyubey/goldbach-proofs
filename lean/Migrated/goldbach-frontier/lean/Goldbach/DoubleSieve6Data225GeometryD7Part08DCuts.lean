import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part08DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk039_misc : geometryD7Chunk039Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk039_vertices01 : sliceAll geometryD7Chunk039Packet.geometry.vertices (geometryD7Chunk039Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk039_vertices02 : sliceAll geometryD7Chunk039Packet.geometry.vertices (geometryD7Chunk039Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk039_vertices03 : sliceAll geometryD7Chunk039Packet.geometry.vertices (geometryD7Chunk039Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk039_vertices_all : sliceLedger geometryD7Chunk039Packet.geometry.vertices (geometryD7Chunk039Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk039_vertices01, geometryD7Chunk039_vertices02, geometryD7Chunk039_vertices03] <;> decide

theorem geometryD7Chunk039_planes01 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes02 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes03 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes04 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes05 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes06 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes07 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes08 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes09 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes10 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 36 1 = true := by
  decide +kernel

theorem geometryD7Chunk039_planes_all : sliceLedger geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk039_planes01, geometryD7Chunk039_planes02, geometryD7Chunk039_planes03, geometryD7Chunk039_planes04, geometryD7Chunk039_planes05, geometryD7Chunk039_planes06, geometryD7Chunk039_planes07, geometryD7Chunk039_planes08, geometryD7Chunk039_planes09, geometryD7Chunk039_planes10] <;> decide

theorem geometryD7Chunk039_pairs01 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk039_pairs02 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk039_pairs03 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk039_pairs04 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk039_pairs05 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk039_pairs06 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk039_pairs07 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk039_pairs08 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk039_pairs09 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 40 1 = true := by
  decide +kernel

theorem geometryD7Chunk039_pairs_all : sliceLedger (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk039_pairs01, geometryD7Chunk039_pairs02, geometryD7Chunk039_pairs03, geometryD7Chunk039_pairs04, geometryD7Chunk039_pairs05, geometryD7Chunk039_pairs06, geometryD7Chunk039_pairs07, geometryD7Chunk039_pairs08, geometryD7Chunk039_pairs09] <;> decide

end Goldbach.DS6.Finite
