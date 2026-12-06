import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part37DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk184_misc : geometryD6Chunk184Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk184_vertices01 : sliceAll geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk184_vertices02 : sliceAll geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk184_vertices03 : sliceAll geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD6Chunk184_vertices04 : sliceAll geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

theorem geometryD6Chunk184_vertices_all : sliceLedger geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk184_vertices01, geometryD6Chunk184_vertices02, geometryD6Chunk184_vertices03, geometryD6Chunk184_vertices04] <;> decide

theorem geometryD6Chunk184_planes01 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes02 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes03 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes04 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes05 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes06 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes07 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes08 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes09 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes10 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes11 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes12 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes13 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes14 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 52 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes15 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 56 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes16 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 60 4 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes17 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 64 3 = true := by
  decide +kernel

theorem geometryD6Chunk184_planes_all : sliceLedger geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk184_planes01, geometryD6Chunk184_planes02, geometryD6Chunk184_planes03, geometryD6Chunk184_planes04, geometryD6Chunk184_planes05, geometryD6Chunk184_planes06, geometryD6Chunk184_planes07, geometryD6Chunk184_planes08, geometryD6Chunk184_planes09, geometryD6Chunk184_planes10, geometryD6Chunk184_planes11, geometryD6Chunk184_planes12, geometryD6Chunk184_planes13, geometryD6Chunk184_planes14, geometryD6Chunk184_planes15, geometryD6Chunk184_planes16, geometryD6Chunk184_planes17] <;> decide

theorem geometryD6Chunk184_pairs01 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs02 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs03 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs04 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs05 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs06 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs07 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs08 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs09 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs10 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 45 3 = true := by
  decide +kernel

theorem geometryD6Chunk184_pairs_all : sliceLedger (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk184_pairs01, geometryD6Chunk184_pairs02, geometryD6Chunk184_pairs03, geometryD6Chunk184_pairs04, geometryD6Chunk184_pairs05, geometryD6Chunk184_pairs06, geometryD6Chunk184_pairs07, geometryD6Chunk184_pairs08, geometryD6Chunk184_pairs09, geometryD6Chunk184_pairs10] <;> decide

end Goldbach.DS6.Finite
