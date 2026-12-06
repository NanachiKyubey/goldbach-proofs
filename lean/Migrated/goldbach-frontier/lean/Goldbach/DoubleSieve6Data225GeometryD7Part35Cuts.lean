import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part35Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk171_misc : geometryD7Chunk171Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk171_vertices01 : sliceAll geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk171_vertices02 : sliceAll geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk171_vertices03 : sliceAll geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk171_vertices04 : sliceAll geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 21 3 = true := by
  decide +kernel

theorem geometryD7Chunk171_vertices_all : sliceLedger geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 0 [7, 7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk171_vertices01, geometryD7Chunk171_vertices02, geometryD7Chunk171_vertices03, geometryD7Chunk171_vertices04] <;> decide

theorem geometryD7Chunk171_planes01 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes02 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes03 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes04 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes05 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes06 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes07 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes08 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes09 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes10 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes11 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes12 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes13 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes14 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 52 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes15 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 56 4 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes16 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 60 1 = true := by
  decide +kernel

theorem geometryD7Chunk171_planes_all : sliceLedger geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk171_planes01, geometryD7Chunk171_planes02, geometryD7Chunk171_planes03, geometryD7Chunk171_planes04, geometryD7Chunk171_planes05, geometryD7Chunk171_planes06, geometryD7Chunk171_planes07, geometryD7Chunk171_planes08, geometryD7Chunk171_planes09, geometryD7Chunk171_planes10, geometryD7Chunk171_planes11, geometryD7Chunk171_planes12, geometryD7Chunk171_planes13, geometryD7Chunk171_planes14, geometryD7Chunk171_planes15, geometryD7Chunk171_planes16] <;> decide

theorem geometryD7Chunk171_pairs01 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs02 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs03 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs04 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs05 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs06 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs07 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs08 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs09 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs10 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs11 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 50 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs12 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 55 5 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs13 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 60 3 = true := by
  decide +kernel

theorem geometryD7Chunk171_pairs_all : sliceLedger (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk171_pairs01, geometryD7Chunk171_pairs02, geometryD7Chunk171_pairs03, geometryD7Chunk171_pairs04, geometryD7Chunk171_pairs05, geometryD7Chunk171_pairs06, geometryD7Chunk171_pairs07, geometryD7Chunk171_pairs08, geometryD7Chunk171_pairs09, geometryD7Chunk171_pairs10, geometryD7Chunk171_pairs11, geometryD7Chunk171_pairs12, geometryD7Chunk171_pairs13] <;> decide

end Goldbach.DS6.Finite
