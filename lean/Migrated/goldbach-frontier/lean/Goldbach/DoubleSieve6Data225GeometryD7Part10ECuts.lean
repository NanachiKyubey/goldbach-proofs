import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part10EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk050_misc : geometryD7Chunk050Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk050_vertices01 : sliceAll geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk050_vertices02 : sliceAll geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk050_vertices03 : sliceAll geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk050_vertices04 : sliceAll geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 21 3 = true := by
  decide +kernel

theorem geometryD7Chunk050_vertices_all : sliceLedger geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 0 [7, 7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk050_vertices01, geometryD7Chunk050_vertices02, geometryD7Chunk050_vertices03, geometryD7Chunk050_vertices04] <;> decide

theorem geometryD7Chunk050_planes01 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes02 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes03 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes04 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes05 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes06 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes07 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes08 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes09 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes10 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes11 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes12 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes13 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes14 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 52 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes15 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 56 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_planes_all : sliceLedger geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk050_planes01, geometryD7Chunk050_planes02, geometryD7Chunk050_planes03, geometryD7Chunk050_planes04, geometryD7Chunk050_planes05, geometryD7Chunk050_planes06, geometryD7Chunk050_planes07, geometryD7Chunk050_planes08, geometryD7Chunk050_planes09, geometryD7Chunk050_planes10, geometryD7Chunk050_planes11, geometryD7Chunk050_planes12, geometryD7Chunk050_planes13, geometryD7Chunk050_planes14, geometryD7Chunk050_planes15] <;> decide

theorem geometryD7Chunk050_pairs01 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs02 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs03 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs04 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs05 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs06 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs07 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs08 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs09 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs10 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs11 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 50 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs12 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 55 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs13 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 60 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs14 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 65 5 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs15 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 70 1 = true := by
  decide +kernel

theorem geometryD7Chunk050_pairs_all : sliceLedger (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk050_pairs01, geometryD7Chunk050_pairs02, geometryD7Chunk050_pairs03, geometryD7Chunk050_pairs04, geometryD7Chunk050_pairs05, geometryD7Chunk050_pairs06, geometryD7Chunk050_pairs07, geometryD7Chunk050_pairs08, geometryD7Chunk050_pairs09, geometryD7Chunk050_pairs10, geometryD7Chunk050_pairs11, geometryD7Chunk050_pairs12, geometryD7Chunk050_pairs13, geometryD7Chunk050_pairs14, geometryD7Chunk050_pairs15] <;> decide

end Goldbach.DS6.Finite
