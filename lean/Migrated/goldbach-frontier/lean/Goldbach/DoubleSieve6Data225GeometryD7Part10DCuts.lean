import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part10DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk049_misc : geometryD7Chunk049Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk049_vertices01 : sliceAll geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk049_vertices02 : sliceAll geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk049_vertices03 : sliceAll geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk049_vertices04 : sliceAll geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 21 7 = true := by
  decide +kernel

theorem geometryD7Chunk049_vertices_all : sliceLedger geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 0 [7, 7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk049_vertices01, geometryD7Chunk049_vertices02, geometryD7Chunk049_vertices03, geometryD7Chunk049_vertices04] <;> decide

theorem geometryD7Chunk049_planes01 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes02 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes03 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes04 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes05 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes06 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes07 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes08 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes09 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes10 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes11 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes12 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes13 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes14 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 52 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes15 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 56 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes16 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 60 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes17 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 64 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes18 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 68 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes19 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 72 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes20 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 76 4 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes21 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 80 1 = true := by
  decide +kernel

theorem geometryD7Chunk049_planes_all : sliceLedger geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk049_planes01, geometryD7Chunk049_planes02, geometryD7Chunk049_planes03, geometryD7Chunk049_planes04, geometryD7Chunk049_planes05, geometryD7Chunk049_planes06, geometryD7Chunk049_planes07, geometryD7Chunk049_planes08, geometryD7Chunk049_planes09, geometryD7Chunk049_planes10, geometryD7Chunk049_planes11, geometryD7Chunk049_planes12, geometryD7Chunk049_planes13, geometryD7Chunk049_planes14, geometryD7Chunk049_planes15, geometryD7Chunk049_planes16, geometryD7Chunk049_planes17, geometryD7Chunk049_planes18, geometryD7Chunk049_planes19, geometryD7Chunk049_planes20, geometryD7Chunk049_planes21] <;> decide

theorem geometryD7Chunk049_pairs01 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs02 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs03 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs04 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs05 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs06 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs07 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs08 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs09 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs10 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs11 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 50 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs12 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 55 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs13 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 60 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs14 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 65 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs15 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 70 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs16 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 75 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs17 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 80 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs18 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 85 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs19 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 90 5 = true := by
  decide +kernel

theorem geometryD7Chunk049_pairs_all : sliceLedger (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk049_pairs01, geometryD7Chunk049_pairs02, geometryD7Chunk049_pairs03, geometryD7Chunk049_pairs04, geometryD7Chunk049_pairs05, geometryD7Chunk049_pairs06, geometryD7Chunk049_pairs07, geometryD7Chunk049_pairs08, geometryD7Chunk049_pairs09, geometryD7Chunk049_pairs10, geometryD7Chunk049_pairs11, geometryD7Chunk049_pairs12, geometryD7Chunk049_pairs13, geometryD7Chunk049_pairs14, geometryD7Chunk049_pairs15, geometryD7Chunk049_pairs16, geometryD7Chunk049_pairs17, geometryD7Chunk049_pairs18, geometryD7Chunk049_pairs19] <;> decide

end Goldbach.DS6.Finite
