import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part28BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk137_misc : geometryD7Chunk137Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk137_vertices01 : sliceAll geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk137_vertices02 : sliceAll geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk137_vertices03 : sliceAll geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk137_vertices04 : sliceAll geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 21 3 = true := by
  decide +kernel

theorem geometryD7Chunk137_vertices_all : sliceLedger geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 0 [7, 7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk137_vertices01, geometryD7Chunk137_vertices02, geometryD7Chunk137_vertices03, geometryD7Chunk137_vertices04] <;> decide

theorem geometryD7Chunk137_planes01 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes02 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes03 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes04 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes05 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes06 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes07 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes08 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes09 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes10 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes11 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes12 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes13 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes14 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 52 3 = true := by
  decide +kernel

theorem geometryD7Chunk137_planes_all : sliceLedger geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk137_planes01, geometryD7Chunk137_planes02, geometryD7Chunk137_planes03, geometryD7Chunk137_planes04, geometryD7Chunk137_planes05, geometryD7Chunk137_planes06, geometryD7Chunk137_planes07, geometryD7Chunk137_planes08, geometryD7Chunk137_planes09, geometryD7Chunk137_planes10, geometryD7Chunk137_planes11, geometryD7Chunk137_planes12, geometryD7Chunk137_planes13, geometryD7Chunk137_planes14] <;> decide

theorem geometryD7Chunk137_pairs01 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs02 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs03 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs04 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs05 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs06 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs07 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs08 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs09 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs10 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs11 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 50 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs12 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 55 5 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs13 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 60 3 = true := by
  decide +kernel

theorem geometryD7Chunk137_pairs_all : sliceLedger (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk137_pairs01, geometryD7Chunk137_pairs02, geometryD7Chunk137_pairs03, geometryD7Chunk137_pairs04, geometryD7Chunk137_pairs05, geometryD7Chunk137_pairs06, geometryD7Chunk137_pairs07, geometryD7Chunk137_pairs08, geometryD7Chunk137_pairs09, geometryD7Chunk137_pairs10, geometryD7Chunk137_pairs11, geometryD7Chunk137_pairs12, geometryD7Chunk137_pairs13] <;> decide

end Goldbach.DS6.Finite
