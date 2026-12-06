import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part40EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk200_misc : geometryD6Chunk200Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk200_vertices01 : sliceAll geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk200_vertices02 : sliceAll geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk200_vertices03 : sliceAll geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD6Chunk200_vertices04 : sliceAll geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 21 3 = true := by
  decide +kernel

theorem geometryD6Chunk200_vertices_all : sliceLedger geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 0 [7, 7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk200_vertices01, geometryD6Chunk200_vertices02, geometryD6Chunk200_vertices03, geometryD6Chunk200_vertices04] <;> decide

theorem geometryD6Chunk200_planes01 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes02 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes03 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes04 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes05 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes06 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes07 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes08 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes09 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes10 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes11 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes12 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes13 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes14 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 52 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes15 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 56 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes16 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 60 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes17 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 64 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes18 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 68 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes19 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 72 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes20 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 76 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes21 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 80 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes22 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 84 4 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes23 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 88 3 = true := by
  decide +kernel

theorem geometryD6Chunk200_planes_all : sliceLedger geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk200_planes01, geometryD6Chunk200_planes02, geometryD6Chunk200_planes03, geometryD6Chunk200_planes04, geometryD6Chunk200_planes05, geometryD6Chunk200_planes06, geometryD6Chunk200_planes07, geometryD6Chunk200_planes08, geometryD6Chunk200_planes09, geometryD6Chunk200_planes10, geometryD6Chunk200_planes11, geometryD6Chunk200_planes12, geometryD6Chunk200_planes13, geometryD6Chunk200_planes14, geometryD6Chunk200_planes15, geometryD6Chunk200_planes16, geometryD6Chunk200_planes17, geometryD6Chunk200_planes18, geometryD6Chunk200_planes19, geometryD6Chunk200_planes20, geometryD6Chunk200_planes21, geometryD6Chunk200_planes22, geometryD6Chunk200_planes23] <;> decide

theorem geometryD6Chunk200_pairs01 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs02 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs03 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs04 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs05 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs06 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs07 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs08 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs09 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs10 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs11 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 50 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs12 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 55 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs13 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 60 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs14 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 65 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs15 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 70 5 = true := by
  decide +kernel

theorem geometryD6Chunk200_pairs_all : sliceLedger (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk200_pairs01, geometryD6Chunk200_pairs02, geometryD6Chunk200_pairs03, geometryD6Chunk200_pairs04, geometryD6Chunk200_pairs05, geometryD6Chunk200_pairs06, geometryD6Chunk200_pairs07, geometryD6Chunk200_pairs08, geometryD6Chunk200_pairs09, geometryD6Chunk200_pairs10, geometryD6Chunk200_pairs11, geometryD6Chunk200_pairs12, geometryD6Chunk200_pairs13, geometryD6Chunk200_pairs14, geometryD6Chunk200_pairs15] <;> decide

end Goldbach.DS6.Finite
