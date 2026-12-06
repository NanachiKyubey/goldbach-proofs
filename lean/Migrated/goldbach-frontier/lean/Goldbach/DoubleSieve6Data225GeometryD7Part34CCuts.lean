import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part34CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk168_misc : geometryD7Chunk168Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk168_vertices01 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk168_vertices02 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk168_vertices03 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk168_vertices04 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 21 7 = true := by
  decide +kernel

theorem geometryD7Chunk168_vertices05 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 28 1 = true := by
  decide +kernel

theorem geometryD7Chunk168_vertices_all : sliceLedger geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 0 [7, 7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk168_vertices01, geometryD7Chunk168_vertices02, geometryD7Chunk168_vertices03, geometryD7Chunk168_vertices04, geometryD7Chunk168_vertices05] <;> decide

theorem geometryD7Chunk168_planes01 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes02 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes03 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes04 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes05 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes06 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes07 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes08 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes09 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes10 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes11 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes12 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes13 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes14 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 52 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes15 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 56 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes16 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 60 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes17 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 64 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes18 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 68 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes19 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 72 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes20 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 76 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes21 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 80 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes22 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 84 4 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes23 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 88 3 = true := by
  decide +kernel

theorem geometryD7Chunk168_planes_all : sliceLedger geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk168_planes01, geometryD7Chunk168_planes02, geometryD7Chunk168_planes03, geometryD7Chunk168_planes04, geometryD7Chunk168_planes05, geometryD7Chunk168_planes06, geometryD7Chunk168_planes07, geometryD7Chunk168_planes08, geometryD7Chunk168_planes09, geometryD7Chunk168_planes10, geometryD7Chunk168_planes11, geometryD7Chunk168_planes12, geometryD7Chunk168_planes13, geometryD7Chunk168_planes14, geometryD7Chunk168_planes15, geometryD7Chunk168_planes16, geometryD7Chunk168_planes17, geometryD7Chunk168_planes18, geometryD7Chunk168_planes19, geometryD7Chunk168_planes20, geometryD7Chunk168_planes21, geometryD7Chunk168_planes22, geometryD7Chunk168_planes23] <;> decide

theorem geometryD7Chunk168_pairs01 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs02 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs03 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs04 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs05 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs06 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs07 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs08 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs09 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs10 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs11 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 50 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs12 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 55 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs13 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 60 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs14 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 65 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs15 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 70 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs16 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 75 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs17 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 80 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs18 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 85 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs19 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 90 5 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs20 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 95 2 = true := by
  decide +kernel

theorem geometryD7Chunk168_pairs_all : sliceLedger (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk168_pairs01, geometryD7Chunk168_pairs02, geometryD7Chunk168_pairs03, geometryD7Chunk168_pairs04, geometryD7Chunk168_pairs05, geometryD7Chunk168_pairs06, geometryD7Chunk168_pairs07, geometryD7Chunk168_pairs08, geometryD7Chunk168_pairs09, geometryD7Chunk168_pairs10, geometryD7Chunk168_pairs11, geometryD7Chunk168_pairs12, geometryD7Chunk168_pairs13, geometryD7Chunk168_pairs14, geometryD7Chunk168_pairs15, geometryD7Chunk168_pairs16, geometryD7Chunk168_pairs17, geometryD7Chunk168_pairs18, geometryD7Chunk168_pairs19, geometryD7Chunk168_pairs20] <;> decide

end Goldbach.DS6.Finite
