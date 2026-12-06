import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part41DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk204_misc : geometryD6Chunk204Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk204_vertices01 : sliceAll geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk204_vertices02 : sliceAll geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk204_vertices03 : sliceAll geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD6Chunk204_vertices04 : sliceAll geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 21 2 = true := by
  decide +kernel

theorem geometryD6Chunk204_vertices_all : sliceLedger geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 0 [7, 7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk204_vertices01, geometryD6Chunk204_vertices02, geometryD6Chunk204_vertices03, geometryD6Chunk204_vertices04] <;> decide

theorem geometryD6Chunk204_planes01 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes02 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes03 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes04 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes05 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes06 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes07 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes08 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes09 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes10 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes11 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes12 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes13 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes14 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 52 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes15 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 56 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes16 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 60 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes17 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 64 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_planes_all : sliceLedger geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk204_planes01, geometryD6Chunk204_planes02, geometryD6Chunk204_planes03, geometryD6Chunk204_planes04, geometryD6Chunk204_planes05, geometryD6Chunk204_planes06, geometryD6Chunk204_planes07, geometryD6Chunk204_planes08, geometryD6Chunk204_planes09, geometryD6Chunk204_planes10, geometryD6Chunk204_planes11, geometryD6Chunk204_planes12, geometryD6Chunk204_planes13, geometryD6Chunk204_planes14, geometryD6Chunk204_planes15, geometryD6Chunk204_planes16, geometryD6Chunk204_planes17] <;> decide

theorem geometryD6Chunk204_pairs01 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs02 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs03 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs04 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs05 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs06 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs07 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs08 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs09 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs10 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD6Chunk204_pairs_all : sliceLedger (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk204_pairs01, geometryD6Chunk204_pairs02, geometryD6Chunk204_pairs03, geometryD6Chunk204_pairs04, geometryD6Chunk204_pairs05, geometryD6Chunk204_pairs06, geometryD6Chunk204_pairs07, geometryD6Chunk204_pairs08, geometryD6Chunk204_pairs09, geometryD6Chunk204_pairs10] <;> decide

end Goldbach.DS6.Finite
