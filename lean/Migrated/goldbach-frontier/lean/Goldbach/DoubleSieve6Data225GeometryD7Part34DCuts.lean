import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part34DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk169_misc : geometryD7Chunk169Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk169_vertices01 : sliceAll geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk169_vertices02 : sliceAll geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk169_vertices03 : sliceAll geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk169_vertices04 : sliceAll geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 21 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_vertices_all : sliceLedger geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 0 [7, 7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk169_vertices01, geometryD7Chunk169_vertices02, geometryD7Chunk169_vertices03, geometryD7Chunk169_vertices04] <;> decide

theorem geometryD7Chunk169_planes01 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes02 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes03 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes04 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes05 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes06 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes07 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes08 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes09 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes10 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes11 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes12 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes13 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes14 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 52 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes15 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 56 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes16 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 60 3 = true := by
  decide +kernel

theorem geometryD7Chunk169_planes_all : sliceLedger geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk169_planes01, geometryD7Chunk169_planes02, geometryD7Chunk169_planes03, geometryD7Chunk169_planes04, geometryD7Chunk169_planes05, geometryD7Chunk169_planes06, geometryD7Chunk169_planes07, geometryD7Chunk169_planes08, geometryD7Chunk169_planes09, geometryD7Chunk169_planes10, geometryD7Chunk169_planes11, geometryD7Chunk169_planes12, geometryD7Chunk169_planes13, geometryD7Chunk169_planes14, geometryD7Chunk169_planes15, geometryD7Chunk169_planes16] <;> decide

theorem geometryD7Chunk169_pairs01 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs02 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs03 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs04 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs05 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs06 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs07 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs08 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs09 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs10 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs11 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 50 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs12 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 55 5 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs13 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 60 4 = true := by
  decide +kernel

theorem geometryD7Chunk169_pairs_all : sliceLedger (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk169_pairs01, geometryD7Chunk169_pairs02, geometryD7Chunk169_pairs03, geometryD7Chunk169_pairs04, geometryD7Chunk169_pairs05, geometryD7Chunk169_pairs06, geometryD7Chunk169_pairs07, geometryD7Chunk169_pairs08, geometryD7Chunk169_pairs09, geometryD7Chunk169_pairs10, geometryD7Chunk169_pairs11, geometryD7Chunk169_pairs12, geometryD7Chunk169_pairs13] <;> decide

end Goldbach.DS6.Finite
