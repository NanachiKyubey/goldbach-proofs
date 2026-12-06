import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part37EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk185_misc : geometryD6Chunk185Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk185_vertices01 : sliceAll geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk185_vertices02 : sliceAll geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk185_vertices03 : sliceAll geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD6Chunk185_vertices04 : sliceAll geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

theorem geometryD6Chunk185_vertices_all : sliceLedger geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk185_vertices01, geometryD6Chunk185_vertices02, geometryD6Chunk185_vertices03, geometryD6Chunk185_vertices04] <;> decide

theorem geometryD6Chunk185_planes01 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes02 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes03 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes04 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes05 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes06 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes07 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes08 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes09 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes10 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes11 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk185_planes_all : sliceLedger geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk185_planes01, geometryD6Chunk185_planes02, geometryD6Chunk185_planes03, geometryD6Chunk185_planes04, geometryD6Chunk185_planes05, geometryD6Chunk185_planes06, geometryD6Chunk185_planes07, geometryD6Chunk185_planes08, geometryD6Chunk185_planes09, geometryD6Chunk185_planes10, geometryD6Chunk185_planes11] <;> decide

theorem geometryD6Chunk185_pairs01 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk185_pairs02 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk185_pairs03 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk185_pairs04 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk185_pairs05 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk185_pairs06 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk185_pairs07 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD6Chunk185_pairs08 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD6Chunk185_pairs09 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD6Chunk185_pairs_all : sliceLedger (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk185_pairs01, geometryD6Chunk185_pairs02, geometryD6Chunk185_pairs03, geometryD6Chunk185_pairs04, geometryD6Chunk185_pairs05, geometryD6Chunk185_pairs06, geometryD6Chunk185_pairs07, geometryD6Chunk185_pairs08, geometryD6Chunk185_pairs09] <;> decide

end Goldbach.DS6.Finite
