import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part37CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk185_misc : geometryD7Chunk185Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk185_vertices01 : sliceAll geometryD7Chunk185Packet.geometry.vertices (geometryD7Chunk185Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk185_vertices02 : sliceAll geometryD7Chunk185Packet.geometry.vertices (geometryD7Chunk185Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk185_vertices03 : sliceAll geometryD7Chunk185Packet.geometry.vertices (geometryD7Chunk185Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

theorem geometryD7Chunk185_vertices_all : sliceLedger geometryD7Chunk185Packet.geometry.vertices (geometryD7Chunk185Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk185_vertices01, geometryD7Chunk185_vertices02, geometryD7Chunk185_vertices03] <;> decide

theorem geometryD7Chunk185_planes01 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk185_planes02 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk185_planes03 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk185_planes04 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk185_planes05 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk185_planes06 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk185_planes07 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk185_planes08 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 28 2 = true := by
  decide +kernel

theorem geometryD7Chunk185_planes_all : sliceLedger geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk185_planes01, geometryD7Chunk185_planes02, geometryD7Chunk185_planes03, geometryD7Chunk185_planes04, geometryD7Chunk185_planes05, geometryD7Chunk185_planes06, geometryD7Chunk185_planes07, geometryD7Chunk185_planes08] <;> decide

theorem geometryD7Chunk185_pairs01 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk185_pairs02 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk185_pairs03 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk185_pairs04 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk185_pairs05 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk185_pairs06 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk185_pairs07 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 30 1 = true := by
  decide +kernel

theorem geometryD7Chunk185_pairs_all : sliceLedger (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk185_pairs01, geometryD7Chunk185_pairs02, geometryD7Chunk185_pairs03, geometryD7Chunk185_pairs04, geometryD7Chunk185_pairs05, geometryD7Chunk185_pairs06, geometryD7Chunk185_pairs07] <;> decide

end Goldbach.DS6.Finite
