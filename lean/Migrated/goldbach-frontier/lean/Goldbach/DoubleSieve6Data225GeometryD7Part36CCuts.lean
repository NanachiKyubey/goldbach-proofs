import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part36CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk179_misc : geometryD7Chunk179Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk179_vertices01 : sliceAll geometryD7Chunk179Packet.geometry.vertices (geometryD7Chunk179Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk179_vertices02 : sliceAll geometryD7Chunk179Packet.geometry.vertices (geometryD7Chunk179Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk179_vertices03 : sliceAll geometryD7Chunk179Packet.geometry.vertices (geometryD7Chunk179Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk179_vertices_all : sliceLedger geometryD7Chunk179Packet.geometry.vertices (geometryD7Chunk179Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk179_vertices01, geometryD7Chunk179_vertices02, geometryD7Chunk179_vertices03] <;> decide

theorem geometryD7Chunk179_planes01 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk179_planes02 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk179_planes03 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk179_planes04 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk179_planes05 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk179_planes06 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk179_planes07 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk179_planes08 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk179_planes09 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 32 3 = true := by
  decide +kernel

theorem geometryD7Chunk179_planes_all : sliceLedger geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk179_planes01, geometryD7Chunk179_planes02, geometryD7Chunk179_planes03, geometryD7Chunk179_planes04, geometryD7Chunk179_planes05, geometryD7Chunk179_planes06, geometryD7Chunk179_planes07, geometryD7Chunk179_planes08, geometryD7Chunk179_planes09] <;> decide

theorem geometryD7Chunk179_pairs01 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk179_pairs02 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk179_pairs03 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk179_pairs04 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk179_pairs05 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk179_pairs06 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk179_pairs07 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 30 3 = true := by
  decide +kernel

theorem geometryD7Chunk179_pairs_all : sliceLedger (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk179_pairs01, geometryD7Chunk179_pairs02, geometryD7Chunk179_pairs03, geometryD7Chunk179_pairs04, geometryD7Chunk179_pairs05, geometryD7Chunk179_pairs06, geometryD7Chunk179_pairs07] <;> decide

end Goldbach.DS6.Finite
