import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part35CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk173_misc : geometryD6Chunk173Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk173_vertices01 : sliceAll geometryD6Chunk173Packet.geometry.vertices (geometryD6Chunk173Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk173_vertices02 : sliceAll geometryD6Chunk173Packet.geometry.vertices (geometryD6Chunk173Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk173_vertices03 : sliceAll geometryD6Chunk173Packet.geometry.vertices (geometryD6Chunk173Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

theorem geometryD6Chunk173_vertices_all : sliceLedger geometryD6Chunk173Packet.geometry.vertices (geometryD6Chunk173Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk173_vertices01, geometryD6Chunk173_vertices02, geometryD6Chunk173_vertices03] <;> decide

theorem geometryD6Chunk173_planes01 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk173_planes02 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk173_planes03 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk173_planes04 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk173_planes05 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk173_planes06 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk173_planes07 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk173_planes_all : sliceLedger geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk173_planes01, geometryD6Chunk173_planes02, geometryD6Chunk173_planes03, geometryD6Chunk173_planes04, geometryD6Chunk173_planes05, geometryD6Chunk173_planes06, geometryD6Chunk173_planes07] <;> decide

theorem geometryD6Chunk173_pairs01 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk173_pairs02 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk173_pairs03 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk173_pairs04 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk173_pairs05 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk173_pairs06 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 25 4 = true := by
  decide +kernel

theorem geometryD6Chunk173_pairs_all : sliceLedger (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 0 [5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk173_pairs01, geometryD6Chunk173_pairs02, geometryD6Chunk173_pairs03, geometryD6Chunk173_pairs04, geometryD6Chunk173_pairs05, geometryD6Chunk173_pairs06] <;> decide

end Goldbach.DS6.Finite
