import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part03BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk015_misc : geometryD6Chunk015Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk015_vertices01 : sliceAll geometryD6Chunk015Packet.geometry.vertices (geometryD6Chunk015Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk015_vertices02 : sliceAll geometryD6Chunk015Packet.geometry.vertices (geometryD6Chunk015Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk015_vertices03 : sliceAll geometryD6Chunk015Packet.geometry.vertices (geometryD6Chunk015Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

theorem geometryD6Chunk015_vertices_all : sliceLedger geometryD6Chunk015Packet.geometry.vertices (geometryD6Chunk015Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk015_vertices01, geometryD6Chunk015_vertices02, geometryD6Chunk015_vertices03] <;> decide

theorem geometryD6Chunk015_planes01 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk015_planes02 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk015_planes03 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk015_planes04 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk015_planes05 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk015_planes06 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk015_planes07 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 24 1 = true := by
  decide +kernel

theorem geometryD6Chunk015_planes_all : sliceLedger geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk015_planes01, geometryD6Chunk015_planes02, geometryD6Chunk015_planes03, geometryD6Chunk015_planes04, geometryD6Chunk015_planes05, geometryD6Chunk015_planes06, geometryD6Chunk015_planes07] <;> decide

theorem geometryD6Chunk015_pairs01 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk015_pairs02 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk015_pairs03 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk015_pairs04 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk015_pairs05 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk015_pairs06 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 25 1 = true := by
  decide +kernel

theorem geometryD6Chunk015_pairs_all : sliceLedger (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 0 [5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk015_pairs01, geometryD6Chunk015_pairs02, geometryD6Chunk015_pairs03, geometryD6Chunk015_pairs04, geometryD6Chunk015_pairs05, geometryD6Chunk015_pairs06] <;> decide

end Goldbach.DS6.Finite
