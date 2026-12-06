import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part39DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk194_misc : geometryD6Chunk194Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk194_vertices01 : sliceAll geometryD6Chunk194Packet.geometry.vertices (geometryD6Chunk194Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk194_vertices02 : sliceAll geometryD6Chunk194Packet.geometry.vertices (geometryD6Chunk194Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk194_vertices03 : sliceAll geometryD6Chunk194Packet.geometry.vertices (geometryD6Chunk194Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

theorem geometryD6Chunk194_vertices_all : sliceLedger geometryD6Chunk194Packet.geometry.vertices (geometryD6Chunk194Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk194_vertices01, geometryD6Chunk194_vertices02, geometryD6Chunk194_vertices03] <;> decide

theorem geometryD6Chunk194_planes01 : sliceAll geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk194_planes02 : sliceAll geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk194_planes03 : sliceAll geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk194_planes04 : sliceAll geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk194_planes_all : sliceLedger geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk194_planes01, geometryD6Chunk194_planes02, geometryD6Chunk194_planes03, geometryD6Chunk194_planes04] <;> decide

theorem geometryD6Chunk194_pairs01 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk194_pairs02 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk194_pairs03 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk194_pairs04 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk194_pairs05 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk194_pairs06 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk194_pairs_all : sliceLedger (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk194_pairs01, geometryD6Chunk194_pairs02, geometryD6Chunk194_pairs03, geometryD6Chunk194_pairs04, geometryD6Chunk194_pairs05, geometryD6Chunk194_pairs06] <;> decide

end Goldbach.DS6.Finite
