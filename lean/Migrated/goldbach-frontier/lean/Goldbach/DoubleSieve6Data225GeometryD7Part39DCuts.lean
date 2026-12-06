import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part39DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk194_misc : geometryD7Chunk194Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk194_vertices01 : sliceAll geometryD7Chunk194Packet.geometry.vertices (geometryD7Chunk194Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk194_vertices02 : sliceAll geometryD7Chunk194Packet.geometry.vertices (geometryD7Chunk194Packet.vertexTest compactGrid) 7 6 = true := by
  decide +kernel

theorem geometryD7Chunk194_vertices_all : sliceLedger geometryD7Chunk194Packet.geometry.vertices (geometryD7Chunk194Packet.vertexTest compactGrid) 0 [7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk194_vertices01, geometryD7Chunk194_vertices02] <;> decide

theorem geometryD7Chunk194_planes01 : sliceAll geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk194_planes02 : sliceAll geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk194_planes03 : sliceAll geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk194_planes04 : sliceAll geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 12 1 = true := by
  decide +kernel

theorem geometryD7Chunk194_planes_all : sliceLedger geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 0 [4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk194_planes01, geometryD7Chunk194_planes02, geometryD7Chunk194_planes03, geometryD7Chunk194_planes04] <;> decide

theorem geometryD7Chunk194_pairs01 : sliceAll (List.range geometryD7Chunk194Packet.geometry.faces.length) geometryD7Chunk194Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk194_pairs02 : sliceAll (List.range geometryD7Chunk194Packet.geometry.faces.length) geometryD7Chunk194Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk194_pairs03 : sliceAll (List.range geometryD7Chunk194Packet.geometry.faces.length) geometryD7Chunk194Packet.pairTests 10 1 = true := by
  decide +kernel

theorem geometryD7Chunk194_pairs_all : sliceLedger (List.range geometryD7Chunk194Packet.geometry.faces.length) geometryD7Chunk194Packet.pairTests 0 [5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk194_pairs01, geometryD7Chunk194_pairs02, geometryD7Chunk194_pairs03] <;> decide

end Goldbach.DS6.Finite
