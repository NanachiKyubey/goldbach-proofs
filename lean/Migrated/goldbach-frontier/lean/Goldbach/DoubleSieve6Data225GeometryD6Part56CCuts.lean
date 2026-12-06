import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part56CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk280_misc : geometryD6Chunk280Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk280_vertices01 : sliceAll geometryD6Chunk280Packet.geometry.vertices (geometryD6Chunk280Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk280_vertices02 : sliceAll geometryD6Chunk280Packet.geometry.vertices (geometryD6Chunk280Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk280_vertices03 : sliceAll geometryD6Chunk280Packet.geometry.vertices (geometryD6Chunk280Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

theorem geometryD6Chunk280_vertices_all : sliceLedger geometryD6Chunk280Packet.geometry.vertices (geometryD6Chunk280Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk280_vertices01, geometryD6Chunk280_vertices02, geometryD6Chunk280_vertices03] <;> decide

theorem geometryD6Chunk280_planes01 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk280_planes02 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk280_planes03 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk280_planes04 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk280_planes05 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk280_planes06 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk280_planes07 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk280_planes08 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 28 3 = true := by
  decide +kernel

theorem geometryD6Chunk280_planes_all : sliceLedger geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk280_planes01, geometryD6Chunk280_planes02, geometryD6Chunk280_planes03, geometryD6Chunk280_planes04, geometryD6Chunk280_planes05, geometryD6Chunk280_planes06, geometryD6Chunk280_planes07, geometryD6Chunk280_planes08] <;> decide

theorem geometryD6Chunk280_pairs01 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk280_pairs02 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk280_pairs03 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk280_pairs04 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk280_pairs05 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk280_pairs06 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk280_pairs07 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 30 4 = true := by
  decide +kernel

theorem geometryD6Chunk280_pairs_all : sliceLedger (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk280_pairs01, geometryD6Chunk280_pairs02, geometryD6Chunk280_pairs03, geometryD6Chunk280_pairs04, geometryD6Chunk280_pairs05, geometryD6Chunk280_pairs06, geometryD6Chunk280_pairs07] <;> decide

end Goldbach.DS6.Finite
