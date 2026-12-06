import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part47CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk235_misc : geometryD6Chunk235Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk235_vertices01 : sliceAll geometryD6Chunk235Packet.geometry.vertices (geometryD6Chunk235Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk235_vertices02 : sliceAll geometryD6Chunk235Packet.geometry.vertices (geometryD6Chunk235Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk235_vertices03 : sliceAll geometryD6Chunk235Packet.geometry.vertices (geometryD6Chunk235Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

theorem geometryD6Chunk235_vertices_all : sliceLedger geometryD6Chunk235Packet.geometry.vertices (geometryD6Chunk235Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk235_vertices01, geometryD6Chunk235_vertices02, geometryD6Chunk235_vertices03] <;> decide

theorem geometryD6Chunk235_planes01 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk235_planes02 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk235_planes03 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk235_planes04 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk235_planes05 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 16 3 = true := by
  decide +kernel

theorem geometryD6Chunk235_planes_all : sliceLedger geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk235_planes01, geometryD6Chunk235_planes02, geometryD6Chunk235_planes03, geometryD6Chunk235_planes04, geometryD6Chunk235_planes05] <;> decide

theorem geometryD6Chunk235_pairs01 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk235_pairs02 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk235_pairs03 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk235_pairs04 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk235_pairs05 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk235_pairs06 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk235_pairs_all : sliceLedger (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk235_pairs01, geometryD6Chunk235_pairs02, geometryD6Chunk235_pairs03, geometryD6Chunk235_pairs04, geometryD6Chunk235_pairs05, geometryD6Chunk235_pairs06] <;> decide

end Goldbach.DS6.Finite
