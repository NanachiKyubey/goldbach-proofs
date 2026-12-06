import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part028
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0121Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9299, 10073, 10853, 11005, 11389, 15781], 19⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 4], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 9, 10, 11, 12, 13], ![0, 9, 10, 12, 14, 15], ![0, 9, 10, 12, 13, 15], ![0, 9, 16, 10, 14, 15], ![0, 17, 11, 12, 4, 5], ![0, 17, 11, 12, 13, 5], ![0, 17, 11, 3, 4, 5], ![0, 17, 2, 3, 4, 5], ![0, 17, 10, 11, 12, 13], ![0, 17, 10, 12, 14, 15], ![0, 17, 10, 12, 13, 15], ![0, 16, 17, 10, 14, 15]], [
      ⟨⟨![⟨9, 0⟩, ⟨5, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨33084, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24444⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37548⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 58500⟩⟩, [0, 1, 2, 3], [15]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 19⟩, ⟨0, 15⟩], ⟨0, 42210⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 5⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 56520⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨14, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨5, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨1932, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨0, 8⟩], ⟨0, 396⟩⟩, [4, 5, 6, 7], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨4464, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨153, 0⟩, ⟨0, 328⟩, ⟨0, 120⟩, ⟨0, 832⟩, ⟨0, 39⟩], ⟨0, 670212⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 765⟩, ⟨1640, 0⟩, ⟨2992, 0⟩, ⟨1768, 0⟩, ⟨195, 0⟩], ⟨3351060, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨72, 0⟩, ⟨176, 0⟩, ⟨104, 0⟩, ⟨0, 13⟩], ⟨169812, 0⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨64, 0⟩, ⟨0, 40⟩, ⟨0, 104⟩, ⟨0, 13⟩], ⟨0, 29964⟩⟩, [8, 9, 10], [12, 13, 14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 5232⟩⟩, [8, 9, 10, 11, 12, 13, 14], [15]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨63, 0⟩, ⟨0, 67⟩, ⟨0, 130⟩, ⟨0, 13⟩], ⟨0, 54936⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 67⟩, ⟨0, 80⟩, ⟨0, 208⟩, ⟨0, 221⟩], ⟨0, 277548⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 102⟩, ⟨80, 0⟩, ⟨39, 0⟩, ⟨221, 0⟩], ⟨88944, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [4, 5, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [5, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9], [10, 7, 8, 8, 8, 8, 8, 8, 8, 9], [7, 8, 8, 8, 8, 8, 8, 8, 9], [8, 8, 8, 8, 8, 8, 8, 9], [11, 12, 13, 14, 14, 14, 15], [12, 13, 14, 14, 14, 15], [13, 14, 14, 14, 15], [16, 16, 16, 15], [17, 17, 15], [18, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583317181891536702436498349388097021256494127678688627523584⟩

theorem w150D6Packet0121_misc : w150D6Packet0121Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0121_vertices01 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0121_vertices02 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0121_vertices03 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0121_vertices04 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0121_vertices05 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0121_vertices_all : sliceLedger w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0121_vertices01, w150D6Packet0121_vertices02, w150D6Packet0121_vertices03, w150D6Packet0121_vertices04, w150D6Packet0121_vertices05] <;> decide

theorem w150D6Packet0121_vertices_all_standard : sliceLedger w150D6Packet0121Packet.geometry.vertices (w150D6Packet0121Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0121_vertices_all

theorem w150D6Packet0121_planes01 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0121_planes02 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0121_planes03 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0121_planes04 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0121_planes05 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0121_planes06 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0121_planes07 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0121_planes_all : sliceLedger w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0121_planes01, w150D6Packet0121_planes02, w150D6Packet0121_planes03, w150D6Packet0121_planes04, w150D6Packet0121_planes05, w150D6Packet0121_planes06, w150D6Packet0121_planes07] <;> decide

theorem w150D6Packet0121_pairs01 : sliceAll (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0121_pairs02 : sliceAll (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0121_pairs03 : sliceAll (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0121_pairs04 : sliceAll (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0121_pairs_all : sliceLedger (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0121_pairs01, w150D6Packet0121_pairs02, w150D6Packet0121_pairs03, w150D6Packet0121_pairs04] <;> decide

theorem w150D6Packet0121_volumes01 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0121_volumes02 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0121_volumes03 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0121_volumes04 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0121_volumes05 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0121_volumes06 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0121_volumes_all : sliceLedger (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0121_volumes01, w150D6Packet0121_volumes02, w150D6Packet0121_volumes03, w150D6Packet0121_volumes04, w150D6Packet0121_volumes05, w150D6Packet0121_volumes06] <;> decide

def w150D6Packet0121 : List (ChamberPacket 5) := [w150D6Packet0121Packet]

theorem w150D6Packet0121_checked : w150D6Packet0121.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0121_misc w150D6Packet0121_vertices_all_standard w150D6Packet0121_planes_all w150D6Packet0121_pairs_all w150D6Packet0121_volumes_all, rfl⟩

theorem w150D6Packet0121_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0121) 32651735040000000000000 1416999436200 = true := by decide +kernel


end Goldbach.DS7.Finite
