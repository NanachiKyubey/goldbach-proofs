import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part026
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0112Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10478, 10904, 12017, 12181, 12319, 17701], 21⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![507, 507, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 5, 6, 7], ![0, 9, 10, 11, 12, 13], ![0, 9, 14, 11, 12, 13], ![0, 9, 14, 15, 12, 13], ![0, 9, 14, 15, 16, 13], ![0, 14, 8, 5, 6, 7], ![0, 14, 17, 18, 16, 13], ![0, 14, 17, 15, 12, 13], ![0, 14, 17, 15, 16, 13], ![0, 14, 17, 5, 6, 7], ![0, 14, 17, 11, 12, 13], ![0, 14, 17, 18, 6, 7], ![0, 14, 17, 18, 11, 13], ![0, 14, 17, 18, 11, 7], ![0, 19, 17, 18, 16, 13], ![0, 19, 17, 15, 12, 13], ![0, 19, 17, 15, 16, 13], ![0, 19, 9, 10, 12, 13], ![0, 19, 9, 15, 12, 13], ![0, 19, 9, 15, 16, 13]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 19⟩, ⟨0, 15⟩], ⟨0, 42210⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 55⟩], ⟨0, 84420⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨12, 0⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37548⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 58500⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37548⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24444⟩⟩, [0, 1, 2, 3], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 128⟩, ⟨0, 52⟩, ⟨0, 90⟩, ⟨195, 0⟩, ⟨195, 0⟩], ⟨78480, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨5232, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨8, 0⟩], ⟨396, 0⟩⟩, [4, 5, 6, 7], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 14⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨4464, 0⟩⟩, [5, 20], [6, 7, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨4464, 0⟩⟩, [6, 10, 18, 21], [7, 11, 19, 22]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨63, 0⟩, ⟨0, 67⟩, ⟨0, 130⟩, ⟨0, 13⟩], ⟨0, 54936⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 189⟩, ⟨0, 176⟩, ⟨0, 104⟩, ⟨0, 104⟩], ⟨0, 300384⟩⟩, [8], [12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 5⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 1932⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨102, 0⟩, ⟨0, 80⟩, ⟨0, 39⟩, ⟨0, 221⟩], ⟨0, 88944⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 77⟩, ⟨40, 0⟩, ⟨104, 0⟩, ⟨0, 0⟩], ⟨15456, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨867, 0⟩, ⟨0, 771⟩, ⟨0, 680⟩, ⟨0, 1924⟩, ⟨0, 1924⟩], ⟨0, 2584032⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨765, 0⟩, ⟨0, 3213⟩, ⟨0, 600⟩, ⟨0, 4160⟩, ⟨0, 1768⟩], ⟨0, 5106528⟩⟩, [12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 102⟩, ⟨80, 0⟩, ⟨39, 0⟩, ⟨221, 0⟩], ⟨88944, 0⟩⟩, [13], [14, 15, 16]⟩,
      ⟨⟨![⟨1785, 0⟩, ⟨0, 1257⟩, ⟨0, 1400⟩, ⟨0, 3640⟩, ⟨0, 3952⟩], ⟨0, 4951392⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨255, 0⟩, ⟨0, 1071⟩, ⟨0, 200⟩, ⟨0, 520⟩, ⟨0, 1456⟩], ⟨0, 1702176⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨40, 0⟩, ⟨104, 0⟩, ⟨26, 0⟩], ⟨44472, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨14, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [17, 18, 19], [20, 21, 22]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 14, 15, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13], [10, 15, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13], [15, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13], [16, 17, 17, 17, 13, 13, 13, 13, 13, 13], [18, 18, 18, 13, 13, 13, 13, 13, 13], [19, 20, 13, 13, 13, 13, 13, 13], [21, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [22, 22, 23, 23, 23], [10, 23, 23, 23], [23, 23, 23], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583317948139307135380927528561610596411085937048249719324672⟩

theorem w150D6Packet0112_misc : w150D6Packet0112Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0112_vertices01 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0112_vertices02 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0112_vertices03 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0112_vertices04 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0112_vertices05 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0112_vertices_all : sliceLedger w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0112_vertices01, w150D6Packet0112_vertices02, w150D6Packet0112_vertices03, w150D6Packet0112_vertices04, w150D6Packet0112_vertices05] <;> decide

theorem w150D6Packet0112_vertices_all_standard : sliceLedger w150D6Packet0112Packet.geometry.vertices (w150D6Packet0112Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0112_vertices_all

theorem w150D6Packet0112_planes01 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0112_planes02 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0112_planes03 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0112_planes04 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0112_planes05 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0112_planes06 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0112_planes07 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0112_planes08 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0112_planes_all : sliceLedger w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0112_planes01, w150D6Packet0112_planes02, w150D6Packet0112_planes03, w150D6Packet0112_planes04, w150D6Packet0112_planes05, w150D6Packet0112_planes06, w150D6Packet0112_planes07, w150D6Packet0112_planes08] <;> decide

theorem w150D6Packet0112_pairs01 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0112_pairs02 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0112_pairs03 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0112_pairs04 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0112_pairs05 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0112_pairs06 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 20 3 = true := by
  decide +kernel

theorem w150D6Packet0112_pairs_all : sliceLedger (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0112_pairs01, w150D6Packet0112_pairs02, w150D6Packet0112_pairs03, w150D6Packet0112_pairs04, w150D6Packet0112_pairs05, w150D6Packet0112_pairs06] <;> decide

theorem w150D6Packet0112_volumes01 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0112_volumes02 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0112_volumes03 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0112_volumes04 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0112_volumes05 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0112_volumes06 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0112_volumes07 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0112_volumes08 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 2 = true := by
  decide +kernel

theorem w150D6Packet0112_volumes_all : sliceLedger (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0112_volumes01, w150D6Packet0112_volumes02, w150D6Packet0112_volumes03, w150D6Packet0112_volumes04, w150D6Packet0112_volumes05, w150D6Packet0112_volumes06, w150D6Packet0112_volumes07, w150D6Packet0112_volumes08] <;> decide

def w150D6Packet0112 : List (ChamberPacket 5) := [w150D6Packet0112Packet]

theorem w150D6Packet0112_checked : w150D6Packet0112.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0112_misc w150D6Packet0112_vertices_all_standard w150D6Packet0112_planes_all w150D6Packet0112_pairs_all w150D6Packet0112_volumes_all, rfl⟩

theorem w150D6Packet0112_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0112) 32651735040000000000000 747800545500 = true := by decide +kernel


end Goldbach.DS7.Finite
