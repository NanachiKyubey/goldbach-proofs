import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part045
import Goldbach.DoubleSieve7Data150MassD6Part046
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0205Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9132, 9696, 10536, 11460, 11952, 12024], 18⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 12, 4, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 14, 6, 7, 5], ![0, 10, 14, 6, 4, 5], ![0, 10, 14, 12, 4, 5], ![0, 10, 14, 12, 13, 5], ![0, 10, 14, 15, 7, 5], ![0, 10, 14, 15, 13, 5], ![0, 16, 8, 9, 7, 5], ![0, 16, 8, 6, 7, 5], ![0, 16, 8, 6, 4, 5], ![0, 16, 14, 6, 7, 5], ![0, 16, 14, 6, 4, 5], ![0, 16, 14, 12, 4, 5], ![0, 16, 14, 12, 13, 5], ![0, 16, 14, 15, 7, 5], ![0, 16, 14, 15, 13, 5], ![0, 16, 17, 9, 7, 5], ![0, 16, 17, 15, 7, 5], ![0, 16, 17, 15, 13, 5]], [
      ⟨⟨![⟨10, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨24, 0⟩], ⟨40968, 0⟩⟩, [0, 6], [1, 2, 7, 8]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨10, 0⟩], ⟨31728, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19, 20, 27], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 28, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18840, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 12⟩], ⟨0, 20484⟩⟩, [1, 4, 7, 12, 19, 21], [2, 5, 8, 13, 20, 22]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩], ⟨0, 15864⟩⟩, [3, 18], [4, 5, 19, 20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 7, 8, 12, 13, 16, 21, 22, 25, 28], [9, 10, 11, 14, 15, 17, 23, 24, 26, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 25056⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨27672, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨36252, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7812⟩⟩, [10, 14, 23], [11, 15, 24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 12528⟩⟩, [12, 13, 21, 22], [16, 17, 25, 26]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨36252, 0⟩⟩, [14, 15, 23, 24], [16, 17, 25, 26]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18840, 0⟩⟩, [18, 19, 20], [27, 28, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨27672, 0⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [4, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [4, 6, 6, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 5, 2, 2, 2, 2, 2, 2, 14, 14, 14], [4, 2, 2, 2, 2, 2, 2, 14, 14, 14], [2, 2, 2, 2, 2, 2, 14, 14, 14], [4, 6, 6, 12, 12, 15, 15, 15], [6, 6, 12, 12, 15, 15, 15], [11, 13, 13, 15, 15, 15], [13, 13, 15, 15, 15], [6, 15, 15, 15], [15, 15, 15], [2, 2], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901349404544622273694119694611724434255899309695698500296373837057447148035018881761280⟩

theorem w150D6Packet0205_misc : w150D6Packet0205Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0205_vertices01 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0205_vertices02 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0205_vertices03 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0205_vertices04 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0205_vertices05 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0205_vertices_all : sliceLedger w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0205_vertices01, w150D6Packet0205_vertices02, w150D6Packet0205_vertices03, w150D6Packet0205_vertices04, w150D6Packet0205_vertices05] <;> decide

theorem w150D6Packet0205_vertices_all_standard : sliceLedger w150D6Packet0205Packet.geometry.vertices (w150D6Packet0205Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0205_vertices_all

theorem w150D6Packet0205_planes01 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0205_planes02 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0205_planes03 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0205_planes04 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0205_planes05 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0205_planes06 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0205_planes_all : sliceLedger w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0205_planes01, w150D6Packet0205_planes02, w150D6Packet0205_planes03, w150D6Packet0205_planes04, w150D6Packet0205_planes05, w150D6Packet0205_planes06] <;> decide

theorem w150D6Packet0205_pairs01 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0205_pairs02 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0205_pairs03 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0205_pairs04 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0205_pairs05 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0205_pairs06 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0205_pairs07 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0205_pairs08 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0205_pairs_all : sliceLedger (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0205_pairs01, w150D6Packet0205_pairs02, w150D6Packet0205_pairs03, w150D6Packet0205_pairs04, w150D6Packet0205_pairs05, w150D6Packet0205_pairs06, w150D6Packet0205_pairs07, w150D6Packet0205_pairs08] <;> decide

theorem w150D6Packet0205_volumes01 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes02 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes03 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes04 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes05 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes06 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes07 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes08 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes09 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes10 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0205_volumes_all : sliceLedger (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0205_volumes01, w150D6Packet0205_volumes02, w150D6Packet0205_volumes03, w150D6Packet0205_volumes04, w150D6Packet0205_volumes05, w150D6Packet0205_volumes06, w150D6Packet0205_volumes07, w150D6Packet0205_volumes08, w150D6Packet0205_volumes09, w150D6Packet0205_volumes10] <;> decide

def w150D6Packet0205 : List (ChamberPacket 5) := [w150D6Packet0205Packet]

theorem w150D6Packet0205_checked : w150D6Packet0205.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0205_misc w150D6Packet0205_vertices_all_standard w150D6Packet0205_planes_all w150D6Packet0205_pairs_all w150D6Packet0205_volumes_all, rfl⟩

theorem w150D6Packet0205_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0205) 32651735040000000000000 150465600000 = true := by decide +kernel


end Goldbach.DS7.Finite
