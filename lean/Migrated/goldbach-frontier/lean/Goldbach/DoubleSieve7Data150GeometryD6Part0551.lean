import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part158
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0551Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8320, 8364, 11958, 11980, 12030, 12148], 18⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![456, 456, 670, 670, 672, 676], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![1368, 1368, 2012, 2012, 2012, 2028], 3⟩, ⟨![472, 472, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 4, 7, 8], ![0, 1, 9, 4, 5, 7], ![0, 1, 9, 4, 7, 8], ![0, 1, 9, 10, 4, 8], ![0, 1, 9, 10, 11, 8], ![0, 12, 1, 2, 7, 8], ![0, 12, 1, 9, 7, 8], ![0, 12, 1, 9, 11, 8], ![0, 12, 13, 2, 7, 8], ![0, 14, 1, 9, 10, 11], ![0, 14, 12, 1, 9, 11], ![0, 14, 9, 4, 5, 7], ![0, 14, 9, 4, 7, 8], ![0, 14, 9, 10, 4, 8], ![0, 14, 9, 10, 11, 8], ![0, 14, 15, 4, 5, 7], ![0, 14, 15, 4, 7, 8], ![0, 14, 15, 13, 7, 8], ![0, 14, 12, 9, 7, 8], ![0, 14, 12, 9, 11, 8], ![0, 14, 12, 13, 7, 8]], [
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 11712⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 11712⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 5856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [12, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 4⟩], ⟨0, 11712⟩⟩, [2, 4], [3, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 5⟩], ⟨0, 11712⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 17568⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 3⟩], ⟨0, 2928⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 2⟩, ⟨0, 10⟩, ⟨0, 5⟩], ⟨0, 15960⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2928⟩⟩, [8, 9, 10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [8, 9, 10, 11], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2928⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 25404⟩⟩, [12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨10, 0⟩, ⟨9, 0⟩, ⟨7, 0⟩, ⟨11, 0⟩], ⟨25404, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨10, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩, ⟨10, 0⟩], ⟨25404, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 10⟩, ⟨0, 7⟩, ⟨0, 10⟩, ⟨0, 10⟩], ⟨0, 25404⟩⟩, [14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩, ⟨7, 0⟩, ⟨11, 0⟩], ⟨25404, 0⟩⟩, [14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨27, 0⟩, ⟨27, 0⟩, ⟨23, 0⟩, ⟨31, 0⟩], ⟨76212, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨32, 0⟩], ⟨76212, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨25404, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 13⟩, ⟨0, 5⟩, ⟨0, 13⟩, ⟨0, 9⟩], ⟨0, 25404⟩⟩, [21, 22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 10, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [10, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 17, 17, 18, 18, 18, 19, 19, 19], [17, 17, 18, 18, 18, 19, 19, 19], [20, 18, 18, 18, 19, 19, 19], [18, 18, 18, 19, 19, 19], [21, 22, 23, 23, 23], [22, 23, 23, 23], [23, 23, 23], [24, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨25, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840808720041893728581616925195481826918391833330387855953887232⟩

theorem w150D6Packet0551_misc : w150D6Packet0551Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0551_vertices01 : sliceAll w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0551_vertices02 : sliceAll w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0551_vertices03 : sliceAll w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0551_vertices04 : sliceAll w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0551_vertices_all : sliceLedger w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0551_vertices01, w150D6Packet0551_vertices02, w150D6Packet0551_vertices03, w150D6Packet0551_vertices04] <;> decide

theorem w150D6Packet0551_vertices_all_standard : sliceLedger w150D6Packet0551Packet.geometry.vertices (w150D6Packet0551Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0551_vertices_all

theorem w150D6Packet0551_planes01 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0551_planes02 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0551_planes03 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0551_planes04 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0551_planes05 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0551_planes06 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0551_planes07 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0551_planes08 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0551_planes09 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 24 2 = true := by
  decide +kernel

theorem w150D6Packet0551_planes_all : sliceLedger w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0551_planes01, w150D6Packet0551_planes02, w150D6Packet0551_planes03, w150D6Packet0551_planes04, w150D6Packet0551_planes05, w150D6Packet0551_planes06, w150D6Packet0551_planes07, w150D6Packet0551_planes08, w150D6Packet0551_planes09] <;> decide

theorem w150D6Packet0551_pairs01 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0551_pairs02 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0551_pairs03 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0551_pairs04 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0551_pairs05 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0551_pairs06 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0551_pairs_all : sliceLedger (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0551_pairs01, w150D6Packet0551_pairs02, w150D6Packet0551_pairs03, w150D6Packet0551_pairs04, w150D6Packet0551_pairs05, w150D6Packet0551_pairs06] <;> decide

theorem w150D6Packet0551_volumes01 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0551_volumes02 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0551_volumes03 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0551_volumes04 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0551_volumes05 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0551_volumes06 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0551_volumes07 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0551_volumes08 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0551_volumes_all : sliceLedger (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0551_volumes01, w150D6Packet0551_volumes02, w150D6Packet0551_volumes03, w150D6Packet0551_volumes04, w150D6Packet0551_volumes05, w150D6Packet0551_volumes06, w150D6Packet0551_volumes07, w150D6Packet0551_volumes08] <;> decide

def w150D6Packet0551 : List (ChamberPacket 5) := [w150D6Packet0551Packet]

theorem w150D6Packet0551_checked : w150D6Packet0551.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0551_misc w150D6Packet0551_vertices_all_standard w150D6Packet0551_planes_all w150D6Packet0551_pairs_all w150D6Packet0551_volumes_all, rfl⟩

theorem w150D6Packet0551_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0551) 32651735040000000000000 86092800 = true := by decide +kernel


end Goldbach.DS7.Finite
