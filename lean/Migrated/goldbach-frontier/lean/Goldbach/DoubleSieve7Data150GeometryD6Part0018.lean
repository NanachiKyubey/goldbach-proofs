import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part002
import Goldbach.DoubleSieve7Data150MassD6Part003
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0018Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8712, 10080, 10944, 11484, 11592, 11988], 18⟩, [⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 8, 5, 6, 7], ![0, 1, 11, 12, 2, 7], ![0, 1, 11, 12, 10, 7], ![0, 1, 11, 2, 4, 5], ![0, 1, 11, 2, 5, 7], ![0, 1, 11, 8, 10, 7], ![0, 1, 11, 8, 5, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 5, 6], ![0, 13, 2, 5, 6, 7], ![0, 13, 14, 2, 3, 6], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 15, 2, 7], ![0, 16, 14, 2, 3, 6], ![0, 16, 14, 2, 6, 7], ![0, 16, 14, 15, 2, 7], ![0, 16, 1, 2, 3, 6], ![0, 16, 1, 2, 6, 7], ![0, 16, 1, 12, 2, 7], ![0, 16, 1, 12, 10, 7], ![0, 16, 1, 9, 6, 7], ![0, 16, 1, 9, 10, 7], ![0, 16, 17, 12, 2, 7], ![0, 16, 17, 12, 10, 7], ![0, 16, 17, 15, 2, 7]], [
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 11⟩, ⟨24, 0⟩], ⟨27864, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨36240, 0⟩⟩, [0, 1, 8, 21], [2, 9, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 6, 8, 9, 21, 22, 23, 27], [3, 4, 5, 7, 10, 11, 24, 25, 26, 28]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨44616, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 27, 28], [12, 13, 14, 15, 16, 17, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨27864, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨11100, 0⟩⟩, [3, 25], [4, 26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 54324⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨12276, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 11⟩], ⟨0, 36240⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 13380⟩⟩, [6, 7, 23, 24], [10, 11, 25, 26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 11100⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 16488⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 16488⟩⟩, [12, 13, 15, 18], [14, 16, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 16488⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨40296, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 16488⟩⟩, [15, 16, 18, 19], [17, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨40296, 0⟩⟩, [18, 19, 20], [27, 28, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩], ⟨36240, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨27864, 0⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 9, 9, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18], [16, 17, 17, 17, 17, 17, 17, 18, 18, 18], [17, 17, 17, 17, 17, 17, 18, 18, 18], [1, 19, 19, 2, 2, 20, 20, 20], [19, 19, 2, 2, 20, 20, 20], [2, 10, 10, 20, 20, 20], [10, 10, 20, 20, 20], [6, 20, 20, 20], [20, 20, 20], [2, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558723664997312469583047457392237763640590960577719300972722288387807921458764964691968⟩

theorem w150D6Packet0018_misc : w150D6Packet0018Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0018_vertices01 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0018_vertices02 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0018_vertices03 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0018_vertices04 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0018_vertices05 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0018_vertices_all : sliceLedger w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0018_vertices01, w150D6Packet0018_vertices02, w150D6Packet0018_vertices03, w150D6Packet0018_vertices04, w150D6Packet0018_vertices05] <;> decide

theorem w150D6Packet0018_vertices_all_standard : sliceLedger w150D6Packet0018Packet.geometry.vertices (w150D6Packet0018Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0018_vertices_all

theorem w150D6Packet0018_planes01 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0018_planes02 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0018_planes03 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0018_planes04 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0018_planes05 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0018_planes06 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0018_planes07 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0018_planes_all : sliceLedger w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0018_planes01, w150D6Packet0018_planes02, w150D6Packet0018_planes03, w150D6Packet0018_planes04, w150D6Packet0018_planes05, w150D6Packet0018_planes06, w150D6Packet0018_planes07] <;> decide

theorem w150D6Packet0018_pairs01 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0018_pairs02 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0018_pairs03 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0018_pairs04 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0018_pairs05 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0018_pairs06 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0018_pairs07 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0018_pairs08 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0018_pairs_all : sliceLedger (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0018_pairs01, w150D6Packet0018_pairs02, w150D6Packet0018_pairs03, w150D6Packet0018_pairs04, w150D6Packet0018_pairs05, w150D6Packet0018_pairs06, w150D6Packet0018_pairs07, w150D6Packet0018_pairs08] <;> decide

theorem w150D6Packet0018_volumes01 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes02 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes03 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes04 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes05 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes06 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes07 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes08 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes09 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes10 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0018_volumes_all : sliceLedger (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0018_volumes01, w150D6Packet0018_volumes02, w150D6Packet0018_volumes03, w150D6Packet0018_volumes04, w150D6Packet0018_volumes05, w150D6Packet0018_volumes06, w150D6Packet0018_volumes07, w150D6Packet0018_volumes08, w150D6Packet0018_volumes09, w150D6Packet0018_volumes10] <;> decide

def w150D6Packet0018 : List (ChamberPacket 5) := [w150D6Packet0018Packet]

theorem w150D6Packet0018_checked : w150D6Packet0018.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0018_misc w150D6Packet0018_vertices_all_standard w150D6Packet0018_planes_all w150D6Packet0018_pairs_all w150D6Packet0018_volumes_all, rfl⟩

theorem w150D6Packet0018_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0018) 32651735040000000000000 182424960000 = true := by decide +kernel


end Goldbach.DS7.Finite
