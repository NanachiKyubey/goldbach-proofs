import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part046
import Goldbach.DoubleSieve7Data150MassD6Part047
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0209Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9330, 9426, 10854, 11214, 11952, 12024], 18⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 9, 5, 10], ![0, 1, 8, 4, 5, 10], ![0, 1, 8, 4, 11, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 4, 11, 10], ![0, 1, 3, 12, 11, 10], ![0, 13, 14, 9, 7, 5], ![0, 13, 14, 9, 5, 10], ![0, 13, 14, 15, 9, 10], ![0, 13, 8, 6, 4, 5], ![0, 13, 8, 6, 7, 5], ![0, 13, 8, 9, 7, 5], ![0, 13, 8, 9, 5, 10], ![0, 13, 8, 4, 5, 10], ![0, 13, 8, 4, 11, 10], ![0, 13, 16, 8, 9, 10], ![0, 13, 16, 8, 11, 10], ![0, 13, 16, 15, 9, 10], ![0, 17, 1, 8, 9, 10], ![0, 17, 1, 8, 11, 10], ![0, 17, 1, 12, 11, 10], ![0, 17, 16, 8, 9, 10], ![0, 17, 16, 8, 11, 10], ![0, 17, 16, 15, 9, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 28⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 54960⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18840, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [1, 3, 15], [2, 4, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 28⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 43⟩], ⟨0, 74760⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨32, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨33240, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [3, 4, 5, 6, 7, 8, 24, 25], [9, 10, 11, 26]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18840, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [5, 6, 17, 18, 21, 24, 27], [7, 8, 19, 20, 22, 25, 28]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨56, 0⟩, ⟨28, 0⟩, ⟨41, 0⟩, ⟨65, 0⟩], ⟨119640, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩, ⟨48, 0⟩], ⟨69660, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩, ⟨20, 0⟩], ⟨51180, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨36252, 0⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨27672, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 31⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 71856⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 25056⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 25056⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨11, 0⟩, ⟨0, 3⟩, ⟨12, 0⟩, ⟨24, 0⟩], ⟨25344, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [21, 22, 27, 28], [23, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [11, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [12, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [14, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [5, 19, 19, 20, 20, 21, 21, 21, 18, 18, 18, 18, 18, 18], [19, 19, 20, 20, 21, 21, 21, 18, 18, 18, 18, 18, 18], [22, 10, 10, 21, 21, 21, 18, 18, 18, 18, 18, 18], [10, 10, 21, 21, 21, 18, 18, 18, 18, 18, 18], [23, 21, 21, 21, 18, 18, 18, 18, 18, 18], [21, 21, 21, 18, 18, 18, 18, 18, 18], [10, 24, 18, 18, 18, 18, 18, 18], [24, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [10, 8, 3, 3, 3], [8, 3, 3, 3], [3, 3, 3], [10, 24], [24], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521216442540538521378557185774070819350972253870453756769861632⟩

theorem w150D6Packet0209_misc : w150D6Packet0209Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0209_vertices01 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0209_vertices02 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0209_vertices03 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0209_vertices04 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0209_vertices05 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0209_vertices_all : sliceLedger w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0209_vertices01, w150D6Packet0209_vertices02, w150D6Packet0209_vertices03, w150D6Packet0209_vertices04, w150D6Packet0209_vertices05] <;> decide

theorem w150D6Packet0209_vertices_all_standard : sliceLedger w150D6Packet0209Packet.geometry.vertices (w150D6Packet0209Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0209_vertices_all

theorem w150D6Packet0209_planes01 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0209_planes02 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0209_planes03 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0209_planes04 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0209_planes05 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0209_planes06 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0209_planes07 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0209_planes08 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0209_planes09 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 24 1 = true := by
  decide +kernel

theorem w150D6Packet0209_planes_all : sliceLedger w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0209_planes01, w150D6Packet0209_planes02, w150D6Packet0209_planes03, w150D6Packet0209_planes04, w150D6Packet0209_planes05, w150D6Packet0209_planes06, w150D6Packet0209_planes07, w150D6Packet0209_planes08, w150D6Packet0209_planes09] <;> decide

theorem w150D6Packet0209_pairs01 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0209_pairs02 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0209_pairs03 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0209_pairs04 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0209_pairs05 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0209_pairs06 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0209_pairs07 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0209_pairs08 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0209_pairs_all : sliceLedger (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0209_pairs01, w150D6Packet0209_pairs02, w150D6Packet0209_pairs03, w150D6Packet0209_pairs04, w150D6Packet0209_pairs05, w150D6Packet0209_pairs06, w150D6Packet0209_pairs07, w150D6Packet0209_pairs08] <;> decide

theorem w150D6Packet0209_volumes01 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes02 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes03 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes04 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes05 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes06 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes07 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes08 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes09 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes10 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0209_volumes_all : sliceLedger (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0209_volumes01, w150D6Packet0209_volumes02, w150D6Packet0209_volumes03, w150D6Packet0209_volumes04, w150D6Packet0209_volumes05, w150D6Packet0209_volumes06, w150D6Packet0209_volumes07, w150D6Packet0209_volumes08, w150D6Packet0209_volumes09, w150D6Packet0209_volumes10] <;> decide

def w150D6Packet0209 : List (ChamberPacket 5) := [w150D6Packet0209Packet]

theorem w150D6Packet0209_checked : w150D6Packet0209.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0209_misc w150D6Packet0209_vertices_all_standard w150D6Packet0209_planes_all w150D6Packet0209_pairs_all w150D6Packet0209_volumes_all, rfl⟩

theorem w150D6Packet0209_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0209) 32651735040000000000000 37455436800 = true := by decide +kernel


end Goldbach.DS7.Finite
