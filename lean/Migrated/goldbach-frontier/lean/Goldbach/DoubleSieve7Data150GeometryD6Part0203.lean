import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part045
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0203Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8904, 9852, 10740, 11328, 11952, 12024], 18⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 6], ![0, 1, 10, 2, 4, 5], ![0, 1, 10, 2, 9, 5], ![0, 11, 1, 2, 7, 8], ![0, 11, 1, 2, 9, 8], ![0, 11, 1, 10, 2, 9], ![0, 11, 12, 1, 7, 8], ![0, 13, 14, 11, 9, 8], ![0, 13, 14, 11, 12, 8], ![0, 13, 14, 15, 9, 8], ![0, 13, 1, 9, 6, 5], ![0, 13, 1, 9, 8, 6], ![0, 13, 1, 10, 9, 5], ![0, 13, 16, 15, 9, 8], ![0, 13, 16, 9, 6, 5], ![0, 13, 16, 9, 8, 6], ![0, 13, 11, 1, 9, 8], ![0, 13, 11, 1, 10, 9], ![0, 13, 11, 12, 1, 8], ![0, 17, 11, 2, 7, 8], ![0, 17, 11, 2, 9, 8], ![0, 17, 11, 12, 7, 8], ![0, 17, 14, 11, 9, 8], ![0, 17, 14, 11, 12, 8], ![0, 17, 14, 15, 9, 8]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 48⟩], ⟨0, 74124⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨12276, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 49860⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨12132, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 17460⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 99⟩, ⟨0, 130⟩, ⟨0, 112⟩, ⟨0, 121⟩, ⟨0, 99⟩], ⟨0, 329472⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 52⟩, ⟨0, 58⟩, ⟨0, 16⟩, ⟨0, 45⟩], ⟨0, 106236⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 143⟩, ⟨26, 0⟩, ⟨52, 0⟩, ⟨0, 109⟩, ⟨0, 143⟩], ⟨0, 188784⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨195, 0⟩, ⟨221, 0⟩, ⟨60, 0⟩, ⟨195, 0⟩], ⟨419616, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 169⟩, ⟨0, 195⟩, ⟨0, 56⟩, ⟨0, 0⟩], ⟨0, 244440⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 39384⟩⟩, [8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 26040⟩⟩, [8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨44568, 0⟩⟩, [12, 27], [13, 28]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 26⟩], ⟨0, 44568⟩⟩, [12, 13, 27, 28], [14, 29]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩], ⟨0, 30888⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [12, 13, 14], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 21456⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨14508, 0⟩⟩, [15, 19], [16, 20]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩], ⟨42084, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 24⟩], ⟨0, 39852⟩⟩, [15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩], ⟨49284, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 19224⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨66024, 0⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 26⟩], ⟨0, 44568⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨9240, 0⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 12⟩], ⟨0, 35328⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [8, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [20, 21, 22, 22, 22, 23, 23, 23, 19, 19, 19, 19, 19, 19], [21, 22, 22, 22, 23, 23, 23, 19, 19, 19, 19, 19, 19], [22, 22, 22, 23, 23, 23, 19, 19, 19, 19, 19, 19], [24, 24, 25, 25, 25, 19, 19, 19, 19, 19, 19], [20, 25, 25, 25, 19, 19, 19, 19, 19, 19], [25, 25, 25, 19, 19, 19, 19, 19, 19], [26, 27, 19, 19, 19, 19, 19, 19], [27, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19], [28, 29, 30, 30, 30], [29, 30, 30, 30], [30, 30, 30], [14, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901349404544622273694119694611724434252977020044883047439748578895597005736221710745600⟩

theorem w150D6Packet0203_misc : w150D6Packet0203Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0203_vertices01 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0203_vertices02 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0203_vertices03 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0203_vertices04 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0203_vertices05 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0203_vertices_all : sliceLedger w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0203_vertices01, w150D6Packet0203_vertices02, w150D6Packet0203_vertices03, w150D6Packet0203_vertices04, w150D6Packet0203_vertices05] <;> decide

theorem w150D6Packet0203_vertices_all_standard : sliceLedger w150D6Packet0203Packet.geometry.vertices (w150D6Packet0203Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0203_vertices_all

theorem w150D6Packet0203_planes01 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes02 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes03 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes04 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes05 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes06 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes07 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes08 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes09 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes10 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0203_planes11 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0203_planes_all : sliceLedger w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0203_planes01, w150D6Packet0203_planes02, w150D6Packet0203_planes03, w150D6Packet0203_planes04, w150D6Packet0203_planes05, w150D6Packet0203_planes06, w150D6Packet0203_planes07, w150D6Packet0203_planes08, w150D6Packet0203_planes09, w150D6Packet0203_planes10, w150D6Packet0203_planes11] <;> decide

theorem w150D6Packet0203_pairs01 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0203_pairs02 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0203_pairs03 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0203_pairs04 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0203_pairs05 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0203_pairs06 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0203_pairs07 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0203_pairs08 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0203_pairs_all : sliceLedger (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0203_pairs01, w150D6Packet0203_pairs02, w150D6Packet0203_pairs03, w150D6Packet0203_pairs04, w150D6Packet0203_pairs05, w150D6Packet0203_pairs06, w150D6Packet0203_pairs07, w150D6Packet0203_pairs08] <;> decide

theorem w150D6Packet0203_volumes01 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes02 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes03 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes04 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes05 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes06 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes07 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes08 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes09 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes10 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0203_volumes_all : sliceLedger (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0203_volumes01, w150D6Packet0203_volumes02, w150D6Packet0203_volumes03, w150D6Packet0203_volumes04, w150D6Packet0203_volumes05, w150D6Packet0203_volumes06, w150D6Packet0203_volumes07, w150D6Packet0203_volumes08, w150D6Packet0203_volumes09, w150D6Packet0203_volumes10] <;> decide

def w150D6Packet0203 : List (ChamberPacket 5) := [w150D6Packet0203Packet]

theorem w150D6Packet0203_checked : w150D6Packet0203.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0203_misc w150D6Packet0203_vertices_all_standard w150D6Packet0203_planes_all w150D6Packet0203_pairs_all w150D6Packet0203_volumes_all, rfl⟩

theorem w150D6Packet0203_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0203) 32651735040000000000000 172720512000 = true := by decide +kernel


end Goldbach.DS7.Finite
