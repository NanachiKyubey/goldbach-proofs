import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part076
import Goldbach.DoubleSieve7Data150MassD6Part077
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0279Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9327, 9741, 10680, 11808, 13296, 17148], 20⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 564, 564, 672, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 13, 14, 15, 16], ![0, 9, 13, 14, 16, 17], ![0, 9, 13, 18, 14, 15], ![0, 9, 10, 15, 11, 12], ![0, 9, 10, 15, 16, 12], ![0, 9, 10, 14, 15, 16], ![0, 9, 10, 14, 16, 17], ![0, 19, 6, 3, 4, 5], ![0, 19, 6, 7, 4, 5], ![0, 19, 6, 7, 8, 5], ![0, 19, 10, 11, 4, 5], ![0, 19, 10, 11, 12, 5], ![0, 19, 10, 3, 4, 5], ![0, 19, 15, 11, 4, 5], ![0, 19, 15, 11, 12, 5], ![0, 19, 15, 7, 4, 5], ![0, 19, 15, 7, 8, 5], ![0, 19, 15, 16, 12, 5], ![0, 19, 15, 16, 8, 5], ![0, 19, 10, 15, 11, 12], ![0, 19, 10, 15, 16, 12], ![0, 19, 10, 14, 15, 16], ![0, 19, 10, 14, 16, 17]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 8736⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 3, 15, 16, 17], [4, 5, 6, 7, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 15, 16, 17], [8, 9, 10, 11, 12, 13, 14, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 12828⟩⟩, [0, 1, 2, 3], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 4368⟩⟩, [1, 15], [2, 3, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 2184⟩⟩, [2, 16, 23], [3, 17, 24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 16⟩], ⟨0, 26784⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [4, 5, 6, 7, 18, 19, 20], [8, 9, 10, 11, 12, 13, 14, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩], ⟨0, 3804⟩⟩, [4, 5, 6, 7], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6696⟩⟩, [5, 18], [6, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨13392, 0⟩⟩, [5, 6, 18, 19], [7, 20]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨32220, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨10500, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30396⟩⟩, [11, 27], [12, 28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32220⟩⟩, [11, 12, 27, 28], [13, 14, 29, 30]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32220⟩⟩, [13, 29], [14, 30]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩], ⟨0, 25656⟩⟩, [15, 16, 17], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 7608⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 16⟩], ⟨10440, 0⟩⟩, [21, 22, 25], [23, 24, 26]⟩,
      ⟨⟨![⟨66, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 272⟩], ⟨0, 129336⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21000⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29, 30]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨0, 30⟩, ⟨0, 255⟩, ⟨0, 255⟩, ⟨0, 272⟩], ⟨0, 436152⟩⟩, [23, 24], [25, 26]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 12, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [4, 4, 1, 1, 1, 18, 18, 18, 18, 18, 18, 2, 2, 2, 2], [5, 1, 1, 1, 18, 18, 18, 18, 18, 18, 2, 2, 2, 2], [1, 1, 1, 18, 18, 18, 18, 18, 18, 2, 2, 2, 2], [9, 10, 19, 19, 19, 19, 19, 19, 7, 7, 7, 7], [10, 19, 19, 19, 19, 19, 19, 7, 7, 7, 7], [19, 19, 19, 19, 19, 19, 7, 7, 7, 7], [20, 21, 21, 22, 22, 23, 23, 23, 23], [21, 21, 22, 22, 23, 23, 23, 23], [5, 24, 24, 23, 23, 23, 23], [24, 24, 23, 23, 23, 23], [21, 23, 23, 23, 23], [23, 23, 23, 23], [15, 16, 16], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347744549230967751617712301059881592866861722452467735306623985236305379356923920384⟩

theorem w150D6Packet0279_misc : w150D6Packet0279Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0279_vertices01 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0279_vertices02 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0279_vertices03 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0279_vertices04 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0279_vertices05 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0279_vertices_all : sliceLedger w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0279_vertices01, w150D6Packet0279_vertices02, w150D6Packet0279_vertices03, w150D6Packet0279_vertices04, w150D6Packet0279_vertices05] <;> decide

theorem w150D6Packet0279_vertices_all_standard : sliceLedger w150D6Packet0279Packet.geometry.vertices (w150D6Packet0279Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0279_vertices_all

theorem w150D6Packet0279_planes01 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0279_planes02 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0279_planes03 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0279_planes04 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0279_planes05 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0279_planes06 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0279_planes07 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0279_planes08 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0279_planes09 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 24 1 = true := by
  decide +kernel

theorem w150D6Packet0279_planes_all : sliceLedger w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0279_planes01, w150D6Packet0279_planes02, w150D6Packet0279_planes03, w150D6Packet0279_planes04, w150D6Packet0279_planes05, w150D6Packet0279_planes06, w150D6Packet0279_planes07, w150D6Packet0279_planes08, w150D6Packet0279_planes09] <;> decide

theorem w150D6Packet0279_pairs01 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0279_pairs02 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0279_pairs03 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0279_pairs04 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0279_pairs05 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0279_pairs06 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0279_pairs07 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0279_pairs08 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 28 3 = true := by
  decide +kernel

theorem w150D6Packet0279_pairs_all : sliceLedger (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0279_pairs01, w150D6Packet0279_pairs02, w150D6Packet0279_pairs03, w150D6Packet0279_pairs04, w150D6Packet0279_pairs05, w150D6Packet0279_pairs06, w150D6Packet0279_pairs07, w150D6Packet0279_pairs08] <;> decide

theorem w150D6Packet0279_volumes01 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes02 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes03 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes04 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes05 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes06 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes07 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes08 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes09 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes10 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes11 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0279_volumes_all : sliceLedger (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0279_volumes01, w150D6Packet0279_volumes02, w150D6Packet0279_volumes03, w150D6Packet0279_volumes04, w150D6Packet0279_volumes05, w150D6Packet0279_volumes06, w150D6Packet0279_volumes07, w150D6Packet0279_volumes08, w150D6Packet0279_volumes09, w150D6Packet0279_volumes10, w150D6Packet0279_volumes11] <;> decide

def w150D6Packet0279 : List (ChamberPacket 5) := [w150D6Packet0279Packet]

theorem w150D6Packet0279_checked : w150D6Packet0279.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0279_misc w150D6Packet0279_vertices_all_standard w150D6Packet0279_planes_all w150D6Packet0279_pairs_all w150D6Packet0279_volumes_all, rfl⟩

theorem w150D6Packet0279_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0279) 32651735040000000000000 896383065600 = true := by decide +kernel


end Goldbach.DS7.Finite
