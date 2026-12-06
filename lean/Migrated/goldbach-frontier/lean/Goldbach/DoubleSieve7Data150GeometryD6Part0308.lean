import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part085
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0308Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9134, 9326, 11010, 11066, 12120, 12144], 18⟩, [⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 9, 6, 4], ![0, 1, 2, 9, 7, 4], ![0, 1, 7, 8, 5, 10], ![0, 1, 7, 4, 5, 10], ![0, 1, 7, 4, 11, 10], ![0, 1, 12, 9, 6, 4], ![0, 1, 12, 9, 7, 4], ![0, 1, 12, 7, 4, 11], ![0, 13, 1, 3, 4, 5], ![0, 13, 1, 3, 6, 4], ![0, 13, 1, 4, 5, 10], ![0, 13, 1, 4, 11, 10], ![0, 13, 1, 12, 6, 4], ![0, 13, 1, 12, 4, 11], ![0, 13, 14, 1, 11, 10], ![0, 13, 14, 1, 12, 11], ![0, 13, 14, 15, 12, 11], ![0, 13, 16, 12, 6, 4], ![0, 13, 16, 12, 4, 11], ![0, 13, 16, 15, 12, 11], ![0, 17, 12, 9, 6, 4], ![0, 17, 12, 9, 7, 4], ![0, 17, 12, 7, 4, 11], ![0, 17, 16, 12, 6, 4], ![0, 17, 16, 12, 4, 11], ![0, 17, 16, 15, 12, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [0, 12], [1, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 4, 9, 24], [2, 3, 5, 10, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10, 12, 13, 16, 21, 24, 25, 27], [6, 7, 8, 11, 14, 15, 17, 22, 26, 28]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 30⟩, ⟨0, 31⟩, ⟨0, 46⟩, ⟨0, 77⟩], ⟨0, 137484⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨28116, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 8⟩, ⟨14, 0⟩], ⟨8748, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 16⟩, ⟨0, 17⟩], ⟨0, 12744⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 22⟩, ⟨0, 14⟩], ⟨0, 49464⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨16, 0⟩, ⟨38, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨53784, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 44⟩, ⟨0, 73⟩], ⟨0, 129168⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 141⟩, ⟨0, 94⟩, ⟨0, 96⟩, ⟨0, 143⟩, ⟨0, 188⟩], ⟨0, 393492⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [12, 13, 14, 15, 16, 17, 21, 22, 27, 28], [18, 19, 20, 23, 29]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 62292⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨132696, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 90⟩, ⟨0, 90⟩, ⟨0, 139⟩, ⟨0, 180⟩], ⟨0, 376860⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨42, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 10956⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 12⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 26988⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨92, 0⟩], ⟨164280, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [11, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [0, 3, 3, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [3, 3, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 17, 17, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [17, 17, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [3, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [18, 19, 20, 20, 20, 15, 15, 15, 15, 15, 15], [19, 20, 20, 20, 15, 15, 15, 15, 15, 15], [20, 20, 20, 15, 15, 15, 15, 15, 15], [3, 13, 15, 15, 15, 15, 15, 15], [13, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [1, 3, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [3, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072661325749482140204509729926399582935064303888402024096998960411667726528465554374656⟩

theorem w150D6Packet0308_misc : w150D6Packet0308Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0308_vertices01 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0308_vertices02 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0308_vertices03 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0308_vertices04 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0308_vertices05 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0308_vertices_all : sliceLedger w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0308_vertices01, w150D6Packet0308_vertices02, w150D6Packet0308_vertices03, w150D6Packet0308_vertices04, w150D6Packet0308_vertices05] <;> decide

theorem w150D6Packet0308_vertices_all_standard : sliceLedger w150D6Packet0308Packet.geometry.vertices (w150D6Packet0308Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0308_vertices_all

theorem w150D6Packet0308_planes01 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0308_planes02 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0308_planes03 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0308_planes04 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0308_planes05 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0308_planes06 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0308_planes07 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0308_planes_all : sliceLedger w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0308_planes01, w150D6Packet0308_planes02, w150D6Packet0308_planes03, w150D6Packet0308_planes04, w150D6Packet0308_planes05, w150D6Packet0308_planes06, w150D6Packet0308_planes07] <;> decide

theorem w150D6Packet0308_pairs01 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0308_pairs02 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0308_pairs03 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0308_pairs04 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0308_pairs05 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0308_pairs06 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0308_pairs07 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0308_pairs08 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0308_pairs_all : sliceLedger (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0308_pairs01, w150D6Packet0308_pairs02, w150D6Packet0308_pairs03, w150D6Packet0308_pairs04, w150D6Packet0308_pairs05, w150D6Packet0308_pairs06, w150D6Packet0308_pairs07, w150D6Packet0308_pairs08] <;> decide

theorem w150D6Packet0308_volumes01 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes02 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes03 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes04 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes05 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes06 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes07 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes08 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes09 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes10 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0308_volumes_all : sliceLedger (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0308_volumes01, w150D6Packet0308_volumes02, w150D6Packet0308_volumes03, w150D6Packet0308_volumes04, w150D6Packet0308_volumes05, w150D6Packet0308_volumes06, w150D6Packet0308_volumes07, w150D6Packet0308_volumes08, w150D6Packet0308_volumes09, w150D6Packet0308_volumes10] <;> decide

def w150D6Packet0308 : List (ChamberPacket 5) := [w150D6Packet0308Packet]

theorem w150D6Packet0308_checked : w150D6Packet0308.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0308_misc w150D6Packet0308_vertices_all_standard w150D6Packet0308_planes_all w150D6Packet0308_pairs_all w150D6Packet0308_volumes_all, rfl⟩

theorem w150D6Packet0308_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0308) 32651735040000000000000 1715788800 = true := by decide +kernel


end Goldbach.DS7.Finite
