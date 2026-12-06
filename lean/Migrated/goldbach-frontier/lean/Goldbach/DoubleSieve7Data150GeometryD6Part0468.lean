import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part132
import Goldbach.DoubleSieve7Data150MassD6Part133
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0468Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12108, 12588, 13548, 15936, 16032, 16188], 24⟩, [⟨![528, 528, 528, 672, 672, 672], 1⟩, ⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![1580, 1580, 1580, 2016, 2016, 2028], 3⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 2, 4, 5], ![0, 10, 1, 2, 7, 5], ![0, 10, 1, 9, 4, 5], ![0, 10, 11, 12, 2, 7], ![0, 10, 11, 12, 13, 7], ![0, 10, 11, 1, 2, 7], ![0, 10, 14, 2, 4, 5], ![0, 10, 14, 2, 7, 5], ![0, 10, 14, 12, 2, 7], ![0, 10, 14, 12, 13, 7], ![0, 10, 14, 15, 7, 5], ![0, 10, 14, 15, 13, 7], ![0, 16, 14, 2, 4, 5], ![0, 16, 14, 2, 7, 5], ![0, 16, 14, 12, 2, 7], ![0, 16, 14, 12, 13, 7], ![0, 16, 14, 15, 7, 5], ![0, 16, 14, 15, 13, 7], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 5], ![0, 16, 2, 7, 6, 5], ![0, 16, 17, 15, 7, 5], ![0, 16, 17, 15, 13, 7], ![0, 16, 17, 7, 6, 5]], [
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 41⟩], ⟨0, 0⟩⟩, [0, 3, 24], [1, 4, 25]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨147, 0⟩, ⟨141, 0⟩, ⟨135, 0⟩, ⟨100, 0⟩], ⟨381264, 0⟩⟩, [0, 1, 24, 25], [2, 26]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 144⟩, ⟨0, 144⟩, ⟨0, 135⟩, ⟨0, 100⟩], ⟨0, 381264⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨44976, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 41⟩, ⟨41, 0⟩], ⟨0, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨129, 0⟩, ⟨123, 0⟩, ⟨123, 0⟩, ⟨82, 0⟩], ⟨332592, 0⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 126⟩, ⟨0, 126⟩, ⟨0, 123⟩, ⟨0, 82⟩], ⟨0, 332592⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [6, 7, 8, 12, 13, 16, 18, 19, 22, 27], [9, 10, 11, 14, 15, 17, 20, 21, 23, 28]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨118704, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨4416, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨102480, 0⟩⟩, [9, 14, 20], [10, 15, 21]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 102480⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨13248, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨118704, 0⟩⟩, [12, 13, 18, 19], [16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨13248, 0⟩⟩, [14, 15, 20, 21], [16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 8112⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨13248, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨134928, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 13, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [12, 13, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [13, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [6, 8, 8, 14, 14, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [8, 8, 14, 14, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [6, 8, 8, 14, 14, 16, 16, 16, 17, 17, 17], [8, 8, 14, 14, 16, 16, 16, 17, 17, 17], [11, 15, 15, 16, 16, 16, 17, 17, 17], [15, 15, 16, 16, 16, 17, 17, 17], [8, 16, 16, 16, 17, 17, 17], [16, 16, 16, 17, 17, 17], [0, 1, 18, 18, 18], [1, 18, 18, 18], [18, 18, 18], [8, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨6, by decide⟩],
    161390602950985728260058146049113980438373580805535645974243452715839085241526457099556935750655420602985036527666462720⟩

theorem w150D6Packet0468_misc : w150D6Packet0468Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0468_vertices01 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0468_vertices02 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0468_vertices03 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0468_vertices04 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0468_vertices05 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0468_vertices_all : sliceLedger w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0468_vertices01, w150D6Packet0468_vertices02, w150D6Packet0468_vertices03, w150D6Packet0468_vertices04, w150D6Packet0468_vertices05] <;> decide

theorem w150D6Packet0468_vertices_all_standard : sliceLedger w150D6Packet0468Packet.geometry.vertices (w150D6Packet0468Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0468_vertices_all

theorem w150D6Packet0468_planes01 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0468_planes02 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0468_planes03 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0468_planes04 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0468_planes05 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0468_planes06 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0468_planes07 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0468_planes_all : sliceLedger w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0468_planes01, w150D6Packet0468_planes02, w150D6Packet0468_planes03, w150D6Packet0468_planes04, w150D6Packet0468_planes05, w150D6Packet0468_planes06, w150D6Packet0468_planes07] <;> decide

theorem w150D6Packet0468_pairs01 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0468_pairs02 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0468_pairs03 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0468_pairs04 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0468_pairs05 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0468_pairs06 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0468_pairs07 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0468_pairs08 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0468_pairs_all : sliceLedger (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0468_pairs01, w150D6Packet0468_pairs02, w150D6Packet0468_pairs03, w150D6Packet0468_pairs04, w150D6Packet0468_pairs05, w150D6Packet0468_pairs06, w150D6Packet0468_pairs07, w150D6Packet0468_pairs08] <;> decide

theorem w150D6Packet0468_volumes01 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes02 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes03 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes04 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes05 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes06 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes07 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes08 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes09 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes10 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0468_volumes_all : sliceLedger (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0468_volumes01, w150D6Packet0468_volumes02, w150D6Packet0468_volumes03, w150D6Packet0468_volumes04, w150D6Packet0468_volumes05, w150D6Packet0468_volumes06, w150D6Packet0468_volumes07, w150D6Packet0468_volumes08, w150D6Packet0468_volumes09, w150D6Packet0468_volumes10] <;> decide

def w150D6Packet0468 : List (ChamberPacket 5) := [w150D6Packet0468Packet]

theorem w150D6Packet0468_checked : w150D6Packet0468.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0468_misc w150D6Packet0468_vertices_all_standard w150D6Packet0468_planes_all w150D6Packet0468_pairs_all w150D6Packet0468_volumes_all, rfl⟩

theorem w150D6Packet0468_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0468) 32651735040000000000000 33308928000 = true := by decide +kernel


end Goldbach.DS7.Finite
