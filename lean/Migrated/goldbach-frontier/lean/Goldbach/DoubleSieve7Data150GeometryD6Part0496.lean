import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part139
import Goldbach.DoubleSieve7Data150MassD6Part140
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0496Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13036, 13564, 14620, 17316, 17512, 17552], 26⟩, [⟨![528, 528, 528, 672, 672, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![1588, 1588, 1588, 1980, 2028, 2028], 3⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![1580, 1580, 1580, 2016, 2016, 2028], 3⟩, ⟨![1576, 1576, 1576, 2016, 2028, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 1, 8, 6, 9, 5], ![0, 1, 8, 6, 10, 9], ![0, 1, 3, 11, 4, 5], ![0, 1, 3, 11, 9, 5], ![0, 1, 3, 12, 11, 9], ![0, 1, 3, 12, 10, 9], ![0, 1, 3, 6, 9, 5], ![0, 1, 3, 6, 10, 9], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 6, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 14, 3, 11, 4, 5], ![0, 14, 3, 11, 9, 5], ![0, 14, 3, 12, 11, 9], ![0, 14, 3, 12, 10, 9], ![0, 14, 3, 6, 9, 5], ![0, 14, 3, 6, 10, 9], ![0, 14, 16, 11, 4, 5], ![0, 14, 16, 11, 9, 5], ![0, 14, 16, 15, 4, 5], ![0, 14, 17, 12, 11, 9], ![0, 14, 17, 12, 10, 9], ![0, 14, 17, 16, 11, 9]], [
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨82, 0⟩], ⟨147600, 0⟩⟩, [0, 12, 15], [1, 13, 16]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨118704, 0⟩⟩, [0, 1, 12, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨13248, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 8112⟩⟩, [0, 1, 2, 3, 12, 13, 14, 15, 16, 17], [4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 4416⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 44976⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 134928⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [4, 6, 7, 10, 18, 19, 22, 24, 25, 26], [5, 8, 9, 11, 20, 21, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨123, 0⟩], ⟨110208, 0⟩⟩, [6, 18, 24], [7, 19, 25]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨88, 0⟩], ⟨163824, 0⟩⟩, [6, 7, 18, 19], [10, 11, 22, 23]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨94, 0⟩], ⟨169200, 0⟩⟩, [8, 20, 27], [9, 21, 28]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨147, 0⟩, ⟨141, 0⟩, ⟨92, 0⟩, ⟨135, 0⟩], ⟨375888, 0⟩⟩, [8, 9, 20, 21], [10, 11, 22, 23]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 41⟩, ⟨0, 39⟩], ⟨0, 118704⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 41⟩, ⟨0, 82⟩], ⟨0, 147600⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 48⟩, ⟨0, 48⟩, ⟨0, 45⟩, ⟨0, 88⟩], ⟨0, 163824⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 144⟩, ⟨0, 144⟩, ⟨0, 92⟩, ⟨0, 135⟩], ⟨0, 375888⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 41⟩, ⟨0, 123⟩], ⟨0, 110208⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 48⟩, ⟨0, 48⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 169200⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 12, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 12, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [12, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [8, 7, 7, 9, 9, 14, 14, 14, 15, 15, 15], [7, 7, 9, 9, 14, 14, 14, 15, 15, 15], [10, 11, 11, 14, 14, 14, 15, 15, 15], [11, 11, 14, 14, 14, 15, 15, 15], [7, 14, 14, 14, 15, 15, 15], [14, 14, 14, 15, 15, 15], [8, 16, 7, 7, 7], [16, 7, 7, 7], [7, 7, 7], [10, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0833 w150MassD6Chunk0833_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0834 w150MassD6Chunk0834_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨3, by decide⟩],
    161390602950985728260058146049082151751243354460437701510362056182072656047875426845640746056134258395176234391632347136⟩

theorem w150D6Packet0496_misc : w150D6Packet0496Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0496_vertices01 : sliceAll w150D6Packet0496Packet.geometry.vertices (fastVertexTest w150D6Packet0496Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0496_vertices02 : sliceAll w150D6Packet0496Packet.geometry.vertices (fastVertexTest w150D6Packet0496Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0496_vertices03 : sliceAll w150D6Packet0496Packet.geometry.vertices (fastVertexTest w150D6Packet0496Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0496_vertices04 : sliceAll w150D6Packet0496Packet.geometry.vertices (fastVertexTest w150D6Packet0496Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0496_vertices05 : sliceAll w150D6Packet0496Packet.geometry.vertices (fastVertexTest w150D6Packet0496Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0496_vertices_all : sliceLedger w150D6Packet0496Packet.geometry.vertices (fastVertexTest w150D6Packet0496Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0496_vertices01, w150D6Packet0496_vertices02, w150D6Packet0496_vertices03, w150D6Packet0496_vertices04, w150D6Packet0496_vertices05] <;> decide

theorem w150D6Packet0496_vertices_all_standard : sliceLedger w150D6Packet0496Packet.geometry.vertices (w150D6Packet0496Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0496_vertices_all

theorem w150D6Packet0496_planes01 : sliceAll w150D6Packet0496Packet.geometry.planes (fun G => G.check w150D6Packet0496Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0496_planes02 : sliceAll w150D6Packet0496Packet.geometry.planes (fun G => G.check w150D6Packet0496Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0496_planes03 : sliceAll w150D6Packet0496Packet.geometry.planes (fun G => G.check w150D6Packet0496Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0496_planes04 : sliceAll w150D6Packet0496Packet.geometry.planes (fun G => G.check w150D6Packet0496Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0496_planes05 : sliceAll w150D6Packet0496Packet.geometry.planes (fun G => G.check w150D6Packet0496Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0496_planes06 : sliceAll w150D6Packet0496Packet.geometry.planes (fun G => G.check w150D6Packet0496Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0496_planes_all : sliceLedger w150D6Packet0496Packet.geometry.planes (fun G => G.check w150D6Packet0496Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0496_planes01, w150D6Packet0496_planes02, w150D6Packet0496_planes03, w150D6Packet0496_planes04, w150D6Packet0496_planes05, w150D6Packet0496_planes06] <;> decide

theorem w150D6Packet0496_pairs01 : sliceAll (List.range w150D6Packet0496Packet.geometry.faces.length) w150D6Packet0496Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0496_pairs02 : sliceAll (List.range w150D6Packet0496Packet.geometry.faces.length) w150D6Packet0496Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0496_pairs03 : sliceAll (List.range w150D6Packet0496Packet.geometry.faces.length) w150D6Packet0496Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0496_pairs04 : sliceAll (List.range w150D6Packet0496Packet.geometry.faces.length) w150D6Packet0496Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0496_pairs05 : sliceAll (List.range w150D6Packet0496Packet.geometry.faces.length) w150D6Packet0496Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0496_pairs06 : sliceAll (List.range w150D6Packet0496Packet.geometry.faces.length) w150D6Packet0496Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0496_pairs07 : sliceAll (List.range w150D6Packet0496Packet.geometry.faces.length) w150D6Packet0496Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0496_pairs08 : sliceAll (List.range w150D6Packet0496Packet.geometry.faces.length) w150D6Packet0496Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0496_pairs_all : sliceLedger (List.range w150D6Packet0496Packet.geometry.faces.length) w150D6Packet0496Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0496_pairs01, w150D6Packet0496_pairs02, w150D6Packet0496_pairs03, w150D6Packet0496_pairs04, w150D6Packet0496_pairs05, w150D6Packet0496_pairs06, w150D6Packet0496_pairs07, w150D6Packet0496_pairs08] <;> decide

theorem w150D6Packet0496_volumes01 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes02 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes03 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes04 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes05 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes06 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes07 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes08 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes09 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes10 : sliceAll (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0496_volumes_all : sliceLedger (List.finRange w150D6Packet0496Packet.masses.length) (w150D6Packet0496Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0496_volumes01, w150D6Packet0496_volumes02, w150D6Packet0496_volumes03, w150D6Packet0496_volumes04, w150D6Packet0496_volumes05, w150D6Packet0496_volumes06, w150D6Packet0496_volumes07, w150D6Packet0496_volumes08, w150D6Packet0496_volumes09, w150D6Packet0496_volumes10] <;> decide

def w150D6Packet0496 : List (ChamberPacket 5) := [w150D6Packet0496Packet]

theorem w150D6Packet0496_checked : w150D6Packet0496.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0496_misc w150D6Packet0496_vertices_all_standard w150D6Packet0496_planes_all w150D6Packet0496_pairs_all w150D6Packet0496_volumes_all, rfl⟩

theorem w150D6Packet0496_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0496) 32651735040000000000000 13406976000 = true := by decide +kernel


end Goldbach.DS7.Finite
