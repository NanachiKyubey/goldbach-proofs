import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part087
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0320Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9092, 9400, 9650, 10534, 12136, 13988], 18⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 3, 6, 4, 5], ![0, 9, 3, 6, 7, 5], ![0, 9, 3, 8, 6, 7], ![0, 9, 10, 8, 6, 7], ![0, 9, 10, 11, 6, 7], ![0, 9, 10, 11, 12, 7], ![0, 9, 11, 6, 4, 5], ![0, 9, 11, 6, 7, 5], ![0, 9, 11, 13, 4, 5], ![0, 9, 11, 13, 14, 5], ![0, 9, 11, 12, 7, 5], ![0, 9, 11, 12, 14, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 3, 4, 5], ![0, 15, 9, 13, 4, 5], ![0, 15, 9, 13, 14, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 37⟩], ⟨0, 12012⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨30, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩, ⟨0, 429⟩], ⟨0, 208260⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨74, 0⟩, ⟨52, 0⟩, ⟨44, 0⟩, ⟨0, 429⟩], ⟨0, 159156⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 28296⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 135⟩, ⟨0, 187⟩, ⟨0, 187⟩], ⟨0, 299472⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨33, 0⟩], ⟨16020, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨11, 0⟩], ⟨3108, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨34, 0⟩, ⟨86, 0⟩, ⟨34, 0⟩, ⟨0, 473⟩], ⟨0, 191676⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨22, 0⟩], ⟨0, 8292⟩⟩, [10, 11, 14], [12, 13, 15]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 18⟩, ⟨0, 135⟩, ⟨0, 187⟩, ⟨0, 187⟩], ⟨0, 299472⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [12, 18], [13, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 33⟩], ⟨0, 16020⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [13, 14, 14, 15, 15, 9, 9, 9, 9], [14, 14, 15, 15, 9, 9, 9, 9], [16, 17, 17, 9, 9, 9, 9], [17, 17, 9, 9, 9, 9], [14, 9, 9, 9, 9], [9, 9, 9, 9], [18, 18, 18], [19, 19], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨21, by decide⟩],
    161390602950985728260060282036118072660851465084627830721955533868580381130859503553236943080694211168942685668444733440⟩

theorem w150D6Packet0320_misc : w150D6Packet0320Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0320_vertices01 : sliceAll w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0320_vertices02 : sliceAll w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0320_vertices03 : sliceAll w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0320_vertices04 : sliceAll w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0320_vertices_all : sliceLedger w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0320_vertices01, w150D6Packet0320_vertices02, w150D6Packet0320_vertices03, w150D6Packet0320_vertices04] <;> decide

theorem w150D6Packet0320_vertices_all_standard : sliceLedger w150D6Packet0320Packet.geometry.vertices (w150D6Packet0320Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0320_vertices_all

theorem w150D6Packet0320_planes01 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0320_planes02 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0320_planes03 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0320_planes04 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0320_planes05 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0320_planes06 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0320_planes07 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0320_planes_all : sliceLedger w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0320_planes01, w150D6Packet0320_planes02, w150D6Packet0320_planes03, w150D6Packet0320_planes04, w150D6Packet0320_planes05, w150D6Packet0320_planes06, w150D6Packet0320_planes07] <;> decide

theorem w150D6Packet0320_pairs01 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0320_pairs02 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0320_pairs03 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0320_pairs04 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0320_pairs05 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0320_pairs_all : sliceLedger (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0320_pairs01, w150D6Packet0320_pairs02, w150D6Packet0320_pairs03, w150D6Packet0320_pairs04, w150D6Packet0320_pairs05] <;> decide

theorem w150D6Packet0320_volumes01 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0320_volumes02 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0320_volumes03 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0320_volumes04 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0320_volumes05 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0320_volumes06 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0320_volumes07 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0320_volumes_all : sliceLedger (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0320_volumes01, w150D6Packet0320_volumes02, w150D6Packet0320_volumes03, w150D6Packet0320_volumes04, w150D6Packet0320_volumes05, w150D6Packet0320_volumes06, w150D6Packet0320_volumes07] <;> decide

def w150D6Packet0320 : List (ChamberPacket 5) := [w150D6Packet0320Packet]

theorem w150D6Packet0320_checked : w150D6Packet0320.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0320_misc w150D6Packet0320_vertices_all_standard w150D6Packet0320_planes_all w150D6Packet0320_pairs_all w150D6Packet0320_volumes_all, rfl⟩

theorem w150D6Packet0320_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0320) 32651735040000000000000 13635024000 = true := by decide +kernel


end Goldbach.DS7.Finite
