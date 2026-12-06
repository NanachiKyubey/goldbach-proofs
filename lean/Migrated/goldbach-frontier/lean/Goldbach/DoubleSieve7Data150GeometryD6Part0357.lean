import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part105
import Goldbach.DoubleSieve7Data150MassD6Part106
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0357Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7934, 8282, 8456, 9216, 10784, 12928], 16⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 3, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 2, 3, 5], ![0, 13, 14, 2, 7, 5], ![0, 13, 14, 11, 3, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 3, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 106⟩, ⟨0, 0⟩, ⟨0, 68⟩, ⟨0, 969⟩], ⟨0, 761940⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 969⟩], ⟨0, 698328⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨57, 0⟩], ⟨44820, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨19, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨47160, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 106⟩, ⟨57, 0⟩, ⟨0, 11⟩, ⟨0, 969⟩], ⟨0, 698328⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨216720, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 33⟩], ⟨0, 16020⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨143514, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨143514, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 182⟩, ⟨0, 34⟩, ⟨0, 102⟩, ⟨0, 1173⟩], ⟨0, 1006740⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36414, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨69, 0⟩], ⟨59220, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [9, 11], [10, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4158, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36414, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨0, 6⟩, ⟨33, 0⟩], ⟨9324, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 33⟩], ⟨0, 9324⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 10, 10, 10, 10, 10, 10, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 16, 16, 15, 15, 15], [16, 16, 15, 15, 15], [13, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨14, by decide⟩],
    161390602950985728260060282036118072660614322885869807153740915995636660217780342321380440506361579660844741921624555520⟩

theorem w150D6Packet0357_misc : w150D6Packet0357Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0357_vertices01 : sliceAll w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0357_vertices02 : sliceAll w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0357_vertices03 : sliceAll w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0357_vertices04 : sliceAll w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0357_vertices_all : sliceLedger w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0357_vertices01, w150D6Packet0357_vertices02, w150D6Packet0357_vertices03, w150D6Packet0357_vertices04] <;> decide

theorem w150D6Packet0357_vertices_all_standard : sliceLedger w150D6Packet0357Packet.geometry.vertices (w150D6Packet0357Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0357_vertices_all

theorem w150D6Packet0357_planes01 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0357_planes02 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0357_planes03 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0357_planes04 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0357_planes05 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0357_planes06 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0357_planes_all : sliceLedger w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0357_planes01, w150D6Packet0357_planes02, w150D6Packet0357_planes03, w150D6Packet0357_planes04, w150D6Packet0357_planes05, w150D6Packet0357_planes06] <;> decide

theorem w150D6Packet0357_pairs01 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0357_pairs02 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0357_pairs03 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0357_pairs04 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0357_pairs05 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0357_pairs_all : sliceLedger (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0357_pairs01, w150D6Packet0357_pairs02, w150D6Packet0357_pairs03, w150D6Packet0357_pairs04, w150D6Packet0357_pairs05] <;> decide

theorem w150D6Packet0357_volumes01 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0357_volumes02 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0357_volumes03 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0357_volumes04 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0357_volumes05 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0357_volumes06 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0357_volumes07 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0357_volumes_all : sliceLedger (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0357_volumes01, w150D6Packet0357_volumes02, w150D6Packet0357_volumes03, w150D6Packet0357_volumes04, w150D6Packet0357_volumes05, w150D6Packet0357_volumes06, w150D6Packet0357_volumes07] <;> decide

def w150D6Packet0357 : List (ChamberPacket 5) := [w150D6Packet0357Packet]

theorem w150D6Packet0357_checked : w150D6Packet0357.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0357_misc w150D6Packet0357_vertices_all_standard w150D6Packet0357_planes_all w150D6Packet0357_pairs_all w150D6Packet0357_volumes_all, rfl⟩

theorem w150D6Packet0357_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0357) 32651735040000000000000 209674591200 = true := by decide +kernel


end Goldbach.DS7.Finite
