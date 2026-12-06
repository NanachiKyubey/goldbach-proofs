import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part008
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0040Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10956, 12296, 13652, 13708, 13748, 14840], 22⟩, [⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 5], ![0, 1, 6, 4, 8, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 4, 7, 5], ![0, 13, 6, 4, 8, 7], ![0, 13, 11, 14, 7, 5], ![0, 13, 11, 14, 12, 5], ![0, 13, 11, 4, 7, 5], ![0, 13, 11, 4, 8, 7], ![0, 13, 11, 15, 14, 7], ![0, 13, 11, 15, 8, 7], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 10, 11, 4, 5]], [
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨51948, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨123924, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10], [4, 5, 6, 7, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨3960, 0⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [2, 9], [3, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 26316⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [5, 8, 9, 10, 17], [6, 7, 11, 12, 13, 14, 15, 16, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5856⟩⟩, [6, 11, 12, 15, 18], [7, 13, 14, 16, 19]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨52, 0⟩, ⟨26, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨41940, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 56⟩, ⟨11, 0⟩, ⟨0, 39⟩], ⟨0, 83880⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨78108, 0⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 6, 6, 6, 6, 6, 6, 1, 1, 1], [4, 6, 6, 6, 6, 6, 6, 1, 1, 1], [6, 6, 6, 6, 6, 6, 1, 1, 1], [8, 7, 7, 9, 9, 10, 10, 10], [7, 7, 9, 9, 10, 10, 10], [11, 12, 12, 10, 10, 10], [12, 12, 10, 10, 10], [7, 10, 10, 10], [10, 10, 10], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722716428517434037901374103446678751871895451492193819667191066086451053144842436608⟩

theorem w150D6Packet0040_misc : w150D6Packet0040Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0040_vertices01 : sliceAll w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0040_vertices02 : sliceAll w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0040_vertices03 : sliceAll w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0040_vertices04 : sliceAll w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0040_vertices_all : sliceLedger w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0040_vertices01, w150D6Packet0040_vertices02, w150D6Packet0040_vertices03, w150D6Packet0040_vertices04] <;> decide

theorem w150D6Packet0040_vertices_all_standard : sliceLedger w150D6Packet0040Packet.geometry.vertices (w150D6Packet0040Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0040_vertices_all

theorem w150D6Packet0040_planes01 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0040_planes02 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0040_planes03 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0040_planes04 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0040_planes05 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0040_planes_all : sliceLedger w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0040_planes01, w150D6Packet0040_planes02, w150D6Packet0040_planes03, w150D6Packet0040_planes04, w150D6Packet0040_planes05] <;> decide

theorem w150D6Packet0040_pairs01 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0040_pairs02 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0040_pairs03 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0040_pairs04 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0040_pairs05 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0040_pairs_all : sliceLedger (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0040_pairs01, w150D6Packet0040_pairs02, w150D6Packet0040_pairs03, w150D6Packet0040_pairs04, w150D6Packet0040_pairs05] <;> decide

theorem w150D6Packet0040_volumes01 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0040_volumes02 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0040_volumes03 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0040_volumes04 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0040_volumes05 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0040_volumes06 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0040_volumes07 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0040_volumes_all : sliceLedger (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0040_volumes01, w150D6Packet0040_volumes02, w150D6Packet0040_volumes03, w150D6Packet0040_volumes04, w150D6Packet0040_volumes05, w150D6Packet0040_volumes06, w150D6Packet0040_volumes07] <;> decide

def w150D6Packet0040 : List (ChamberPacket 5) := [w150D6Packet0040Packet]

theorem w150D6Packet0040_checked : w150D6Packet0040.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0040_misc w150D6Packet0040_vertices_all_standard w150D6Packet0040_planes_all w150D6Packet0040_pairs_all w150D6Packet0040_volumes_all, rfl⟩

theorem w150D6Packet0040_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0040) 32651735040000000000000 2019532800 = true := by decide +kernel


end Goldbach.DS7.Finite
