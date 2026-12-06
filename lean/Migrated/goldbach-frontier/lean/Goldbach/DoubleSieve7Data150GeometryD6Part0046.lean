import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part011
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0046Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10636, 11724, 11780, 11836, 12536, 13488], 20⟩, [⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 6, 3, 4], ![0, 13, 1, 6, 7, 4], ![0, 13, 14, 6, 3, 4], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 11, 3, 4], ![0, 13, 14, 11, 12, 4], ![0, 13, 14, 15, 7, 4], ![0, 13, 14, 15, 12, 4], ![0, 13, 10, 2, 3, 4], ![0, 13, 10, 11, 3, 4], ![0, 13, 10, 11, 12, 4]], [
      ⟨⟨![⟨12, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 18⟩], ⟨0, 54432⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 12600⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 29⟩, ⟨0, 14⟩, ⟨0, 2⟩, ⟨0, 12⟩], ⟨0, 41940⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 47⟩, ⟨0, 42⟩], ⟨0, 129780⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [9, 11, 13, 14], [10, 12, 15, 16]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 44⟩, ⟨0, 40⟩], ⟨0, 123924⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 28⟩, ⟨0, 2⟩, ⟨0, 12⟩], ⟨0, 41940⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 38⟩], ⟨0, 118068⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 10, 10, 10, 10, 10, 10, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 12, 12, 15, 15, 15], [12, 12, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984923836090573894885519905858924134086088812092131773010411520⟩

theorem w150D6Packet0046_misc : w150D6Packet0046Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0046_vertices01 : sliceAll w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0046_vertices02 : sliceAll w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0046_vertices03 : sliceAll w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0046_vertices04 : sliceAll w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0046_vertices_all : sliceLedger w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0046_vertices01, w150D6Packet0046_vertices02, w150D6Packet0046_vertices03, w150D6Packet0046_vertices04] <;> decide

theorem w150D6Packet0046_vertices_all_standard : sliceLedger w150D6Packet0046Packet.geometry.vertices (w150D6Packet0046Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0046_vertices_all

theorem w150D6Packet0046_planes01 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0046_planes02 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0046_planes03 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0046_planes04 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0046_planes05 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0046_planes06 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0046_planes_all : sliceLedger w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0046_planes01, w150D6Packet0046_planes02, w150D6Packet0046_planes03, w150D6Packet0046_planes04, w150D6Packet0046_planes05, w150D6Packet0046_planes06] <;> decide

theorem w150D6Packet0046_pairs01 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0046_pairs02 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0046_pairs03 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0046_pairs04 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0046_pairs05 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0046_pairs_all : sliceLedger (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0046_pairs01, w150D6Packet0046_pairs02, w150D6Packet0046_pairs03, w150D6Packet0046_pairs04, w150D6Packet0046_pairs05] <;> decide

theorem w150D6Packet0046_volumes01 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0046_volumes02 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0046_volumes03 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0046_volumes04 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0046_volumes05 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0046_volumes06 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0046_volumes07 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0046_volumes_all : sliceLedger (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0046_volumes01, w150D6Packet0046_volumes02, w150D6Packet0046_volumes03, w150D6Packet0046_volumes04, w150D6Packet0046_volumes05, w150D6Packet0046_volumes06, w150D6Packet0046_volumes07] <;> decide

def w150D6Packet0046 : List (ChamberPacket 5) := [w150D6Packet0046Packet]

theorem w150D6Packet0046_checked : w150D6Packet0046.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0046_misc w150D6Packet0046_vertices_all_standard w150D6Packet0046_planes_all w150D6Packet0046_pairs_all w150D6Packet0046_volumes_all, rfl⟩

theorem w150D6Packet0046_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0046) 32651735040000000000000 1025971200 = true := by decide +kernel


end Goldbach.DS7.Finite
