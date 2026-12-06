import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part140
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0498Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7376, 8272, 9744, 10640, 10768, 10800], 16⟩, [⟨![456, 562, 562, 672, 672, 676], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 562, 562, 668, 676, 676], 1⟩, ⟨![456, 564, 564, 668, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 9, 3, 6], ![0, 1, 8, 9, 10, 6], ![0, 1, 11, 9, 3, 6], ![0, 1, 11, 9, 10, 6], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 12, 10, 6], ![0, 1, 11, 12, 6, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 4, 5], ![0, 13, 14, 7, 4, 5], ![0, 15, 13, 2, 3, 6], ![0, 15, 8, 2, 3, 6], ![0, 15, 8, 9, 3, 6], ![0, 15, 8, 9, 10, 6]], [
      ⟨⟨![⟨0, 42⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 28⟩, ⟨0, 45⟩], ⟨0, 68208⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨37968, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨16, 0⟩, ⟨0, 1⟩], ⟨10992, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 1, 2, 3, 17], [4, 5, 6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 85968⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨1, 0⟩], ⟨0, 54384⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [4, 6, 8, 9, 18], [5, 7, 10, 11, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨24120, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨0, 48⟩], ⟨0, 87312⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 90⟩, ⟨0, 90⟩], ⟨0, 182520⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10032, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 83⟩, ⟨0, 132⟩], ⟨0, 198564⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨126, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨83, 0⟩, ⟨0, 3⟩], ⟨107844, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 126⟩, ⟨0, 132⟩, ⟨0, 43⟩, ⟨0, 129⟩], ⟨0, 260580⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨39036, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨6060, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [3, 3, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 5, 5, 5, 5], [7, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 5, 5, 5, 5], [7, 8, 8, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [8, 8, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [10, 7, 7, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 4, 4, 4, 4, 5, 5, 5, 5], [11, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5], [12, 13, 14, 15, 15, 15, 15], [13, 14, 15, 15, 15, 15], [14, 15, 15, 15, 15], [15, 15, 15, 15], [16, 16, 16], [3, 3], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨10, by decide⟩],
    161390602950985728260058146049082151751243354460437485830788718976954298712468354534948336741051696026792457943853826048⟩

theorem w150D6Packet0498_misc : w150D6Packet0498Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0498_vertices01 : sliceAll w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0498_vertices02 : sliceAll w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0498_vertices03 : sliceAll w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0498_vertices04 : sliceAll w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0498_vertices_all : sliceLedger w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0498_vertices01, w150D6Packet0498_vertices02, w150D6Packet0498_vertices03, w150D6Packet0498_vertices04] <;> decide

theorem w150D6Packet0498_vertices_all_standard : sliceLedger w150D6Packet0498Packet.geometry.vertices (w150D6Packet0498Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0498_vertices_all

theorem w150D6Packet0498_planes01 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0498_planes02 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0498_planes03 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0498_planes04 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0498_planes05 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0498_planes06 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0498_planes_all : sliceLedger w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0498_planes01, w150D6Packet0498_planes02, w150D6Packet0498_planes03, w150D6Packet0498_planes04, w150D6Packet0498_planes05, w150D6Packet0498_planes06] <;> decide

theorem w150D6Packet0498_pairs01 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0498_pairs02 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0498_pairs03 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0498_pairs04 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0498_pairs05 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0498_pairs_all : sliceLedger (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0498_pairs01, w150D6Packet0498_pairs02, w150D6Packet0498_pairs03, w150D6Packet0498_pairs04, w150D6Packet0498_pairs05] <;> decide

theorem w150D6Packet0498_volumes01 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0498_volumes02 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0498_volumes03 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0498_volumes04 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0498_volumes05 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0498_volumes06 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0498_volumes07 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0498_volumes_all : sliceLedger (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0498_volumes01, w150D6Packet0498_volumes02, w150D6Packet0498_volumes03, w150D6Packet0498_volumes04, w150D6Packet0498_volumes05, w150D6Packet0498_volumes06, w150D6Packet0498_volumes07] <;> decide

def w150D6Packet0498 : List (ChamberPacket 5) := [w150D6Packet0498Packet]

theorem w150D6Packet0498_checked : w150D6Packet0498.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0498_misc w150D6Packet0498_vertices_all_standard w150D6Packet0498_planes_all w150D6Packet0498_pairs_all w150D6Packet0498_volumes_all, rfl⟩

theorem w150D6Packet0498_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0498) 32651735040000000000000 529689600 = true := by decide +kernel


end Goldbach.DS7.Finite
