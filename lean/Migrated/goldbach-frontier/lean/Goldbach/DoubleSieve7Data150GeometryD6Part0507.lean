import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part144
import Goldbach.DoubleSieve7Data150MassD6Part145
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0507Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7376, 8162, 9654, 10600, 10784, 11024], 16⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 4, 9, 8], ![0, 1, 3, 10, 9, 8], ![0, 1, 6, 3, 5, 8], ![0, 1, 6, 3, 10, 8], ![0, 1, 6, 10, 8, 11], ![0, 1, 6, 10, 12, 11], ![0, 1, 6, 7, 5, 8], ![0, 1, 6, 7, 8, 11], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 3, 4, 5], ![0, 15, 1, 2, 6, 7], ![0, 15, 1, 6, 7, 11], ![0, 15, 1, 6, 12, 11], ![0, 15, 13, 2, 6, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨153, 0⟩], ⟨160752, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨51, 0⟩], ⟨69360, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4260⟩⟩, [1, 6, 7], [2, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨51, 0⟩, ⟨153, 0⟩], ⟨210972, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨73884, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨17, 0⟩, ⟨51, 0⟩], ⟨119580, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 45⟩], ⟨0, 40320⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨0, 15⟩, ⟨0, 45⟩], ⟨0, 23580⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 42⟩], ⟨0, 36060⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 90⟩], ⟨0, 34536⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨90, 0⟩], ⟨3516, 0⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 27984⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 90⟩], ⟨0, 108420⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨7956, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [17], [18]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 7, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4], [7, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4], [0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4], [8, 9, 9, 5, 5, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 5, 5, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 14, 15, 15, 15, 15], [16, 14, 15, 15, 15, 15], [14, 15, 15, 15, 15], [15, 15, 15, 15], [17, 17, 18], [19, 18], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0865 w150MassD6Chunk0865_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0866 w150MassD6Chunk0866_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0866 w150MassD6Chunk0866_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0866 w150MassD6Chunk0866_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0866 w150MassD6Chunk0866_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0866 w150MassD6Chunk0866_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0866 w150MassD6Chunk0866_checked ⟨5, by decide⟩],
    161390602950985728260058146049082151750769070062921654373907109427477070378022056834803262087901458087275894593730641920⟩

theorem w150D6Packet0507_misc : w150D6Packet0507Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0507_vertices01 : sliceAll w150D6Packet0507Packet.geometry.vertices (fastVertexTest w150D6Packet0507Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0507_vertices02 : sliceAll w150D6Packet0507Packet.geometry.vertices (fastVertexTest w150D6Packet0507Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0507_vertices03 : sliceAll w150D6Packet0507Packet.geometry.vertices (fastVertexTest w150D6Packet0507Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0507_vertices04 : sliceAll w150D6Packet0507Packet.geometry.vertices (fastVertexTest w150D6Packet0507Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0507_vertices_all : sliceLedger w150D6Packet0507Packet.geometry.vertices (fastVertexTest w150D6Packet0507Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0507_vertices01, w150D6Packet0507_vertices02, w150D6Packet0507_vertices03, w150D6Packet0507_vertices04] <;> decide

theorem w150D6Packet0507_vertices_all_standard : sliceLedger w150D6Packet0507Packet.geometry.vertices (w150D6Packet0507Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0507_vertices_all

theorem w150D6Packet0507_planes01 : sliceAll w150D6Packet0507Packet.geometry.planes (fun G => G.check w150D6Packet0507Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0507_planes02 : sliceAll w150D6Packet0507Packet.geometry.planes (fun G => G.check w150D6Packet0507Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0507_planes03 : sliceAll w150D6Packet0507Packet.geometry.planes (fun G => G.check w150D6Packet0507Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0507_planes04 : sliceAll w150D6Packet0507Packet.geometry.planes (fun G => G.check w150D6Packet0507Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0507_planes05 : sliceAll w150D6Packet0507Packet.geometry.planes (fun G => G.check w150D6Packet0507Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0507_planes06 : sliceAll w150D6Packet0507Packet.geometry.planes (fun G => G.check w150D6Packet0507Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0507_planes07 : sliceAll w150D6Packet0507Packet.geometry.planes (fun G => G.check w150D6Packet0507Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0507_planes_all : sliceLedger w150D6Packet0507Packet.geometry.planes (fun G => G.check w150D6Packet0507Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0507_planes01, w150D6Packet0507_planes02, w150D6Packet0507_planes03, w150D6Packet0507_planes04, w150D6Packet0507_planes05, w150D6Packet0507_planes06, w150D6Packet0507_planes07] <;> decide

theorem w150D6Packet0507_pairs01 : sliceAll (List.range w150D6Packet0507Packet.geometry.faces.length) w150D6Packet0507Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0507_pairs02 : sliceAll (List.range w150D6Packet0507Packet.geometry.faces.length) w150D6Packet0507Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0507_pairs03 : sliceAll (List.range w150D6Packet0507Packet.geometry.faces.length) w150D6Packet0507Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0507_pairs04 : sliceAll (List.range w150D6Packet0507Packet.geometry.faces.length) w150D6Packet0507Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0507_pairs05 : sliceAll (List.range w150D6Packet0507Packet.geometry.faces.length) w150D6Packet0507Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0507_pairs_all : sliceLedger (List.range w150D6Packet0507Packet.geometry.faces.length) w150D6Packet0507Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0507_pairs01, w150D6Packet0507_pairs02, w150D6Packet0507_pairs03, w150D6Packet0507_pairs04, w150D6Packet0507_pairs05] <;> decide

theorem w150D6Packet0507_volumes01 : sliceAll (List.finRange w150D6Packet0507Packet.masses.length) (w150D6Packet0507Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0507_volumes02 : sliceAll (List.finRange w150D6Packet0507Packet.masses.length) (w150D6Packet0507Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0507_volumes03 : sliceAll (List.finRange w150D6Packet0507Packet.masses.length) (w150D6Packet0507Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0507_volumes04 : sliceAll (List.finRange w150D6Packet0507Packet.masses.length) (w150D6Packet0507Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0507_volumes05 : sliceAll (List.finRange w150D6Packet0507Packet.masses.length) (w150D6Packet0507Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0507_volumes06 : sliceAll (List.finRange w150D6Packet0507Packet.masses.length) (w150D6Packet0507Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0507_volumes07 : sliceAll (List.finRange w150D6Packet0507Packet.masses.length) (w150D6Packet0507Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0507_volumes_all : sliceLedger (List.finRange w150D6Packet0507Packet.masses.length) (w150D6Packet0507Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0507_volumes01, w150D6Packet0507_volumes02, w150D6Packet0507_volumes03, w150D6Packet0507_volumes04, w150D6Packet0507_volumes05, w150D6Packet0507_volumes06, w150D6Packet0507_volumes07] <;> decide

def w150D6Packet0507 : List (ChamberPacket 5) := [w150D6Packet0507Packet]

theorem w150D6Packet0507_checked : w150D6Packet0507.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0507_misc w150D6Packet0507_vertices_all_standard w150D6Packet0507_planes_all w150D6Packet0507_pairs_all w150D6Packet0507_volumes_all, rfl⟩

theorem w150D6Packet0507_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0507) 32651735040000000000000 3478579200 = true := by decide +kernel


end Goldbach.DS7.Finite
