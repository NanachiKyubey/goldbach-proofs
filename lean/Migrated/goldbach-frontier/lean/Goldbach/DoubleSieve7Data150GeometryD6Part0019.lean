import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part003
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0019Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8034, 9012, 9552, 9966, 10380, 10656], 16⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 2, 6, 7], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 3, 4], ![0, 9, 2, 6, 7, 3], ![0, 9, 13, 10, 12, 5], ![0, 9, 13, 10, 3, 5], ![0, 9, 13, 2, 3, 5], ![0, 9, 13, 2, 7, 3], ![0, 9, 13, 14, 12, 5], ![0, 9, 13, 14, 2, 5], ![0, 15, 8, 2, 6, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 9, 13, 14, 2], ![0, 15, 9, 13, 2, 7]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨16488, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨18720, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨29952, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨16488, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨11100, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 54324⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 49860⟩⟩, [4, 5, 6, 10, 11, 14], [7, 8, 9, 12, 13, 15]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨12276, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 286⟩, ⟨0, 286⟩, ⟨0, 169⟩, ⟨0, 207⟩], ⟨0, 630360⟩⟩, [7, 12], [8, 9, 13]⟩,
      ⟨⟨![⟨99, 0⟩, ⟨130, 0⟩, ⟨112, 0⟩, ⟨121, 0⟩, ⟨99, 0⟩], ⟨329472, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 26⟩, ⟨0, 29⟩, ⟨0, 8⟩, ⟨0, 18⟩], ⟨0, 50148⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 11100⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨130, 0⟩, ⟨130, 0⟩, ⟨121, 0⟩, ⟨99, 0⟩], ⟨349560, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨10, 0⟩], ⟨34008, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨10, 0⟩], ⟨34008, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 10⟩], ⟨0, 36240⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [13, 7, 7, 14, 14, 9, 9, 9, 9], [7, 7, 14, 14, 9, 9, 9, 9], [10, 15, 15, 9, 9, 9, 9], [15, 15, 9, 9, 9, 9], [7, 9, 9, 9, 9], [9, 9, 9, 9], [16, 16, 16], [17, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558723664997312469583047457404791967111364322105390879819137621220012623340493778976768⟩

theorem w150D6Packet0019_misc : w150D6Packet0019Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0019_vertices01 : sliceAll w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0019_vertices02 : sliceAll w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0019_vertices03 : sliceAll w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0019_vertices04 : sliceAll w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0019_vertices_all : sliceLedger w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0019_vertices01, w150D6Packet0019_vertices02, w150D6Packet0019_vertices03, w150D6Packet0019_vertices04] <;> decide

theorem w150D6Packet0019_vertices_all_standard : sliceLedger w150D6Packet0019Packet.geometry.vertices (w150D6Packet0019Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0019_vertices_all

theorem w150D6Packet0019_planes01 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0019_planes02 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0019_planes03 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0019_planes04 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0019_planes05 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0019_planes06 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0019_planes07 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0019_planes_all : sliceLedger w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0019_planes01, w150D6Packet0019_planes02, w150D6Packet0019_planes03, w150D6Packet0019_planes04, w150D6Packet0019_planes05, w150D6Packet0019_planes06, w150D6Packet0019_planes07] <;> decide

theorem w150D6Packet0019_pairs01 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0019_pairs02 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0019_pairs03 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0019_pairs04 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0019_pairs05 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0019_pairs_all : sliceLedger (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0019_pairs01, w150D6Packet0019_pairs02, w150D6Packet0019_pairs03, w150D6Packet0019_pairs04, w150D6Packet0019_pairs05] <;> decide

theorem w150D6Packet0019_volumes01 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0019_volumes02 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0019_volumes03 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0019_volumes04 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0019_volumes05 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0019_volumes06 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0019_volumes07 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0019_volumes_all : sliceLedger (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0019_volumes01, w150D6Packet0019_volumes02, w150D6Packet0019_volumes03, w150D6Packet0019_volumes04, w150D6Packet0019_volumes05, w150D6Packet0019_volumes06, w150D6Packet0019_volumes07] <;> decide

def w150D6Packet0019 : List (ChamberPacket 5) := [w150D6Packet0019Packet]

theorem w150D6Packet0019_checked : w150D6Packet0019.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0019_misc w150D6Packet0019_vertices_all_standard w150D6Packet0019_planes_all w150D6Packet0019_pairs_all w150D6Packet0019_volumes_all, rfl⟩

theorem w150D6Packet0019_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0019) 32651735040000000000000 390604032000 = true := by decide +kernel


end Goldbach.DS7.Finite
