import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part086
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0317Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9284, 9612, 9776, 10080, 12132, 13916], 18⟩, [⟨![1071, 1071, 1071, 1071, 1344, 1572], 2⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![1069, 1069, 1069, 1069, 1352, 1572], 2⟩, ⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 10, 3, 6, 4, 5], ![0, 10, 3, 6, 7, 5], ![0, 10, 3, 8, 6, 7], ![0, 10, 13, 8, 6, 7], ![0, 10, 13, 14, 6, 7], ![0, 10, 13, 14, 15, 7], ![0, 10, 14, 6, 4, 5], ![0, 10, 14, 6, 7, 5], ![0, 10, 14, 11, 4, 5], ![0, 10, 14, 11, 12, 5], ![0, 10, 14, 15, 7, 5], ![0, 10, 14, 15, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 33⟩], ⟨0, 9324⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨69, 0⟩], ⟨59220, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨72828, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 33⟩], ⟨0, 9324⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩], ⟨0, 3108⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨287028, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [6, 16], [7, 17]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 30⟩, ⟨44, 0⟩, ⟨44, 0⟩, ⟨0, 495⟩], ⟨0, 285516⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨0, 16⟩, ⟨44, 0⟩, ⟨0, 495⟩], ⟨0, 285516⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨0, 765⟩], ⟨0, 441252⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 120⟩, ⟨0, 120⟩, ⟨961, 0⟩, ⟨0, 449⟩, ⟨0, 1530⟩], ⟨0, 882504⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨25956, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨0, 110⟩, ⟨266, 0⟩, ⟨78, 0⟩, ⟨0, 1755⟩], ⟨0, 1012284⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨39, 0⟩, ⟨0, 55⟩, ⟨180, 0⟩], ⟨103824, 0⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨68, 0⟩, ⟨0, 308⟩, ⟨961, 0⟩, ⟨0, 449⟩, ⟨0, 1530⟩], ⟨0, 882504⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 13, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [16, 17, 17, 18, 18], [17, 17, 18, 18], [8, 19, 19], [19, 19], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072660851465084627823981981722585274504386310067495068003972228283157749827735241359360⟩

theorem w150D6Packet0317_misc : w150D6Packet0317Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0317_vertices01 : sliceAll w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0317_vertices02 : sliceAll w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0317_vertices03 : sliceAll w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0317_vertices04 : sliceAll w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0317_vertices_all : sliceLedger w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0317_vertices01, w150D6Packet0317_vertices02, w150D6Packet0317_vertices03, w150D6Packet0317_vertices04] <;> decide

theorem w150D6Packet0317_vertices_all_standard : sliceLedger w150D6Packet0317Packet.geometry.vertices (w150D6Packet0317Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0317_vertices_all

theorem w150D6Packet0317_planes01 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0317_planes02 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0317_planes03 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0317_planes04 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0317_planes05 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0317_planes06 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0317_planes07 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0317_planes_all : sliceLedger w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0317_planes01, w150D6Packet0317_planes02, w150D6Packet0317_planes03, w150D6Packet0317_planes04, w150D6Packet0317_planes05, w150D6Packet0317_planes06, w150D6Packet0317_planes07] <;> decide

theorem w150D6Packet0317_pairs01 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0317_pairs02 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0317_pairs03 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0317_pairs04 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0317_pairs05 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0317_pairs_all : sliceLedger (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0317_pairs01, w150D6Packet0317_pairs02, w150D6Packet0317_pairs03, w150D6Packet0317_pairs04, w150D6Packet0317_pairs05] <;> decide

theorem w150D6Packet0317_volumes01 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0317_volumes02 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0317_volumes03 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0317_volumes04 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0317_volumes05 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0317_volumes06 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0317_volumes07 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0317_volumes_all : sliceLedger (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0317_volumes01, w150D6Packet0317_volumes02, w150D6Packet0317_volumes03, w150D6Packet0317_volumes04, w150D6Packet0317_volumes05, w150D6Packet0317_volumes06, w150D6Packet0317_volumes07] <;> decide

def w150D6Packet0317 : List (ChamberPacket 5) := [w150D6Packet0317Packet]

theorem w150D6Packet0317_checked : w150D6Packet0317.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0317_misc w150D6Packet0317_vertices_all_standard w150D6Packet0317_planes_all w150D6Packet0317_pairs_all w150D6Packet0317_volumes_all, rfl⟩

theorem w150D6Packet0317_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0317) 32651735040000000000000 73858546800 = true := by decide +kernel


end Goldbach.DS7.Finite
