import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part116
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0398Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9141, 9595, 9886, 10266, 12200, 13712], 18⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 2, 3, 9, 10], ![0, 1, 2, 3, 9, 5], ![0, 1, 2, 9, 7, 5], ![0, 11, 2, 3, 9, 10], ![0, 11, 2, 3, 9, 5], ![0, 11, 2, 9, 7, 5], ![0, 11, 12, 2, 3, 5], ![0, 11, 12, 2, 7, 5], ![0, 11, 12, 13, 3, 5], ![0, 14, 2, 3, 4, 5], ![0, 14, 2, 6, 4, 5], ![0, 14, 2, 6, 7, 5], ![0, 14, 15, 3, 4, 5], ![0, 14, 15, 13, 3, 5], ![0, 14, 12, 2, 3, 5], ![0, 14, 12, 2, 7, 5], ![0, 14, 12, 13, 3, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [0, 15], [1, 2, 16, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0, 1, 2, 15, 16, 17, 18], [6, 7, 8, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [1, 3, 16], [2, 4, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨54684, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 69630⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨43, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [12, 20], [13, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [12, 13, 20, 21], [14, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [15, 16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨69630, 0⟩⟩, [18, 19], [20, 21, 22]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [8, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [10, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13], [11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13], [12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13], [14, 15, 13, 13, 13, 13, 13, 13, 13, 13], [15, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13], [0, 0, 16, 16, 2, 2, 2], [5, 16, 16, 2, 2, 2], [16, 16, 2, 2, 2], [2, 17, 17, 17], [17, 17, 17], [14, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0693 w150MassD6Chunk0693_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0694 w150MassD6Chunk0694_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0694 w150MassD6Chunk0694_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0694 w150MassD6Chunk0694_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0694 w150MassD6Chunk0694_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0694 w150MassD6Chunk0694_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0694 w150MassD6Chunk0694_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0694 w150MassD6Chunk0694_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351912078851750028168814037217867280216671371179824147524429895164324541890560⟩

theorem w150D6Packet0398_misc : w150D6Packet0398Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0398_vertices01 : sliceAll w150D6Packet0398Packet.geometry.vertices (fastVertexTest w150D6Packet0398Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0398_vertices02 : sliceAll w150D6Packet0398Packet.geometry.vertices (fastVertexTest w150D6Packet0398Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0398_vertices03 : sliceAll w150D6Packet0398Packet.geometry.vertices (fastVertexTest w150D6Packet0398Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0398_vertices04 : sliceAll w150D6Packet0398Packet.geometry.vertices (fastVertexTest w150D6Packet0398Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0398_vertices_all : sliceLedger w150D6Packet0398Packet.geometry.vertices (fastVertexTest w150D6Packet0398Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0398_vertices01, w150D6Packet0398_vertices02, w150D6Packet0398_vertices03, w150D6Packet0398_vertices04] <;> decide

theorem w150D6Packet0398_vertices_all_standard : sliceLedger w150D6Packet0398Packet.geometry.vertices (w150D6Packet0398Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0398_vertices_all

theorem w150D6Packet0398_planes01 : sliceAll w150D6Packet0398Packet.geometry.planes (fun G => G.check w150D6Packet0398Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0398_planes02 : sliceAll w150D6Packet0398Packet.geometry.planes (fun G => G.check w150D6Packet0398Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0398_planes03 : sliceAll w150D6Packet0398Packet.geometry.planes (fun G => G.check w150D6Packet0398Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0398_planes04 : sliceAll w150D6Packet0398Packet.geometry.planes (fun G => G.check w150D6Packet0398Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0398_planes05 : sliceAll w150D6Packet0398Packet.geometry.planes (fun G => G.check w150D6Packet0398Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0398_planes06 : sliceAll w150D6Packet0398Packet.geometry.planes (fun G => G.check w150D6Packet0398Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0398_planes_all : sliceLedger w150D6Packet0398Packet.geometry.planes (fun G => G.check w150D6Packet0398Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0398_planes01, w150D6Packet0398_planes02, w150D6Packet0398_planes03, w150D6Packet0398_planes04, w150D6Packet0398_planes05, w150D6Packet0398_planes06] <;> decide

theorem w150D6Packet0398_pairs01 : sliceAll (List.range w150D6Packet0398Packet.geometry.faces.length) w150D6Packet0398Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0398_pairs02 : sliceAll (List.range w150D6Packet0398Packet.geometry.faces.length) w150D6Packet0398Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0398_pairs03 : sliceAll (List.range w150D6Packet0398Packet.geometry.faces.length) w150D6Packet0398Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0398_pairs04 : sliceAll (List.range w150D6Packet0398Packet.geometry.faces.length) w150D6Packet0398Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0398_pairs05 : sliceAll (List.range w150D6Packet0398Packet.geometry.faces.length) w150D6Packet0398Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0398_pairs06 : sliceAll (List.range w150D6Packet0398Packet.geometry.faces.length) w150D6Packet0398Packet.pairTests 20 3 = true := by
  decide +kernel

theorem w150D6Packet0398_pairs_all : sliceLedger (List.range w150D6Packet0398Packet.geometry.faces.length) w150D6Packet0398Packet.pairTests 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0398_pairs01, w150D6Packet0398_pairs02, w150D6Packet0398_pairs03, w150D6Packet0398_pairs04, w150D6Packet0398_pairs05, w150D6Packet0398_pairs06] <;> decide

theorem w150D6Packet0398_volumes01 : sliceAll (List.finRange w150D6Packet0398Packet.masses.length) (w150D6Packet0398Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0398_volumes02 : sliceAll (List.finRange w150D6Packet0398Packet.masses.length) (w150D6Packet0398Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0398_volumes03 : sliceAll (List.finRange w150D6Packet0398Packet.masses.length) (w150D6Packet0398Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0398_volumes04 : sliceAll (List.finRange w150D6Packet0398Packet.masses.length) (w150D6Packet0398Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0398_volumes05 : sliceAll (List.finRange w150D6Packet0398Packet.masses.length) (w150D6Packet0398Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0398_volumes06 : sliceAll (List.finRange w150D6Packet0398Packet.masses.length) (w150D6Packet0398Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0398_volumes07 : sliceAll (List.finRange w150D6Packet0398Packet.masses.length) (w150D6Packet0398Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0398_volumes08 : sliceAll (List.finRange w150D6Packet0398Packet.masses.length) (w150D6Packet0398Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 2 = true := by
  decide +kernel

theorem w150D6Packet0398_volumes_all : sliceLedger (List.finRange w150D6Packet0398Packet.masses.length) (w150D6Packet0398Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0398_volumes01, w150D6Packet0398_volumes02, w150D6Packet0398_volumes03, w150D6Packet0398_volumes04, w150D6Packet0398_volumes05, w150D6Packet0398_volumes06, w150D6Packet0398_volumes07, w150D6Packet0398_volumes08] <;> decide

def w150D6Packet0398 : List (ChamberPacket 5) := [w150D6Packet0398Packet]

theorem w150D6Packet0398_checked : w150D6Packet0398.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0398_misc w150D6Packet0398_vertices_all_standard w150D6Packet0398_planes_all w150D6Packet0398_pairs_all w150D6Packet0398_volumes_all, rfl⟩

theorem w150D6Packet0398_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0398) 32651735040000000000000 48222182400 = true := by decide +kernel


end Goldbach.DS7.Finite
