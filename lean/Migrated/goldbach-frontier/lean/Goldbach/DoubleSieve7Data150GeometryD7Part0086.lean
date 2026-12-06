import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD7Part010
import Goldbach.DoubleSieve7Data150MassD7Part011
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0086Packet : ChamberPacket 6 :=
  ⟨⟨⟨![11070, 11450, 11545, 11797, 11987, 12367, 16184], 24⟩, [⟨![456, 456, 456, 456, 456, 648, 672], 1⟩, ⟨![456, 456, 456, 456, 456, 644, 676], 1⟩, ⟨![1462, 1462, 1462, 1462, 1462, 1462, 2028], 3⟩, ⟨![2280, 2468, 2468, 2468, 2468, 2468, 3380], 5⟩, ⟨![456, 456, 503, 503, 503, 503, 676], 1⟩, ⟨![1368, 1368, 1368, 1556, 1556, 1556, 2028], 3⟩, ⟨![456, 456, 456, 456, 550, 550, 676], 1⟩, ⟨![488, 488, 488, 488, 488, 488, 672], 1⟩, ⟨![2280, 2472, 2472, 2472, 2472, 2472, 3360], 5⟩, ⟨![456, 456, 504, 504, 504, 504, 672], 1⟩, ⟨![456, 456, 456, 520, 520, 520, 672], 1⟩, ⟨![456, 456, 456, 456, 552, 552, 672], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 5, 6], ![0, 7, 8, 9, 10, 11, 6]], [
      ⟨⟨![⟨48, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨140352, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨137616, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨43, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨137616, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨44, 0⟩, ⟨48, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨137616, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨137616, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0059 w150MassD7Chunk0059_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0060 w150MassD7Chunk0060_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0060 w150MassD7Chunk0060_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0061 w150MassD7Chunk0061_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0061 w150MassD7Chunk0061_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0062 w150MassD7Chunk0062_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146091420648488415079566291784049050340551264452873866115656609301701649060414109136403096678501863472824327991144765298757143255383519041610273362118146554593280⟩

theorem w150D7Packet0086_misc : w150D7Packet0086Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D7Packet0086_vertices01 : sliceAll w150D7Packet0086Packet.geometry.vertices (fastVertexTest w150D7Packet0086Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D7Packet0086_vertices02 : sliceAll w150D7Packet0086Packet.geometry.vertices (fastVertexTest w150D7Packet0086Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D7Packet0086_vertices03 : sliceAll w150D7Packet0086Packet.geometry.vertices (fastVertexTest w150D7Packet0086Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D7Packet0086_vertices_all : sliceLedger w150D7Packet0086Packet.geometry.vertices (fastVertexTest w150D7Packet0086Packet witness150Geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0086_vertices01, w150D7Packet0086_vertices02, w150D7Packet0086_vertices03] <;> decide

theorem w150D7Packet0086_vertices_all_standard : sliceLedger w150D7Packet0086Packet.geometry.vertices (w150D7Packet0086Packet.vertexTest witness150Geometry) 0 [4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D7Packet0086_vertices_all

theorem w150D7Packet0086_planes01 : sliceAll w150D7Packet0086Packet.geometry.planes (fun G => G.check w150D7Packet0086Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D7Packet0086_planes02 : sliceAll w150D7Packet0086Packet.geometry.planes (fun G => G.check w150D7Packet0086Packet.geometry) 3 2 = true := by
  decide +kernel

theorem w150D7Packet0086_planes_all : sliceLedger w150D7Packet0086Packet.geometry.planes (fun G => G.check w150D7Packet0086Packet.geometry) 0 [3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0086_planes01, w150D7Packet0086_planes02] <;> decide

theorem w150D7Packet0086_pairs01 : sliceAll (List.range w150D7Packet0086Packet.geometry.faces.length) w150D7Packet0086Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D7Packet0086_pairs02 : sliceAll (List.range w150D7Packet0086Packet.geometry.faces.length) w150D7Packet0086Packet.pairTests 4 2 = true := by
  decide +kernel

theorem w150D7Packet0086_pairs_all : sliceLedger (List.range w150D7Packet0086Packet.geometry.faces.length) w150D7Packet0086Packet.pairTests 0 [4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0086_pairs01, w150D7Packet0086_pairs02] <;> decide

theorem w150D7Packet0086_volumes01 : sliceAll (List.finRange w150D7Packet0086Packet.masses.length) (w150D7Packet0086Packet.massTest witness150Geometry [3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D7Packet0086_volumes02 : sliceAll (List.finRange w150D7Packet0086Packet.masses.length) (w150D7Packet0086Packet.massTest witness150Geometry [3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D7Packet0086_volumes_all : sliceLedger (List.finRange w150D7Packet0086Packet.masses.length) (w150D7Packet0086Packet.massTest witness150Geometry [3, 4, 5]) 0 [3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0086_volumes01, w150D7Packet0086_volumes02] <;> decide

def w150D7Packet0086 : List (ChamberPacket 6) := [w150D7Packet0086Packet]

theorem w150D7Packet0086_checked : w150D7Packet0086.all (fun row => row.check witness150Geometry [3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D7Packet0086_misc w150D7Packet0086_vertices_all_standard w150D7Packet0086_planes_all w150D7Packet0086_pairs_all w150D7Packet0086_volumes_all, rfl⟩

theorem w150D7Packet0086_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0086) 431982454579200000000000000000 2275756211680000 = true := by decide +kernel


end Goldbach.DS7.Finite
