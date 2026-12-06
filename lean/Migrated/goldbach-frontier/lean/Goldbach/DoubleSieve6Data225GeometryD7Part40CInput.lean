import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part17

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk200Packet : ChamberPacket 6 :=
  ⟨⟨⟨![11233, 11427, 11524, 11718, 13248, 13472, 13778], 24⟩, [⟨![464, 464, 464, 464, 566, 566, 612], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 464, 552, 552, 640], 1⟩, ⟨![965, 965, 965, 965, 1076, 1132, 1132], 2⟩, ⟨![1392, 1466, 1466, 1466, 1614, 1698, 1698], 3⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 464, 501, 501, 552, 552, 566], 1⟩, ⟨![1392, 1466, 1466, 1466, 1656, 1656, 1698], 3⟩, ⟨![965, 965, 965, 965, 1104, 1104, 1132], 2⟩, ⟨![464, 464, 464, 464, 538, 566, 640], 1⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![951, 951, 951, 951, 1132, 1132, 1132], 2⟩, ⟨![1392, 1438, 1438, 1438, 1698, 1698, 1698], 3⟩, ⟨![464, 464, 487, 487, 566, 566, 566], 1⟩, ⟨![464, 464, 464, 510, 566, 566, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 3, 4, 5], ![0, 1, 2, 10, 8, 7, 6], ![0, 11, 1, 3, 4, 5, 6], ![0, 11, 1, 3, 4, 7, 6], ![0, 11, 1, 3, 8, 7, 6], ![0, 11, 1, 10, 8, 7, 6], ![0, 11, 12, 1, 4, 5, 6], ![0, 11, 12, 1, 4, 7, 6], ![0, 11, 12, 1, 10, 7, 6], ![0, 11, 12, 13, 1, 5, 6], ![0, 11, 12, 13, 1, 10, 6], ![0, 11, 12, 13, 14, 1, 10]], [
      ⟨⟨![⟨14, 0⟩, ⟨42, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨25984, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨25984, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 25984⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨0, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7, 9, 10, 12], [4, 8, 11, 13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨67868, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 20942⟩⟩, [5, 9], [6, 10]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 7⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 20942⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨41884, 0⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨41884, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨41884, 0⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 3, 7, 7, 7, 7, 7, 7], [6, 3, 7, 7, 7, 7, 7, 7], [3, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7], [5, 3, 8, 8, 8], [3, 8, 8, 8], [8, 8, 8], [3, 9], [9], []],
    [VerifiedMassRow.fromChunk massD7Chunk132 massD7Chunk132_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk132 massD7Chunk132_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk132 massD7Chunk132_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk132 massD7Chunk132_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨10, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124645383242164002146954957630753833467462034799138639715101720414552713276106885207291367033667584⟩

end Goldbach.DS6.Finite
