import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part136
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0480 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6456, 6528, 8418, 9264, 9336, 10398], 14⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 4], ![0, 1, 2, 9, 3, 4], ![0, 1, 2, 9, 8, 4], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 6, 5], ![0, 11, 12, 10, 4, 5], ![0, 11, 1, 7, 4, 5], ![0, 11, 1, 7, 8, 4], ![0, 11, 1, 10, 4, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 3, 6, 5], ![0, 13, 12, 10, 4, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨34, 0⟩, ⟨0, 26⟩], ⟨11256, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 5628⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨13, 0⟩], ⟨0, 11256⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 13⟩], ⟨5328, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 12, 13], [8, 9, 10, 11, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [2, 9], [3, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [6, 12], [7, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨12432, 0⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 1212⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5], [1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5], [6, 7, 7, 3, 3, 4, 4, 4, 4, 5, 5, 5], [7, 7, 3, 3, 4, 4, 4, 4, 5, 5, 5], [1, 3, 3, 4, 4, 4, 4, 5, 5, 5], [3, 3, 4, 4, 4, 4, 5, 5, 5], [8, 4, 4, 4, 4, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5], [9, 9, 9, 10, 10, 10], [6, 11, 10, 10, 10], [11, 10, 10, 10], [10, 10, 10], [8, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨14, by decide⟩],
    161390602950985728260058146049113980437899296408019605577775172748903448238471460334024178902690596910314310735256092672⟩]

theorem w150D6Packet0480_fast : w150D6Packet0480.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0480_checked : w150D6Packet0480.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0480_fast

theorem w150D6Packet0480_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0480) 32651735040000000000000 28273536000 = true := by decide +kernel

def w150D6Packet0481 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6528, 7188, 8364, 9264, 9336, 9720], 14⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 3, 4, 7, 8], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 9, 7, 8], ![0, 1, 3, 9, 10, 8], ![0, 1, 3, 6, 5, 8], ![0, 1, 3, 6, 10, 8], ![0, 11, 12, 2, 6, 5], ![0, 11, 1, 2, 6, 5], ![0, 11, 1, 6, 5, 8], ![0, 11, 1, 6, 10, 8], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 12, 2, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1116, 0⟩⟩, [0, 2, 3, 4, 12], [1, 5, 6, 7, 13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨8160, 0⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 12, 13], [8, 9, 10, 11, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨0, 8160⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨20436, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩], ⟨0, 5928⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨32, 0⟩, ⟨28, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨39408, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨19176, 0⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨7956, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 0, 0, 2, 2, 2, 2, 3, 3, 3], [5, 5, 0, 0, 2, 2, 2, 2, 3, 3, 3], [0, 6, 6, 2, 2, 2, 2, 3, 3, 3], [6, 6, 2, 2, 2, 2, 3, 3, 3], [7, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3], [8, 8, 8, 9, 9, 9], [10, 10, 9, 9, 9], [11, 9, 9, 9], [9, 9, 9], [0, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨10, by decide⟩],
    161390602950985728260058146049113980437899296408019598837788505961243499571673087088719451782422620295084696729764757504⟩]

theorem w150D6Packet0481_fast : w150D6Packet0481.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0481_checked : w150D6Packet0481.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0481_fast

theorem w150D6Packet0481_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0481) 32651735040000000000000 27433728000 = true := by decide +kernel


end Goldbach.DS7.Finite
