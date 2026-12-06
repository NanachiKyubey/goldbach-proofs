import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part018
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0082 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8969, 9626, 10070, 11372, 11624, 13139], 18⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 2, 4, 5], ![0, 1, 11, 2, 7, 5], ![0, 1, 11, 10, 4, 5], ![0, 1, 11, 9, 7, 5], ![0, 1, 11, 9, 10, 5], ![0, 2, 7, 6, 5, 12], ![0, 2, 3, 4, 5, 12], ![0, 2, 3, 4, 13, 12], ![0, 2, 3, 6, 5, 12]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12276⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 221⟩, ⟨0, 104⟩, ⟨0, 52⟩, ⟨0, 221⟩, ⟨0, 357⟩], ⟨0, 569304⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 30600⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30600, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 23⟩], ⟨0, 27456⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 12276⟩⟩, [4, 9], [5, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 25⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [6, 7], [9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2232⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨42876, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨42876, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42876⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4], [5, 5, 6, 6, 6, 6, 6, 4, 4, 4, 4], [7, 6, 6, 6, 6, 6, 4, 4, 4, 4], [6, 6, 6, 6, 6, 4, 4, 4, 4], [0, 8, 9, 9, 4, 4, 4, 4], [8, 9, 9, 4, 4, 4, 4], [10, 10, 4, 4, 4, 4], [7, 4, 4, 4, 4], [4, 4, 4, 4], [11, 11, 11], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722242144119921657317665901733298714611745094638159653391190725351252323963919925248⟩]

theorem w150D6Packet0082_fast : w150D6Packet0082.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0082_checked : w150D6Packet0082.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0082_fast

theorem w150D6Packet0082_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0082) 32651735040000000000000 1763516590560 = true := by decide +kernel

def w150D6Packet0083 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8304, 8518, 8946, 10272, 10464, 11096], 16⟩, [⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 10, 6, 7, 8, 9], ![0, 10, 11, 7, 8, 9], ![0, 10, 11, 12, 8, 9], ![0, 10, 11, 12, 13, 9]], [
      ⟨⟨![⟨17, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨21252, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨81804, 0⟩⟩, [0], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨533, 0⟩, ⟨533, 0⟩, ⟨0, 312⟩, ⟨1082, 0⟩], ⟨1196316, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨533, 0⟩, ⟨533, 0⟩, ⟨385, 0⟩, ⟨385, 0⟩], ⟨1196316, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨615, 0⟩, ⟨451, 0⟩, ⟨385, 0⟩, ⟨385, 0⟩], ⟨1196316, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨43, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 6, 6], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119921657317665901733298714611031470791806673609117907395056251582816452608⟩]

theorem w150D6Packet0083_fast : w150D6Packet0083.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0083_checked : w150D6Packet0083.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0083_fast

theorem w150D6Packet0083_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0083) 32651735040000000000000 880145788800 = true := by decide +kernel


end Goldbach.DS7.Finite
