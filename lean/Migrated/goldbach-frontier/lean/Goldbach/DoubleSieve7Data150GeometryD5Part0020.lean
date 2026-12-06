import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part002
import Goldbach.DoubleSieve7Data150MassD5Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0020 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7962, 9018, 10038, 10656, 19926], 16⟩, [⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 3], ![0, 9, 12, 2, 3], ![0, 9, 12, 11, 3], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 13, 10, 11, 3], ![0, 13, 14, 6, 3], ![0, 13, 14, 11, 3], ![0, 15, 1, 2, 3], ![0, 15, 1, 6, 3], ![0, 15, 12, 2, 3], ![0, 15, 12, 11, 3], ![0, 15, 14, 6, 3], ![0, 15, 14, 11, 3]], [
      ⟨⟨![⟨24, 0⟩, ⟨4, 0⟩, ⟨35, 0⟩, ⟨28, 0⟩], ⟨55020, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 8⟩], ⟨1380, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩, ⟨0, 4⟩], ⟨4680, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 16, 18, 19, 22], [6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3168⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 12600⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨7980, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨3, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨47040, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3300⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨4, 0⟩, ⟨59, 0⟩, ⟨4, 0⟩], ⟨65964, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 2724⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 1⟩], ⟨0, 15336⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 900⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9864⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 12612⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 7164⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [10, 20], [11, 21]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨4, 0⟩, ⟨11, 0⟩, ⟨0, 3⟩], ⟨12792, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 22032⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 6264⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 10⟩], ⟨0, 8964⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 10764⟩⟩, [20, 21], [22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [16, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [17, 3, 3, 18, 18, 19, 19, 19, 19, 19, 19], [3, 3, 18, 18, 19, 19, 19, 19, 19, 19], [14, 20, 20, 19, 19, 19, 19, 19, 19], [20, 20, 19, 19, 19, 19, 19, 19], [3, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19], [21, 3, 3, 22, 22], [3, 3, 22, 22], [16, 23, 23], [23, 23], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨2, by decide⟩],
    14134775254479536951368417805330793817462102989786369817737221012252000256⟩]

theorem w150D5Packet0020_fast : w150D5Packet0020.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0020_checked : w150D5Packet0020.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0020_fast

theorem w150D5Packet0020_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0020) 96745881600000000 858221568 = true := by decide +kernel

def w150D5Packet0021 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7962, 8058, 9978, 10656, 20946], 16⟩, [⟨![465, 465, 660, 660, 1350], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 11, 5, 4], ![0, 9, 11, 10, 4], ![0, 9, 11, 10, 12], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 14, 8, 5, 4], ![0, 14, 8, 7, 4], ![0, 14, 13, 10, 12], ![0, 14, 13, 15, 12], ![0, 14, 13, 7, 4], ![0, 14, 13, 10, 4], ![0, 14, 11, 5, 4], ![0, 14, 11, 10, 4], ![0, 14, 11, 10, 12]], [
      ⟨⟨![⟨0, 8⟩, ⟨8, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨660, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 12], [3, 4, 5, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 3840⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 57⟩, ⟨0, 62⟩, ⟨0, 62⟩], ⟨0, 106020⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 10980⟩⟩, [0, 1, 2, 3, 4, 5], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨13860, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩], ⟨0, 5940⟩⟩, [4, 15], [5, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 10⟩], ⟨0, 30420⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 2⟩], ⟨0, 5820⟩⟩, [6, 7], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 31⟩], ⟨0, 18600⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6480⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 67⟩, ⟨0, 1⟩, ⟨0, 66⟩, ⟨0, 34⟩], ⟨0, 97620⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 33⟩, ⟨0, 16⟩], ⟨0, 47220⟩⟩, [9, 21], [10, 22]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2910⟩⟩, [9, 21], [11, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 33⟩, ⟨0, 17⟩], ⟨0, 48810⟩⟩, [10, 22], [11, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 65⟩, ⟨0, 62⟩, ⟨62, 0⟩], ⟨0, 31620⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 3⟩, ⟨0, 62⟩, ⟨0, 0⟩], ⟨0, 72540⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 10980⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 62⟩, ⟨0, 31⟩], ⟨0, 89280⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5160⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 31⟩, ⟨0, 24⟩], ⟨0, 52110⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨31, 0⟩, ⟨0, 0⟩], ⟨36270, 0⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6480, 0⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 62⟩, ⟨31, 0⟩], ⟨0, 52080⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨31, 0⟩], ⟨18600, 0⟩⟩, [19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 12, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [15, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [2, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17, 17, 17, 17], [7, 18, 18, 19, 19, 20, 20, 20], [18, 18, 19, 19, 20, 20, 20], [21, 22, 22, 23, 23, 23], [22, 22, 23, 23, 23], [24, 25, 25, 25], [25, 25, 25], [13, 14], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨1, by decide⟩],
    14134775254479536951368417805330793817462102989786369854621701960416362496⟩,
  ⟨⟨⟨![4492, 4624, 4690, 5328, 9666], 8⟩, [⟨![580, 580, 580, 660, 1200], 1⟩, ⟨![576, 576, 576, 672, 1200], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 8760⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 6⟩], ⟨0, 3960⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 1980⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨5, by decide⟩],
    14134775254479536951368417805330793817459506841356950697900258725711577088⟩]

theorem w150D5Packet0021_fast : w150D5Packet0021.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0021_checked : w150D5Packet0021.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0021_fast

theorem w150D5Packet0021_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0021) 96745881600000000 133830144 = true := by decide +kernel

def w150D5Packet0022 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6600, 6900, 7158, 7992, 14550], 12⟩, [⟨![558, 558, 624, 660, 1200], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 10, 1, 2, 3], ![0, 10, 1, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 3]], [
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩], ⟨11880, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 7⟩, ⟨0, 4⟩, ⟨0, 11⟩], ⟨0, 19800⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨7, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩], ⟨11880, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 7⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 11496⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 9⟩], ⟨0, 8304⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6696⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 3960⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 10200⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨3504, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 1, 1], [8, 8, 1, 1], [1, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨17, by decide⟩],
    14134775254479536951368417805330793817459506841357101813627708355335159808⟩,
  ⟨⟨⟨![6444, 7020, 7092, 7992, 14652], 12⟩, [⟨![492, 624, 624, 660, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 11, 6, 2, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5748⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 11496⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 10⟩], ⟨0, 7848⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 15180⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨1, 0⟩], ⟨0, 11880⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 19800⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨3, 0⟩], ⟨0, 10560⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 16⟩, ⟨3, 0⟩, ⟨0, 11⟩], ⟨0, 19800⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨29, by decide⟩],
    14134775254479536951368417805330793817459506841357102403922955764087390208⟩]

theorem w150D5Packet0022_fast : w150D5Packet0022.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0022_checked : w150D5Packet0022.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0022_fast

theorem w150D5Packet0022_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0022) 96745881600000000 135986688 = true := by decide +kernel


end Goldbach.DS7.Finite
