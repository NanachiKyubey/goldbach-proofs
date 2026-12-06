import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part015
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0131 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5961, 6843, 7968, 10848, 11580], 12⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 7, 6, 3, 4], ![0, 10, 11, 2, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26520⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨21348, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [3, 6, 7, 8], [4, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 21348⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨31692, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 20472⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [2, 7, 7, 4, 4], [7, 7, 4, 4], [4, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨14, by decide⟩],
    14134775254479530674266507038453713608858617390402338162209239844335386624⟩,
  ⟨⟨⟨![5919, 6813, 8016, 10896, 11556], 12⟩, [⟨![456, 648, 672, 912, 912], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 7, 4], ![0, 1, 3, 7, 4], ![0, 1, 3, 8, 7], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 8], ![0, 9, 10, 1, 2], ![0, 11, 1, 2, 5], ![0, 11, 1, 6, 5], ![0, 11, 10, 1, 2]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 17328⟩⟩, [0, 1, 9], [2, 3, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨25152, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨21552, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3600, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩, ⟨1, 0⟩], ⟨15024, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 82752⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨28752, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [2, 4, 7, 7, 7], [4, 7, 7, 7], [7, 7, 7], [1, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨26, by decide⟩],
    14134775254479530674266507038453713608858617390402319272743325957940576256⟩]

theorem w150D5Packet0131_fast : w150D5Packet0131.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0131_checked : w150D5Packet0131.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0131_fast

theorem w150D5Packet0131_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0131) 96745881600000000 614117376 = true := by decide +kernel

def w150D5Packet0132 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3672, 4872, 5304, 7224, 7728], 8⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨28188, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨1668, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 16968⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨0, by decide⟩],
    14134775254479530674266507038453713608858617390402338457356019123781369856⟩,
  ⟨⟨⟨![4086, 4866, 5304, 7224, 7320], 8⟩, [⟨![564, 564, 660, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 8⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 6900⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 16⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 29100⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 40320⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨4, by decide⟩],
    14134775254479530674266507038453713608856021241973070748394974596170776576⟩,
  ⟨⟨⟨![2304, 3288, 3312, 4512, 4584], 5⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨5, by decide⟩],
    14134775254479530674266507038453713608856021241973071043541753875616759808⟩,
  ⟨⟨⟨![4287, 4581, 5976, 8136, 9420], 9⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨20472, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨20472, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 31692⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26520⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨11, by decide⟩],
    14134775254479530674266507038453626496572685630155691538309737311673253888⟩]

theorem w150D5Packet0132_fast : w150D5Packet0132.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0132_checked : w150D5Packet0132.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0132_fast

theorem w150D5Packet0132_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0132) 96745881600000000 132254208 = true := by decide +kernel

def w150D5Packet0133 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4251, 4545, 6012, 8172, 9420], 9⟩, [⟨![456, 456, 672, 912, 1104], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 1, 2, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 1, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17328, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17328, 0⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨28752, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨28752, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [1, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨17, by decide⟩],
    14134775254479530674266507038453626496572685630155672648843823425278443520⟩,
  ⟨⟨⟨![3672, 4092, 5304, 7224, 8508], 8⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨38532, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨12012, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 27312⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨21, by decide⟩],
    14134775254479530674266507038453626496572685630155691833456516591119237120⟩,
  ⟨⟨⟨![2298, 2310, 3312, 4512, 5568], 5⟩, [⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨22, by decide⟩],
    14134775254479530674266507038453626496572685630155691851885246266319306752⟩,
  ⟨⟨⟨![2286, 2298, 3312, 4512, 5592], 5⟩, [⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![462, 462, 660, 900, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨23, by decide⟩],
    14134775254479530674266507038453582940429719750032368539359034247684816896⟩]

theorem w150D5Packet0133_fast : w150D5Packet0133.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0133_checked : w150D5Packet0133.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0133_fast

theorem w150D5Packet0133_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0133) 96745881600000000 116577792 = true := by decide +kernel


end Goldbach.DS7.Finite
