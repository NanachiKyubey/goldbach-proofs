import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part009
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0076 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4884, 5460, 5748, 8136, 8172], 9⟩, [⟨![600, 600, 600, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![596, 596, 596, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![592, 592, 592, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩], ⟨14100, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩, ⟨16, 0⟩], ⟨28800, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨14, 0⟩, ⟨18, 0⟩, ⟨15, 0⟩], ⟨42300, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨25, by decide⟩],
    14134775254479536951368242425134651669217307970132704540685702609252646912⟩,
  ⟨⟨⟨![3840, 4800, 4992, 7248, 7920], 8⟩, [⟨![456, 615, 615, 900, 1014], 1⟩, ⟨![456, 609, 609, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 9216⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 9216⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 14388⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨29, by decide⟩],
    14134775254479536951368242425134477444648050739273556385546675561441525760⟩,
  ⟨⟨⟨![5100, 5676, 6408, 9060, 9756], 10⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 3, 6], ![0, 7, 1, 3, 4], ![0, 7, 1, 3, 6], ![0, 7, 8, 1, 6], ![0, 9, 2, 3, 4], ![0, 9, 7, 3, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 20472⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩], ⟨21792, 0⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩], ⟨25644, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨11448, 0⟩⟩, [3, 4, 5], [6, 7]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 5, 6, 6], [5, 6, 6], [6, 6], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨3, by decide⟩],
    14134775254479536951368242425134477444648040598068754264564684308369899520⟩]

theorem w150D5Packet0076_fast : w150D5Packet0076.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0076_checked : w150D5Packet0076.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0076_fast

theorem w150D5Packet0076_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0076) 96745881600000000 2173879296 = true := by decide +kernel

def w150D5Packet0077 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4422, 5340, 5658, 8136, 8844], 9⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 2, 6, 5], ![0, 7, 1, 3, 4], ![0, 7, 1, 3, 5], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨12888, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 33360⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨9, by decide⟩],
    14134775254479536951368242425134477444648040598068754559711463587815882752⟩,
  ⟨⟨⟨![4356, 4752, 4950, 7248, 7494], 8⟩, [⟨![592, 592, 592, 912, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![596, 596, 596, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 3, 4], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩], ⟨0, 7296⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 9216⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨16, 0⟩], ⟨14592, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨13, by decide⟩],
    14134775254479536951368242425134477444645444449639411292886697543928381440⟩,
  ⟨⟨⟨![4752, 5328, 5652, 8136, 8532], 9⟩, [⟨![558, 558, 660, 900, 924], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 3], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 33156⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨19, by decide⟩],
    14134775254479536951368242425134477444645444449639486850750419060205289472⟩]

theorem w150D5Packet0077_fast : w150D5Packet0077.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0077_checked : w150D5Packet0077.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0077_fast

theorem w150D5Packet0077_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0077) 96745881600000000 1120490496 = true := by decide +kernel


end Goldbach.DS7.Finite
