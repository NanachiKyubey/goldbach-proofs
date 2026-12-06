import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part024
import Goldbach.DoubleSieve7Data150MassD5Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0194 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6291, 7377, 9528, 9678, 10326], 12⟩, [⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![456, 660, 828, 828, 828], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![558, 558, 792, 792, 900], 1⟩, ⟨![558, 558, 828, 828, 828], 1⟩, ⟨![558, 558, 786, 849, 849], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 3, 8, 9], ![0, 7, 3, 4, 8], ![0, 7, 2, 3, 4], ![0, 5, 10, 8, 9], ![0, 5, 10, 11, 8], ![0, 5, 6, 11, 8], ![0, 5, 6, 4, 8], ![0, 5, 3, 8, 9], ![0, 5, 3, 4, 8]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨35496, 0⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 51⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 60180⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 42228⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨21, 0⟩], ⟨7200, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 26724⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26724⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 26724⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 160⟩, ⟨92, 0⟩, ⟨0, 357⟩, ⟨0, 357⟩], ⟨0, 603432⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨13, 0⟩, ⟨0, 42⟩, ⟨0, 84⟩], ⟨0, 108972⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 21⟩], ⟨0, 7200⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨55, 0⟩, ⟨0, 357⟩, ⟨357, 0⟩], ⟨42228, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 6, 6, 7, 7], [6, 6, 7, 7], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨9, by decide⟩],
    14134775254479525181802500267121666573479212116319958928746177048019468288⟩,
  ⟨⟨⟨![6336, 7152, 10542, 11010, 11760], 13⟩, [⟨![456, 456, 894, 894, 900], 1⟩, ⟨![456, 456, 888, 900, 900], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![558, 558, 792, 792, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 9, 5, 6, 4], ![0, 9, 5, 3, 4], ![0, 9, 7, 3, 4], ![0, 9, 7, 8, 3], ![0, 9, 8, 5, 3], ![0, 9, 8, 10, 5], ![0, 11, 8, 10, 12], ![0, 11, 9, 8, 10], ![0, 11, 9, 7, 8]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47724, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨31614, 0⟩⟩, [0, 1, 2], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨62316, 0⟩⟩, [0, 1, 2], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩], ⟨23406, 0⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46812, 0⟩⟩, [3, 4], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 99⟩, ⟨0, 135⟩, ⟨0, 119⟩, ⟨0, 153⟩], ⟨0, 349872⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 135⟩, ⟨0, 119⟩, ⟨0, 153⟩], ⟨0, 366288⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨31614, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨23406, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨162, 0⟩, ⟨144, 0⟩, ⟨136, 0⟩, ⟨153, 0⟩], ⟨397902, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨180, 0⟩, ⟨162, 0⟩, ⟨170, 0⟩, ⟨153, 0⟩], ⟨444714, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 46812⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46812⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 6, 6, 6, 6, 6, 6, 7, 7, 7], [6, 6, 6, 6, 6, 6, 7, 7, 7], [8, 9, 9, 10, 10, 11, 11, 11], [9, 9, 10, 10, 11, 11, 11], [10, 12, 12, 11, 11, 11], [12, 12, 11, 11, 11], [13, 11, 11, 11], [11, 11, 11], [14, 14], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨8, by decide⟩],
    14134775254479525181802500267121318124338081223762639846962432165535547392⟩]

theorem w150D5Packet0194_fast : w150D5Packet0194.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0194_checked : w150D5Packet0194.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0194_fast

theorem w150D5Packet0194_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0194) 96745881600000000 4801687776 = true := by decide +kernel

def w150D5Packet0195 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4251, 4545, 7368, 8064, 8172], 9⟩, [⟨![456, 456, 876, 900, 912], 1⟩, ⟨![456, 456, 888, 900, 900], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17124, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 28572⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30396⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨14, by decide⟩],
    14134775254479525181802500267121318124338081233666160161245474364694986752⟩,
  ⟨⟨⟨![4074, 4878, 6300, 6324, 7224], 8⟩, [⟨![564, 564, 786, 786, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![558, 558, 792, 792, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 2], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 26724⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26724⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨18, by decide⟩],
    14134775254479525181802500267121318124335485075333372433148166917370937344⟩,
  ⟨⟨⟨![3396, 3804, 5604, 5808, 6588], 7⟩, [⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 5, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3600, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨2, by decide⟩],
    14134775254479525181802500267121143899766217703269346599163427100211281920⟩,
  ⟨⟨⟨![4707, 5001, 8052, 8724, 9516], 10⟩, [⟨![456, 456, 786, 900, 1002], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![456, 456, 876, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 2, 5], ![0, 7, 1, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 18696⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 34200⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨18696, 0⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨32376, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17124, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [3, 3, 3], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨8, by decide⟩],
    14134775254479525181802500267121143899766217713172866913446469299370721280⟩]

theorem w150D5Packet0195_fast : w150D5Packet0195.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0195_checked : w150D5Packet0195.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0195_fast

theorem w150D5Packet0195_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0195) 96745881600000000 8413103232 = true := by decide +kernel


end Goldbach.DS7.Finite
