import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part009
import Goldbach.DoubleSieve7Data150MassD5Part010
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0078 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4632, 5442, 5466, 8124, 8736], 9⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 3, 6], ![0, 7, 2, 3, 4], ![0, 8, 7, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 35592⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 52332⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨24, by decide⟩],
    14134775254479536951368242425134477444645444449639487145897198339651272704⟩,
  ⟨⟨⟨![2800, 2806, 2818, 4512, 5064], 5⟩, [⟨![562, 562, 562, 900, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨25, by decide⟩],
    14134775254479536951368242425134477444645444449639487164325928014851342336⟩,
  ⟨⟨⟨![5304, 6090, 6678, 9960, 11568], 11⟩, [⟨![456, 615, 615, 900, 1014], 1⟩, ⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 609, 609, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 9, 3, 4, 5], ![0, 9, 3, 6, 5], ![0, 9, 10, 4, 5], ![0, 9, 8, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 14388⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨19560, 0⟩⟩, [0, 1, 2, 5, 6], [3, 4, 8]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨15, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩], ⟨68364, 0⟩⟩, [0, 1, 2], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 9216⟩⟩, [3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 152⟩], ⟨0, 164232⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨68364, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨9216, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 2], [3, 1, 1, 2, 2, 2, 2], [1, 1, 2, 2, 2, 2], [4, 5, 5, 5, 5], [5, 5, 5, 5], [6, 7, 1], [7, 1], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨8, by decide⟩],
    14134775254479536951368242425134390332362118979026909761647173028779393024⟩,
  ⟨⟨⟨![4016, 4208, 4592, 7248, 8736], 8⟩, [⟨![528, 528, 528, 900, 1116], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 2, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 3444⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨12, by decide⟩],
    14134775254479536951368242425134390332362119612852209894190603452331065344⟩]

theorem w150D5Packet0078_fast : w150D5Packet0078.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0078_checked : w150D5Packet0078.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0078_fast

theorem w150D5Packet0078_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0078) 96745881600000000 2423996928 = true := by decide +kernel

def w150D5Packet0079 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4428, 4752, 5328, 8136, 9756], 9⟩, [⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 2, 6], ![0, 7, 1, 3, 4], ![0, 7, 1, 5, 3], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 35388⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨10044, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 35388⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨20088, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨18, by decide⟩],
    14134775254479536951368242425134390332362118979026909780075902703979462656⟩,
  ⟨⟨⟨![3984, 4176, 5088, 7248, 8304], 8⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 5, 3], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩], ⟨21792, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 20472⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨2, by decide⟩],
    14134775254479536951368242425134390332362108837822107640665181775707766784⟩,
  ⟨⟨⟨![4974, 5328, 6222, 9036, 10440], 10⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 2, 5, 6], ![0, 7, 8, 2, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 3, 5], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [0, 4], [1, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨23232, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 38532⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 49392⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 33360⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 2, 3, 3, 3], [1, 2, 3, 3, 3], [2, 3, 3, 3], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨9, by decide⟩],
    14134775254479536951368242425134390332362108837822107935811961055153750016⟩]

theorem w150D5Packet0079_fast : w150D5Packet0079.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0079_checked : w150D5Packet0079.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0079_fast

theorem w150D5Packet0079_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0079) 96745881600000000 901891584 = true := by decide +kernel


end Goldbach.DS7.Finite
