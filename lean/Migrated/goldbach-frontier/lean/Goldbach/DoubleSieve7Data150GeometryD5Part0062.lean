import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part007
import Goldbach.DoubleSieve7Data150MassD5Part008
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0062 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5958, 6510, 7014, 9612, 10506], 11⟩, [⟨![558, 558, 660, 900, 924], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![600, 600, 600, 828, 972], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 8, 6, 7], ![0, 5, 8, 9, 6], ![0, 5, 1, 3, 4], ![0, 10, 6, 3, 4], ![0, 10, 6, 7, 4], ![0, 10, 2, 3, 4]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 35112⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [0], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 75⟩, ⟨0, 112⟩, ⟨0, 0⟩], ⟨0, 163200⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨30600, 0⟩⟩, [1, 2], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨31512, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨5, 0⟩], ⟨540, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨18, 0⟩, ⟨0, 15⟩], ⟨0, 1620⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1], [2, 3, 3, 4, 5, 5, 5], [3, 3, 4, 5, 5, 5], [6, 7, 5, 5, 5], [7, 5, 5, 5], [5, 5, 5], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨27, by decide⟩],
    14134775254479536951368254117147576091868790079118148581014576307665633280⟩,
  ⟨⟨⟨![5031, 5556, 5802, 7230, 8781], 9⟩, [⟨![582, 660, 660, 786, 912], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![600, 600, 600, 828, 972], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 8, 6, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 30⟩], ⟨0, 37440⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 11076⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 11790⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨2784, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨4, by decide⟩],
    14134775254479536951368254117147576091868790069214628561878313387952177152⟩]

theorem w150D5Packet0062_fast : w150D5Packet0062.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0062_checked : w150D5Packet0062.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0062_fast

theorem w150D5Packet0062_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0062) 96745881600000000 5002650720 = true := by decide +kernel

def w150D5Packet0063 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7878, 9135, 9429, 12792, 14766], 15⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![600, 600, 600, 828, 972], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 10, 9], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 3], ![0, 7, 8, 5, 3], ![0, 11, 1, 2, 5], ![0, 11, 7, 8, 10], ![0, 11, 7, 2, 5], ![0, 11, 7, 8, 5], ![0, 11, 12, 7, 10], ![0, 13, 8, 3, 4], ![0, 13, 8, 9, 4], ![0, 13, 8, 10, 9], ![0, 13, 6, 3, 4], ![0, 13, 8, 10, 14]], [
      ⟨⟨![⟨0, 285⟩, ⟨0, 293⟩, ⟨0, 277⟩, ⟨0, 60⟩], ⟨0, 560160⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨285, 0⟩, ⟨293, 0⟩, ⟨319, 0⟩, ⟨60, 0⟩], ⟨587880, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 16428⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 37344⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [0, 1, 2], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨1632, 0⟩, ⟨27, 0⟩, ⟨1707, 0⟩, ⟨1819, 0⟩], ⟨3525732, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨4320, 0⟩, ⟨15, 0⟩, ⟨4575, 0⟩, ⟨4879, 0⟩], ⟨9390420, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 288⟩, ⟨0, 1⟩, ⟨0, 305⟩, ⟨0, 321⟩], ⟨0, 622188⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 17⟩], ⟨0, 33816⟩⟩, [3, 4, 5], [8]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 52332⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [3, 4, 5, 6, 7, 8], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [4, 15], [5, 16]⟩,
      ⟨⟨![⟨0, 480⟩, ⟨0, 319⟩, ⟨0, 191⟩, ⟨0, 255⟩], ⟨0, 784980⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 20316⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 28368⟩⟩, [9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1776⟩⟩, [9], [13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨35592, 0⟩⟩, [9, 10, 11, 12, 13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨336, 0⟩, ⟨340, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨388836, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨18516, 0⟩⟩, [10], [12]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 37032⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 208⟩, ⟨0, 272⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨0, 240708⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 75⟩, ⟨0, 27⟩, ⟨85, 0⟩], ⟨9180, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 255⟩, ⟨0, 15⟩, ⟨289, 0⟩], ⟨81900, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 1620⟩⟩, [14, 15, 16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [14, 15, 16], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨1140, 0⟩⟩, [17], [18]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [5, 6, 7, 7, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10], [11, 7, 7, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10], [7, 7, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10], [12, 13, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10], [13, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10], [9, 9, 9, 9, 9, 10, 10, 10, 10, 10], [14, 14, 14, 15, 16, 16, 16, 16, 16], [17, 18, 19, 16, 16, 16, 16, 16], [20, 19, 16, 16, 16, 16, 16], [19, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16], [21, 22, 23, 24], [11, 23, 24], [23, 24], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0043 w150MassD5Chunk0043_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨0, by decide⟩],
    14134775254479536951368254117147576091868790079118148876161355587111616512⟩,
  ⟨⟨⟨![4659, 4746, 5082, 6342, 7971], 8⟩, [⟨![621, 621, 621, 786, 951], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![600, 600, 600, 828, 972], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 37260⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 4⟩, ⟨30, 0⟩], ⟨23580, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨11790, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨4, by decide⟩],
    14134775254479536951368254117147576091868790069214628580307043063152246784⟩]

theorem w150D5Packet0063_fast : w150D5Packet0063.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0063_checked : w150D5Packet0063.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0063_fast

theorem w150D5Packet0063_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0063) 96745881600000000 4188892320 = true := by decide +kernel

def w150D5Packet0064 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6256, 6349, 6721, 9180, 11094], 11⟩, [⟨![562, 562, 562, 900, 1014], 1⟩, ⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![600, 600, 600, 828, 972], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 7, 2, 3, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 4, 6], ![0, 7, 8, 9, 10], ![0, 7, 9, 5, 6], ![0, 7, 9, 10, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨47, 0⟩, ⟨26, 0⟩, ⟨30, 0⟩], ⟨77580, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨0, 50580⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨57, 0⟩], ⟨111996, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩], ⟨38790, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨49, 0⟩], ⟨98052, 0⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨1003, 0⟩, ⟨987, 0⟩, ⟨1029, 0⟩], ⟨2059092, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨825, 0⟩, ⟨825, 0⟩, ⟨863, 0⟩], ⟨1687140, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨943, 0⟩, ⟨927, 0⟩, ⟨969, 0⟩], ⟨1903932, 0⟩⟩, [4, 5], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 646⟩, ⟨331, 0⟩, ⟨315, 0⟩, ⟨357, 0⟩], ⟨321300, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4], [5, 6, 7, 7], [6, 7, 7], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨13, by decide⟩],
    14134775254479536951368254117147576091868790079118148894590085262311686144⟩,
  ⟨⟨⟨![5241, 6495, 6855, 9354, 11655], 11⟩, [⟨![456, 615, 615, 900, 1014], 1⟩, ⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 7, 1, 5, 6], ![0, 8, 5, 3, 4], ![0, 8, 5, 4, 6], ![0, 8, 7, 5, 6], ![0, 8, 7, 4, 6], ![0, 8, 7, 9, 4], ![0, 8, 7, 10, 9]], [
      ⟨⟨![⟨646, 0⟩, ⟨285, 0⟩, ⟨931, 0⟩, ⟨64, 0⟩], ⟨1100016, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨25170, 0⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨15, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩], ⟨68364, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨304, 0⟩, ⟨304, 0⟩, ⟨32, 0⟩], ⟨550008, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨15, 0⟩], ⟨54198, 0⟩⟩, [3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨68364, 0⟩⟩, [4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩], ⟨54198, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨304, 0⟩, ⟨304, 0⟩, ⟨240, 0⟩], ⟨737208, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨331, 0⟩, ⟨323, 0⟩, ⟨323, 0⟩, ⟨255, 0⟩], ⟨777726, 0⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩], ⟨45534, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4, 4], [3, 1, 5, 5, 5], [1, 5, 5, 5], [6, 6, 6], [7, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨23, by decide⟩],
    14134775254479536951368254117147488979585464608505571491911330276239736832⟩,
  ⟨⟨⟨![2580, 2670, 2850, 4410, 5490], 5⟩, [⟨![528, 528, 528, 900, 1116], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨24, by decide⟩],
    14134775254479536951368254117147488979585465242330871624454760699791409152⟩]

theorem w150D5Packet0064_fast : w150D5Packet0064.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0064_checked : w150D5Packet0064.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0064_fast

theorem w150D5Packet0064_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0064) 96745881600000000 8528107680 = true := by decide +kernel


end Goldbach.DS7.Finite
