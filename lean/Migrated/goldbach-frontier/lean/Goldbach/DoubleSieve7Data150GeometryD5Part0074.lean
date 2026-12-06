import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part009
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0074 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4320, 4500, 5454, 7200, 10926], 9⟩, [⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 5⟩], ⟨0, 11742⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨14, 0⟩, ⟨10, 0⟩], ⟨23484, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩], ⟨17316, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 24⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40800⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨15, by decide⟩],
    14134775254479536951368254117147412756335274952115206943693684861032202240⟩,
  ⟨⟨⟨![4692, 4854, 5757, 8190, 12507], 10⟩, [⟨![456, 456, 558, 786, 1344], 1⟩, ⟨![456, 456, 600, 888, 1200], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![456, 456, 456, 888, 1344], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 7, 3, 4], ![0, 5, 7, 8, 4], ![0, 9, 2, 3, 4], ![0, 9, 7, 3, 4], ![0, 9, 7, 8, 4]], [
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 17⟩, ⟨7, 0⟩], ⟨2400, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 17⟩], ⟨0, 3072⟩⟩, [0], [5, 6, 7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 16464⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 336⟩⟩, [1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 228⟩⟩, [1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1344, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 336⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 1476⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 738⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1], [2, 3, 3, 4, 4, 4], [5, 5, 4, 4, 4], [6, 4, 4, 4], [4, 4, 4], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨1, by decide⟩],
    14134775254479536951368254117147412756335274971922247572259769259401412608⟩,
  ⟨⟨⟨![2331, 2484, 2586, 4032, 6567], 5⟩, [⟨![456, 507, 507, 786, 1344], 1⟩, ⟨![456, 456, 558, 786, 1344], 1⟩, ⟨![456, 456, 456, 888, 1344], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨2, by decide⟩],
    14134775254479536951368254117147412756335274971922248162555016668153643008⟩,
  ⟨⟨⟨![3276, 3843, 4053, 5586, 8442], 7⟩, [⟨![456, 579, 579, 786, 1200], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨5, by decide⟩],
    14134775254479536951368254117147412756335274318289755713851534483057016832⟩]

theorem w150D5Packet0074_fast : w150D5Packet0074.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0074_checked : w150D5Packet0074.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0074_fast

theorem w150D5Packet0074_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0074) 96745881600000000 5721425280 = true := by decide +kernel

def w150D5Packet0075 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3732, 4056, 4956, 6372, 9684], 8⟩, [⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 7⟩], ⟨0, 23760⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨10, 0⟩], ⟨17040, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨9180, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨9, by decide⟩],
    14134775254479536951368254117147412756335274318289906829578984112680599552⟩,
  ⟨⟨⟨![3731, 3830, 4028, 6486, 10725], 8⟩, [⟨![456, 456, 552, 786, 1350], 1⟩, ⟨![456, 456, 558, 786, 1344], 1⟩, ⟨![456, 456, 456, 888, 1344], 1⟩, ⟨![456, 507, 507, 786, 1344], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 456, 456, 882, 1350], 1⟩, ⟨![456, 504, 504, 786, 1350], 1⟩, ⟨![488, 488, 488, 786, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 16⟩], ⟨0, 28800⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29586⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29586⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨13, by decide⟩],
    14134775254479536951368254117147412756335274971922248199439497616318005248⟩,
  ⟨⟨⟨![2343, 2385, 3258, 3972, 6042], 5⟩, [⟨![477, 477, 660, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨14, by decide⟩],
    14134775254479536951368254117147412756335264177085105003743772139054956544⟩,
  ⟨⟨⟨![3706, 3793, 3967, 6462, 10872], 8⟩, [⟨![456, 456, 552, 786, 1350], 1⟩, ⟨![456, 456, 534, 786, 1368], 1⟩, ⟨![456, 456, 456, 864, 1368], 1⟩, ⟨![456, 495, 495, 786, 1368], 1⟩, ⟨![482, 482, 482, 786, 1368], 1⟩, ⟨![456, 456, 456, 882, 1350], 1⟩, ⟨![456, 504, 504, 786, 1350], 1⟩, ⟨![488, 488, 488, 786, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩], ⟨35712, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨33354, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨33354, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨18, by decide⟩],
    14134775254479536951368254117147407311817404236906832785445778708026621952⟩,
  ⟨⟨⟨![2306, 2345, 2423, 4008, 6918], 5⟩, [⟨![456, 456, 456, 786, 1446], 1⟩, ⟨![456, 456, 534, 786, 1368], 1⟩, ⟨![456, 456, 456, 864, 1368], 1⟩, ⟨![456, 495, 495, 786, 1368], 1⟩, ⟨![482, 482, 482, 786, 1368], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨19, by decide⟩],
    14134775254479536951368254117147404589558468869399125078448919253880930304⟩]

theorem w150D5Packet0075_fast : w150D5Packet0075.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0075_checked : w150D5Packet0075.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0075_fast

theorem w150D5Packet0075_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0075) 96745881600000000 1113546528 = true := by decide +kernel


end Goldbach.DS7.Finite
