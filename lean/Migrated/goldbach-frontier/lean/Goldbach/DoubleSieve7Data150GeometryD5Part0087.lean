import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part010
import Goldbach.DoubleSieve7Data150MassD5Part011
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0087 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5668, 5962, 6550, 11556, 13464], 12⟩, [⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 648, 912, 1128], 1⟩, ⟨![456, 552, 552, 912, 1128], 1⟩, ⟨![520, 520, 520, 912, 1128], 1⟩, ⟨![486, 486, 486, 1014, 1128], 1⟩, ⟨![456, 501, 501, 1014, 1128], 1⟩, ⟨![456, 456, 546, 1014, 1128], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![490, 490, 490, 1014, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨0, 3192⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 34⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨0, 9576⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨44052, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩], ⟨42024, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨13332, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩], ⟨42024, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨11, by decide⟩],
    14134775254479536951368236579127797452607480937796596345098397208335613952⟩,
  ⟨⟨⟨![5612, 5822, 6242, 11556, 13968], 12⟩, [⟨![456, 456, 648, 912, 1128], 1⟩, ⟨![456, 456, 576, 912, 1200], 1⟩, ⟨![456, 516, 516, 912, 1200], 1⟩, ⟨![496, 496, 496, 912, 1200], 1⟩, ⟨![462, 462, 462, 1014, 1200], 1⟩, ⟨![456, 465, 465, 1014, 1200], 1⟩, ⟨![456, 456, 474, 1014, 1200], 1⟩, ⟨![456, 456, 546, 1014, 1128], 1⟩, ⟨![456, 501, 501, 1014, 1128], 1⟩, ⟨![486, 486, 486, 1014, 1128], 1⟩, ⟨![456, 552, 552, 912, 1128], 1⟩, ⟨![520, 520, 520, 912, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 6840⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 34⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨0, 20520⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨29, 0⟩], ⟨52968, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨11, 0⟩, ⟨5, 0⟩, ⟨8, 0⟩], ⟨19200, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 32448⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨8, 0⟩], ⟨19200, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 32448⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨7, by decide⟩],
    14134775254479536951368236579127775674535997997734934689123521575170080768⟩]

theorem w150D5Packet0087_fast : w150D5Packet0087.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0087_checked : w150D5Packet0087.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0087_fast

theorem w150D5Packet0087_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0087) 96745881600000000 5665572864 = true := by decide +kernel

def w150D5Packet0088 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3694, 3763, 3901, 7704, 9738], 8⟩, [⟨![456, 456, 456, 912, 1320], 1⟩, ⟨![456, 456, 456, 1014, 1218], 1⟩, ⟨![456, 456, 474, 1014, 1200], 1⟩, ⟨![456, 465, 465, 1014, 1200], 1⟩, ⟨![462, 462, 462, 1014, 1200], 1⟩, ⟨![456, 456, 576, 912, 1200], 1⟩, ⟨![456, 516, 516, 912, 1200], 1⟩, ⟨![496, 496, 496, 912, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 3⟩], ⟨20520, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨20520, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨6840, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨11, by decide⟩],
    14134775254479536951368236579127764785500256527704103861136083758587314176⟩,
  ⟨⟨⟨![2450, 2552, 2603, 5172, 5223], 5⟩, [⟨![524, 524, 524, 1014, 1014], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨12, by decide⟩],
    14134775254479536951368233656124566346944610410550178353619339444182056960⟩,
  ⟨⟨⟨![2382, 2484, 2637, 5172, 5325], 5⟩, [⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨13, by decide⟩],
    14134775254479536951368233656124566346944610410550253911483060960458964992⟩,
  ⟨⟨⟨![2331, 2433, 2790, 5172, 5274], 5⟩, [⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨14, by decide⟩],
    14134775254479536951368233656124566346944610410550235022017147074064154624⟩,
  ⟨⟨⟨![2331, 2484, 2586, 5172, 5427], 5⟩, [⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨15, by decide⟩],
    14134775254479536951368233656124566346944610410550254206629840239904948224⟩,
  ⟨⟨⟨![2365, 2416, 2518, 5172, 5529], 5⟩, [⟨![490, 490, 490, 1014, 1116], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨16, by decide⟩],
    14134775254479536951368233656124566346944610410550254225058569915105017856⟩]

theorem w150D5Packet0088_fast : w150D5Packet0088.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0088_checked : w150D5Packet0088.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0088_fast

theorem w150D5Packet0088_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0088) 96745881600000000 3859830144 = true := by decide +kernel


end Goldbach.DS7.Finite
