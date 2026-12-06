import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part157
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0545 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3742, 3789, 3883, 5455, 5549, 6382], 8⟩, [⟨![456, 456, 456, 676, 676, 880], 1⟩, ⟨![456, 456, 456, 723, 723, 786], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩, ⟨![456, 456, 456, 676, 770, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨2, by decide⟩],
    161390602950985728260056544058789296724405018425335038149639652542564244122375732406598757327907020049857818109428105216⟩,
  ⟨⟨⟨![3228, 3360, 4632, 4644, 4656, 4680], 7⟩, [⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨4, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750689675029591373306200815794667793883945370396465577269919744⟩,
  ⟨⟨⟨![2784, 2832, 3972, 3984, 4008, 4020], 6⟩, [⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨5, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750702229233062146667728487373514209216777575098347306084204544⟩]

theorem w150D6Packet0545_fast : w150D6Packet0545.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0545_checked : w150D6Packet0545.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0545_fast

theorem w150D6Packet0545_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0545) 32651735040000000000000 275661906000 = true := by decide +kernel

def w150D6Packet0546 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2796, 2820, 3972, 3990, 4002, 4020], 6⟩, [⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨6, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750702229233065069671003149179350616547757381436718484358692864⟩,
  ⟨⟨⟨![2790, 2802, 3972, 4002, 4014, 4020], 6⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨7, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750702229233065068957379302826370834474939425240646103255220224⟩,
  ⟨⟨⟨![2814, 2826, 3972, 3978, 3990, 4020], 6⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨8, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750702229233065069715604639576409327529628361523212213964242944⟩]

theorem w150D6Packet0546_fast : w150D6Packet0546.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0546_checked : w150D6Packet0546.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0546_fast

theorem w150D6Packet0546_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0546) 32651735040000000000000 111974400 = true := by decide +kernel

def w150D6Packet0547 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4580, 4760, 6620, 6640, 6660, 6740], 10⟩, [⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 2, 8, 9], ![0, 6, 7, 2, 8, 4], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6516, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6516⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨13, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840796165838420032172213101413740293272708842203641219259564032⟩]

theorem w150D6Packet0547_fast : w150D6Packet0547.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0547_checked : w150D6Packet0547.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0547_fast

theorem w150D6Packet0547_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0547) 32651735040000000000000 97228800 = true := by decide +kernel


end Goldbach.DS7.Finite
