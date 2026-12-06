import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part113
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0379 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6472, 6588, 6676, 6852, 9440, 14372], 14⟩, [⟨![456, 456, 456, 456, 672, 1104], 1⟩, ⟨![456, 456, 456, 456, 676, 1100], 1⟩, ⟨![456, 456, 456, 542, 676, 1014], 1⟩, ⟨![456, 456, 499, 499, 676, 1014], 1⟩, ⟨![955, 955, 955, 955, 1352, 2028], 2⟩, ⟨![1368, 1454, 1454, 1454, 2028, 3042], 3⟩, ⟨![456, 456, 456, 546, 672, 1014], 1⟩, ⟨![456, 456, 501, 501, 672, 1014], 1⟩, ⟨![957, 957, 957, 957, 1344, 2028], 2⟩, ⟨![456, 486, 486, 486, 672, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩], ⟨0, 25248⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 25248⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 25248⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 28896⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072660406823461956536531645148060570531620501456656187064093959738628179082617850691584⟩,
  ⟨⟨⟨![3750, 4175, 4277, 4396, 6033, 6169], 8⟩, [⟨![456, 558, 558, 558, 735, 735], 1⟩, ⟨![456, 524, 524, 524, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1014, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1572, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨9, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130936875394875658393844810676387629767032050568505147126710272⟩]

theorem w150D6Packet0379_fast : w150D6Packet0379.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0379_checked : w150D6Packet0379.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0379_fast

theorem w150D6Packet0379_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0379) 32651735040000000000000 666558944400 = true := by decide +kernel

def w150D6Packet0380 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2889, 3042, 3144, 3195, 4648, 4682], 6⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 524, 524, 524, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨10, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130961983801817205116900153834080460432696459985779403637391360⟩,
  ⟨⟨⟨![3801, 4107, 4209, 4481, 5982, 6220], 8⟩, [⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 228⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3372, 0⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0676 w150MassD6Chunk0676_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0676 w150MassD6Chunk0676_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130936875394878581397119472482224037098011856906876325401198592⟩,
  ⟨⟨⟨![2940, 3025, 3127, 3229, 4597, 4682], 6⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0676 w150MassD6Chunk0676_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130961983801820128120174815639916867763676266324150581911879680⟩]

theorem w150D6Packet0380_fast : w150D6Packet0380.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0380_checked : w150D6Packet0380.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0380_fast

theorem w150D6Packet0380_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0380) 32651735040000000000000 736053868800 = true := by decide +kernel


end Goldbach.DS7.Finite
