import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part158
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0561 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6418, 6446, 9274, 9302, 9428, 9532], 14⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 670, 670, 672, 676], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 6, 8, 7], ![0, 1, 2, 3, 9, 7], ![0, 1, 2, 10, 8, 7], ![0, 1, 2, 10, 9, 7], ![0, 11, 2, 3, 4, 5], ![0, 12, 2, 3, 9, 7], ![0, 12, 2, 10, 8, 7], ![0, 12, 2, 10, 9, 7], ![0, 12, 13, 3, 9, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1], [2, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 684⟩⟩, [1, 2, 4], [3, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [5, 9], [6, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 4⟩], ⟨0, 456⟩⟩, [7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [8, 9, 10], [11]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [1, 4, 5, 5, 5, 2, 3, 3, 3, 3], [4, 5, 5, 5, 2, 3, 3, 3, 3], [5, 5, 5, 2, 3, 3, 3, 3], [4, 4, 2, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [7, 7, 7, 7], [8, 8, 9], [6, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨62, by decide⟩],
    161390602950985656588226396359347413912616091872701087928504465431679878864363592814088828382091611361425173540914593792⟩]

theorem w150D6Packet0561_fast : w150D6Packet0561.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0561_checked : w150D6Packet0561.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0561_fast

theorem w150D6Packet0561_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0561) 32651735040000000000000 94579200 = true := by decide +kernel

def w150D6Packet0562 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2744, 2776, 3968, 3976, 4064, 4072], 6⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨63, by decide⟩],
    161390602950985656588226396359331499569050978700152115696563767164796661344490201534927838416518179471095907565017497600⟩,
  ⟨⟨⟨![2744, 2760, 3968, 3984, 4064, 4080], 6⟩, [⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨64, by decide⟩],
    161390602950985656588226396359331499569050978700152115696563767164796664267493476196733674823849159277434278743291985920⟩,
  ⟨⟨⟨![4570, 4582, 6612, 6684, 6770, 6782], 10⟩, [⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2256⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2256⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨69, by decide⟩],
    161390602950985656588226396359331499569050978700152115696563767164796664266779852350380695041776341321238206362188513280⟩]

theorem w150D6Packet0562_fast : w150D6Packet0562.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0562_checked : w150D6Packet0562.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0562_fast

theorem w150D6Packet0562_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0562) 32651735040000000000000 44121600 = true := by decide +kernel

def w150D6Packet0563 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2744, 2752, 3968, 3976, 4064, 4096], 6⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨70, by decide⟩],
    161390602950985656588226396359331499569050978700152115696563767164796664267538077687130733534831030257520772472897536000⟩,
  ⟨⟨⟨![4572, 4596, 6624, 6724, 6736, 6748], 10⟩, [⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 8, 1, 3, 4, 5], ![0, 8, 1, 3, 6, 5], ![0, 8, 9, 1, 6, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8112⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7200, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨76, by decide⟩],
    161390602950985656588225328365829453458049178759364050288902110834014286207787387813725342529479650368964008128167280640⟩]

theorem w150D6Packet0563_fast : w150D6Packet0563.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0563_checked : w150D6Packet0563.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0563_fast

theorem w150D6Packet0563_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0563) 32651735040000000000000 20505600 = true := by decide +kernel


end Goldbach.DS7.Finite
