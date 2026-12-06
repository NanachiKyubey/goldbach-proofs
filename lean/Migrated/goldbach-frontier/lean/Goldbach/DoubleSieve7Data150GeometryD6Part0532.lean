import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part155
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0532 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4576, 4592, 5094, 6616, 6776, 8346], 10⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 4], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 44916⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 79392⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨5, by decide⟩],
    161390602950985728260058146049066237406966814691614665313725604570956011612711418024554662485756044466552901441702330368⟩,
  ⟨⟨⟨![2744, 2752, 2760, 3968, 4064, 5312], 6⟩, [⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨6, by decide⟩],
    161390602950985728260058146049066237406966814691614665313725604570956011612711592249125876969142020860898340194985443328⟩]

theorem w150D6Packet0532_fast : w150D6Packet0532.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0532_checked : w150D6Packet0532.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0532_fast

theorem w150D6Packet0532_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0532) 32651735040000000000000 910540800 = true := by decide +kernel

def w150D6Packet0533 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7904, 8288, 9056, 10764, 10784, 10804], 16⟩, [⟨![528, 528, 528, 672, 672, 672], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![1576, 1576, 1576, 2016, 2028, 2028], 3⟩, ⟨![1580, 1580, 1580, 2016, 2016, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 5, 6], ![0, 1, 3, 4, 7, 6], ![0, 1, 3, 8, 7, 6], ![0, 9, 1, 2, 4, 5], ![0, 9, 1, 4, 5, 6], ![0, 9, 1, 4, 7, 6], ![0, 9, 10, 4, 5, 6], ![0, 9, 10, 4, 7, 6], ![0, 9, 10, 11, 5, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34272⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 44976⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨0, 4⟩, ⟨94, 0⟩], ⟨134928, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨134928, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 48⟩, ⟨0, 96⟩, ⟨0, 45⟩], ⟨0, 169200⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 32⟩, ⟨0, 15⟩], ⟨0, 56400⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨94, 0⟩], ⟨169200, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 48⟩, ⟨0, 48⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 169200⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [4, 4, 5, 5, 5], [6, 5, 5, 5], [5, 5, 5], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨4, by decide⟩],
    161390602950985728260057078055564191296202156949584616734304754829811477721490453324836834946271368074901222910588878848⟩]

theorem w150D6Packet0533_fast : w150D6Packet0533.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0533_checked : w150D6Packet0533.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0533_fast

theorem w150D6Packet0533_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0533) 32651735040000000000000 1770240000 = true := by decide +kernel

def w150D6Packet0534 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6432, 7158, 8514, 9416, 9432, 9448], 14⟩, [⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 560, 560, 672, 676, 676], 1⟩, ⟨![456, 562, 562, 672, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 4, 7, 8], ![0, 1, 3, 4, 5, 8], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 4, 7, 8], ![0, 12, 1, 4, 5, 8], ![0, 12, 13, 1, 2, 5], ![0, 12, 13, 1, 5, 8], ![0, 12, 13, 11, 2, 5], ![0, 12, 10, 2, 4, 5], ![0, 12, 10, 11, 2, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 54360⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10044, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 31⟩, ⟨0, 29⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 114840⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 31⟩, ⟨0, 29⟩, ⟨4, 0⟩, ⟨0, 94⟩], ⟨0, 114840⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨0, 71292⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7656⟩⟩, [5, 7, 8, 9, 13], [6, 10, 11, 12, 14]⟩,
      ⟨⟨![⟨100, 0⟩, ⟨52, 0⟩, ⟨50, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨205944, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 26⟩, ⟨0, 25⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 120108⟩⟩, [7, 8, 9], [13, 14]⟩,
      ⟨⟨![⟨0, 147⟩, ⟨0, 99⟩, ⟨0, 97⟩, ⟨0, 98⟩, ⟨0, 196⟩], ⟨0, 375144⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨21432, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 89976⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨24, 0⟩, ⟨25, 0⟩, ⟨0, 1⟩, ⟨49, 0⟩], ⟨71292, 0⟩⟩, [10, 11, 12], [13, 14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 5, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 6, 6, 6, 8, 8], [9, 6, 6, 6, 8, 8], [6, 6, 6, 8, 8], [10, 11, 12, 12], [11, 12, 12], [12, 12], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0927 w150MassD6Chunk0927_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨7, by decide⟩],
    161390602950985728260057078055564191296202156949584401054731417624693120385369757167791445849115987750321374081706885120⟩]

theorem w150D6Packet0534_fast : w150D6Packet0534.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0534_checked : w150D6Packet0534.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0534_fast

theorem w150D6Packet0534_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0534) 32651735040000000000000 335232000 = true := by decide +kernel


end Goldbach.DS7.Finite
