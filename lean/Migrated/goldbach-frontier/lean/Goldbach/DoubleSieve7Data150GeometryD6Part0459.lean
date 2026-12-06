import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part131
import Goldbach.DoubleSieve7Data150MassD6Part132
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0459 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5112, 5193, 5289, 5481, 8838, 9687], 11⟩, [⟨![456, 456, 456, 456, 876, 900], 1⟩, ⟨![456, 456, 456, 456, 888, 888], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 507, 507, 786, 888], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 456, 456, 546, 786, 900], 1⟩, ⟨![456, 456, 501, 501, 786, 900], 1⟩, ⟨![957, 957, 957, 957, 1572, 1800], 2⟩, ⟨![456, 486, 486, 486, 786, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 2, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨6, by decide⟩],
    161390602950985728260060282036094201145266653127046348805933139865381278456136243778270749713827574962864661344139870208⟩,
  ⟨⟨⟨![5556, 5612, 5696, 5864, 9600, 10872], 12⟩, [⟨![456, 456, 456, 456, 876, 900], 1⟩, ⟨![456, 456, 456, 456, 864, 912], 1⟩, ⟨![456, 456, 456, 534, 786, 912], 1⟩, ⟨![456, 456, 495, 495, 786, 912], 1⟩, ⟨![951, 951, 951, 951, 1572, 1824], 2⟩, ⟨![456, 482, 482, 482, 786, 912], 1⟩, ⟨![456, 456, 456, 546, 786, 900], 1⟩, ⟨![456, 456, 501, 501, 786, 900], 1⟩, ⟨![957, 957, 957, 957, 1572, 1800], 2⟩, ⟨![456, 486, 486, 486, 786, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨1, by decide⟩],
    161390602950985728260060282036094201145148082027667337021819403176732382038494495313973133776251170396840558299388575744⟩]

theorem w150D6Packet0459_fast : w150D6Packet0459.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0459_checked : w150D6Packet0459.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0459_fast

theorem w150D6Packet0459_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0459) 32651735040000000000000 566910932400 = true := by decide +kernel

def w150D6Packet0460 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3231, 3257, 3296, 3374, 5580, 6462], 7⟩, [⟨![456, 456, 456, 456, 786, 990], 1⟩, ⟨![456, 456, 456, 456, 864, 912], 1⟩, ⟨![456, 456, 456, 534, 786, 912], 1⟩, ⟨![456, 456, 495, 495, 786, 912], 1⟩, ⟨![951, 951, 951, 951, 1572, 1824], 2⟩, ⟨![456, 482, 482, 482, 786, 912], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨2, by decide⟩],
    161390602950985728260060282036094201145088796477977831129762534832407933829673621081824325807462968113828506777012928512⟩,
  ⟨⟨⟨![6024, 6312, 6888, 7956, 7992, 8028], 12⟩, [⟨![540, 540, 540, 660, 660, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![528, 528, 528, 672, 672, 672], 1⟩, ⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 29700⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9900⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 24⟩, ⟨0, 9⟩], ⟨0, 39600⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 22⟩], ⟨0, 39600⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 13200⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 22⟩], ⟨0, 39600⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨12, by decide⟩],
    161390602950985728260058146049113980439322149600567740247153346225030256582660444813937863251266657131177860885676818432⟩]

theorem w150D6Packet0460_fast : w150D6Packet0460.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0460_checked : w150D6Packet0460.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0460_fast

theorem w150D6Packet0460_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0460) 32651735040000000000000 81194999400 = true := by decide +kernel


end Goldbach.DS7.Finite
