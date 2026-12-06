import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part082
import Goldbach.DoubleSieve7Data150MassD6Part083
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0298 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5622, 5822, 6122, 6722, 8016, 10896], 12⟩, [⟨![456, 456, 456, 648, 672, 912], 1⟩, ⟨![507, 507, 507, 507, 672, 900], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 552, 552, 672, 912], 1⟩, ⟨![504, 504, 504, 504, 672, 912], 1⟩, ⟨![456, 520, 520, 520, 672, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 6, 3, 4], ![0, 9, 1, 6, 7, 4], ![0, 9, 10, 11, 6, 3], ![0, 9, 10, 1, 2, 3], ![0, 9, 10, 1, 6, 3]], [
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43872, 0⟩⟩, [0, 4], [1, 2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 32448⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43872, 0⟩⟩, [1, 5], [2, 3, 6]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43872, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 32448⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34272, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11424, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [0, 0, 4, 4, 4], [2, 4, 4, 4], [4, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨2, by decide⟩],
    161390602950985728260060282036149901347625978131588739833611847110823633127383798258326465741663204260505962037448278016⟩]

theorem w150D6Packet0298_fast : w150D6Packet0298.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0298_checked : w150D6Packet0298.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0298_fast

theorem w150D6Packet0298_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0298) 32651735040000000000000 216129254400 = true := by decide +kernel

def w150D6Packet0299 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4572, 4596, 5112, 6072, 6624, 9024], 10⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10500⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 32220⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨13680, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901347625978131588739833598564371232696449219973988170119369047580670281276312172625920⟩,
  ⟨⟨⟨![2748, 2760, 2778, 3930, 3972, 5412], 6⟩, [⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901347625978131588739833495720336400121071585288414260284962486159678679178670224965632⟩,
  ⟨⟨⟨![2742, 2760, 2772, 3942, 3972, 5412], 6⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901347625978131588739830204711221757708987275350049145583952520687947412018943527747584⟩]

theorem w150D6Packet0299_fast : w150D6Packet0299.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0299_checked : w150D6Packet0299.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0299_fast

theorem w150D6Packet0299_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0299) 32651735040000000000000 2295475200 = true := by decide +kernel

def w150D6Packet0300 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2746, 2752, 2764, 3954, 3972, 5412], 6⟩, [⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347625978131588739777548565387479115638316336207310367793073140247137463316372258816⟩]

theorem w150D6Packet0300_fast : w150D6Packet0300.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0300_checked : w150D6Packet0300.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0300_fast

theorem w150D6Packet0300_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0300) 32651735040000000000000 9331200 = true := by decide +kernel


end Goldbach.DS7.Finite
