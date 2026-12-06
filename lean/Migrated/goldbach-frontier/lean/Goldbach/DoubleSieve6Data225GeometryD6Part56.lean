import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part25

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk276 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5654, 6888, 7046, 7356, 7508, 8748], 12⟩, [⟨![464, 566, 566, 640, 640, 724], 1⟩, ⟨![464, 600, 600, 600, 600, 736], 1⟩, ⟨![504, 600, 600, 600, 600, 696], 1⟩, ⟨![487, 566, 617, 617, 617, 696], 1⟩, ⟨![464, 566, 594, 594, 640, 742], 1⟩, ⟨![464, 566, 594, 640, 640, 696], 1⟩, ⟨![464, 580, 580, 580, 640, 756], 1⟩, ⟨![464, 580, 580, 640, 640, 696], 1⟩, ⟨![464, 566, 617, 617, 617, 719], 1⟩, ⟨![464, 566, 566, 617, 617, 770], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 2, 6, 4], ![0, 9, 1, 8, 3, 4], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 2, 6, 4], ![0, 9, 10, 11, 6, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨22200, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 20⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 30088⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 66600⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 66600⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 23664⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 10296⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 33960⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨21, by decide⟩],
    95049197057519463176873084685741866922442783765179570608100390758525325416876937972809728⟩]

theorem geometryD6Chunk276_checked :
    geometryD6Chunk276.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk277 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5694, 6874, 7086, 7216, 7428, 8902], 12⟩, [⟨![464, 566, 600, 600, 600, 770], 1⟩, ⟨![464, 566, 566, 617, 617, 770], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![504, 600, 600, 600, 600, 696], 1⟩, ⟨![487, 566, 617, 617, 617, 696], 1⟩, ⟨![464, 566, 594, 594, 640, 742], 1⟩, ⟨![464, 580, 580, 580, 640, 756], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 600, 600, 600, 600, 736], 1⟩, ⟨![464, 566, 617, 617, 617, 719], 1⟩, ⟨![504, 566, 600, 600, 600, 730], 1⟩, ⟨![464, 566, 580, 580, 640, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 11, 7, 6, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 9⟩], ⟨0, 41400⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 9⟩], ⟨0, 75360⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨60, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨9, 0⟩], ⟨51696, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 20⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨0, 3⟩], ⟨0, 17232⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨9, 0⟩], ⟨17736, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩, ⟨3, 0⟩], ⟨25120, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨31, by decide⟩],
    95049197057519463176873084685741866922442783809781061005159101740396305503370667578359808⟩]

theorem geometryD6Chunk277_checked :
    geometryD6Chunk277.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk278 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5745, 6874, 6956, 7086, 7326, 9213], 12⟩, [⟨![464, 566, 566, 566, 566, 872], 1⟩, ⟨![464, 566, 600, 600, 600, 770], 1⟩, ⟨![504, 566, 600, 600, 600, 730], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![504, 600, 600, 600, 600, 696], 1⟩, ⟨![464, 580, 580, 580, 640, 756], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 566, 580, 580, 640, 770], 1⟩, ⟨![464, 566, 566, 617, 617, 770], 1⟩, ⟨![464, 600, 600, 600, 600, 736], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![464, 566, 566, 566, 640, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5], ![0, 10, 11, 7, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨0, 16980⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 60⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 33960⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨60, 0⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨10296, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 10296⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨60, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨10296, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 33960⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk197 massD6Chunk197_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk198 massD6Chunk198_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk198 massD6Chunk198_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk198 massD6Chunk198_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk198 massD6Chunk198_checked ⟨3, by decide⟩],
    95049197057519463176873084685741866922442783809955285576373585126372699848809420861472768⟩]

theorem geometryD6Chunk278_checked :
    geometryD6Chunk278.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
