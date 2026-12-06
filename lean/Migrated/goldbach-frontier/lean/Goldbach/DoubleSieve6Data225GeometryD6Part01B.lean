import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk004 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4818, 5174, 5548, 5604, 5632, 9224], 10⟩, [⟨![487, 487, 566, 566, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![464, 510, 566, 566, 566, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 7, 4, 5], ![0, 9, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 111⟩], ⟨0, 98864⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨74, 0⟩], ⟨0, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 49056⟩⟩, [0, 1, 2, 3], [4]⟩]⟩,
    [[0, 1, 2, 3], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨3, by decide⟩],
    95361243009703930347553902025621441247555469413005598506730259639934998784164361914023936⟩,
  ⟨⟨⟨![4853, 5223, 5520, 5576, 5632, 9196], 10⟩, [⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 47040⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 4724⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨60, 0⟩], ⟨0, 21952⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨30, 0⟩], ⟨0, 10976⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨8, by decide⟩],
    95361243009703930347553902025621441223610226586976085094881087340716140156604432775118848⟩]

theorem geometryD6Chunk004_checked :
    geometryD6Chunk004.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk005 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4895, 5237, 5492, 5604, 5632, 9140], 10⟩, [⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 36064⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 4724⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨22, 0⟩], ⟨7728, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨13, by decide⟩],
    95361243009703930347553901922777406391034848952290511185046680779295148554506790827458560⟩,
  ⟨⟨⟨![6096, 6364, 6624, 6708, 6750, 10658], 12⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 8, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 7, 5], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 2, 7, 5], ![0, 9, 10, 11, 7, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨88, 0⟩], ⟨30912, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨22, 0⟩], ⟨7728, 0⟩⟩, [1, 5, 7], [2, 6, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨24904, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 9448⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨44, 0⟩], ⟨15456, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨23, by decide⟩],
    95361243009703930347547161936110618731086182198518756277378271493189513411386514941673472⟩]

theorem geometryD6Chunk005_checked :
    geometryD6Chunk005.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
