import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part153
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0524Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12628, 13404, 14956, 17308, 17606, 17698], 26⟩, [⟨![1588, 1588, 1588, 1980, 2028, 2028], 3⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 558, 558, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 660, 684, 684], 1⟩, ⟨![524, 524, 524, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 672, 676, 680], 1⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![1576, 1576, 1576, 2016, 2028, 2028], 3⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 6, 7], ![0, 1, 3, 4, 5, 7], ![0, 1, 3, 8, 6, 7], ![0, 9, 1, 2, 4, 5], ![0, 9, 1, 4, 6, 7], ![0, 9, 1, 4, 5, 7], ![0, 9, 10, 1, 6, 7], ![0, 9, 10, 11, 12, 13], ![0, 9, 10, 11, 14, 13], ![0, 9, 10, 11, 1, 7], ![0, 9, 10, 11, 14, 7], ![0, 9, 10, 15, 6, 7], ![0, 9, 10, 15, 14, 13], ![0, 9, 10, 15, 14, 7], ![0, 9, 16, 4, 6, 7], ![0, 9, 16, 4, 5, 7], ![0, 9, 16, 15, 6, 7], ![0, 9, 16, 15, 14, 13], ![0, 9, 16, 15, 14, 7], ![0, 9, 16, 14, 5, 7], ![0, 9, 11, 1, 2, 5], ![0, 9, 11, 1, 5, 7], ![0, 9, 11, 14, 5, 7], ![0, 17, 18, 9, 10, 15], ![0, 17, 18, 9, 16, 15], ![0, 17, 18, 19, 10, 15], ![0, 17, 9, 10, 12, 13], ![0, 17, 9, 10, 15, 13], ![0, 17, 9, 16, 15, 13], ![0, 20, 9, 1, 2, 4], ![0, 20, 9, 1, 4, 6], ![0, 20, 9, 10, 1, 6], ![0, 20, 9, 10, 15, 6], ![0, 20, 9, 16, 4, 6], ![0, 20, 9, 16, 15, 6], ![0, 20, 1, 2, 3, 4], ![0, 20, 1, 3, 4, 6], ![0, 20, 1, 3, 8, 6], ![0, 20, 18, 9, 10, 15], ![0, 20, 18, 9, 16, 15], ![0, 20, 18, 19, 10, 15], ![0, 20, 21, 10, 1, 6], ![0, 20, 21, 10, 15, 6], ![0, 20, 21, 1, 8, 6], ![0, 20, 21, 19, 10, 15]], [
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 36], [1, 2, 3, 37, 38]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨0, 55428⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨58, 0⟩, ⟨9, 0⟩], ⟨49128, 0⟩⟩, [0, 1, 2, 3], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨132084, 0⟩⟩, [0, 1, 2, 3], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]⟩,
      ⟨⟨![⟨0, 1739⟩, ⟨0, 2401⟩, ⟨0, 2205⟩, ⟨0, 1935⟩, ⟨564, 0⟩], ⟨0, 4254456⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2401, 0⟩, ⟨2205, 0⟩, ⟨0, 564⟩, ⟨0, 564⟩], ⟨2605116, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 677⟩, ⟨0, 785⟩, ⟨0, 833⟩, ⟨204, 0⟩, ⟨0, 408⟩], ⟨0, 1355988⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 629⟩, ⟨0, 827⟩, ⟨0, 839⟩, ⟨204, 0⟩, ⟨204, 0⟩], ⟨0, 942276⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨12, 0⟩, ⟨0, 24⟩], ⟨0, 79764⟩⟩, [4, 5, 6, 7], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨6, 0⟩, ⟨12, 0⟩], ⟨0, 59388⟩⟩, [4, 5, 6, 7], [10, 11, 21, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨7404, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 30, 31, 32, 33, 34, 35, 42, 43], [24, 25, 26, 27, 28, 29, 39, 40, 41, 45]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80988, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]⟩,
      ⟨⟨![⟨0, 629⟩, ⟨0, 845⟩, ⟨0, 821⟩, ⟨0, 102⟩, ⟨204, 0⟩], ⟨0, 1144236⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 617⟩, ⟨0, 839⟩, ⟨0, 839⟩, ⟨204, 0⟩, ⟨204, 0⟩], ⟨0, 942276⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [7, 8, 9, 10, 11, 12, 13, 14, 27, 28], [15, 16, 17, 18, 19, 20, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19], [20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 50⟩, ⟨0, 50⟩, ⟨0, 68⟩, ⟨0, 102⟩], ⟨0, 194820⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [8, 9, 13, 18], [10, 11, 14, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [8, 9, 27], [12, 13, 14, 28]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨23, 0⟩, ⟨0, 90⟩], ⟨0, 117120⟩⟩, [10, 21, 22], [11, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 3396⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 207⟩, ⟨0, 279⟩, ⟨0, 279⟩, ⟨68, 0⟩, ⟨0, 0⟩], ⟨0, 360060⟩⟩, [12, 17], [13, 18]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨0, 66180⟩⟩, [12, 15, 16, 17], [14, 19, 20]⟩,
      ⟨⟨![⟨0, 629⟩, ⟨0, 841⟩, ⟨0, 825⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1214820⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 629⟩, ⟨0, 829⟩, ⟨0, 837⟩, ⟨204, 0⟩, ⟨0, 0⟩], ⟨0, 1080180⟩⟩, [15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩], ⟨3396, 0⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 49⟩, ⟨23, 0⟩, ⟨0, 90⟩], ⟨0, 117120⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 183600⟩⟩, [24, 39], [25, 40]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨114648, 0⟩⟩, [24, 25, 39, 40], [26, 41]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 114648⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 18852⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨0, 68⟩], ⟨3468, 0⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨111, 0⟩, ⟨127, 0⟩, ⟨119, 0⟩, ⟨136, 0⟩, ⟨136, 0⟩], ⟨370668, 0⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩], ⟨204, 0⟩⟩, [30, 31, 32, 42], [33, 34, 35, 43]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4260⟩⟩, [30, 31, 32, 33, 34, 35, 42, 43], [36, 37, 38, 44]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80988, 0⟩⟩, [30, 31, 32, 33, 34, 35], [42, 43, 44, 45]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 408⟩], ⟨0, 356796⟩⟩, [32, 33], [34, 35]⟩,
      ⟨⟨![⟨145, 0⟩, ⟨161, 0⟩, ⟨153, 0⟩, ⟨204, 0⟩, ⟨0, 0⟩], ⟨377604, 0⟩⟩, [34], [35]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨10092, 0⟩⟩, [36, 37, 38, 44], [39, 40, 41, 45]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨132084, 0⟩⟩, [36, 37, 38], [42, 43, 44, 45]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 68136⟩⟩, [37], [38]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 18852⟩⟩, [39, 40, 41], [42, 43, 44, 45]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 13, 9, 9, 8, 8, 8, 14, 14, 14, 14, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [16, 17, 17, 18, 18, 18, 14, 14, 14, 14, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [17, 17, 18, 18, 18, 14, 14, 14, 14, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [19, 20, 20, 20, 14, 14, 14, 14, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [20, 20, 20, 14, 14, 14, 14, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [21, 22, 14, 14, 14, 14, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [17, 14, 14, 14, 14, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [14, 14, 14, 14, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [23, 24, 24, 24, 22, 25, 25, 25, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [24, 24, 24, 22, 25, 25, 25, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [21, 22, 15, 25, 25, 25, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [17, 15, 25, 25, 25, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [15, 25, 25, 25, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [25, 25, 25, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [26, 19, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [19, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [27, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [18, 14, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [14, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [31, 32, 32, 33, 33, 34, 34, 34, 10, 10, 10, 35, 35, 35, 35], [32, 32, 33, 33, 34, 34, 34, 10, 10, 10, 35, 35, 35, 35], [33, 36, 36, 34, 34, 34, 10, 10, 10, 35, 35, 35, 35], [36, 36, 34, 34, 34, 10, 10, 10, 35, 35, 35, 35], [37, 34, 34, 34, 10, 10, 10, 35, 35, 35, 35], [34, 34, 34, 10, 10, 10, 35, 35, 35, 35], [0, 0, 38, 38, 38, 39, 39, 39, 39], [40, 38, 38, 38, 39, 39, 39, 39], [38, 38, 38, 39, 39, 39, 39], [27, 28, 41, 41, 41, 41], [28, 41, 41, 41, 41], [41, 41, 41, 41], [33, 34, 10], [34, 10], [38], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0914 w150MassD6Chunk0914_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0915 w150MassD6Chunk0915_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0916 w150MassD6Chunk0916_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨10, by decide⟩],
    161390602950985728260058146049066237407203956890372682141966411160593855780482917861492187458568059027175421144610111488⟩

theorem w150D6Packet0524_misc : w150D6Packet0524Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0524_vertices01 : sliceAll w150D6Packet0524Packet.geometry.vertices (fastVertexTest w150D6Packet0524Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0524_vertices02 : sliceAll w150D6Packet0524Packet.geometry.vertices (fastVertexTest w150D6Packet0524Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0524_vertices03 : sliceAll w150D6Packet0524Packet.geometry.vertices (fastVertexTest w150D6Packet0524Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0524_vertices04 : sliceAll w150D6Packet0524Packet.geometry.vertices (fastVertexTest w150D6Packet0524Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0524_vertices05 : sliceAll w150D6Packet0524Packet.geometry.vertices (fastVertexTest w150D6Packet0524Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0524_vertices06 : sliceAll w150D6Packet0524Packet.geometry.vertices (fastVertexTest w150D6Packet0524Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0524_vertices_all : sliceLedger w150D6Packet0524Packet.geometry.vertices (fastVertexTest w150D6Packet0524Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0524_vertices01, w150D6Packet0524_vertices02, w150D6Packet0524_vertices03, w150D6Packet0524_vertices04, w150D6Packet0524_vertices05, w150D6Packet0524_vertices06] <;> decide

theorem w150D6Packet0524_vertices_all_standard : sliceLedger w150D6Packet0524Packet.geometry.vertices (w150D6Packet0524Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0524_vertices_all

theorem w150D6Packet0524_planes01 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes02 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes03 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes04 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes05 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes06 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes07 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes08 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes09 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes10 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes11 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes12 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes13 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes14 : sliceAll w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0524_planes_all : sliceLedger w150D6Packet0524Packet.geometry.planes (fun G => G.check w150D6Packet0524Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0524_planes01, w150D6Packet0524_planes02, w150D6Packet0524_planes03, w150D6Packet0524_planes04, w150D6Packet0524_planes05, w150D6Packet0524_planes06, w150D6Packet0524_planes07, w150D6Packet0524_planes08, w150D6Packet0524_planes09, w150D6Packet0524_planes10, w150D6Packet0524_planes11, w150D6Packet0524_planes12, w150D6Packet0524_planes13, w150D6Packet0524_planes14] <;> decide

theorem w150D6Packet0524_pairs01 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs02 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs03 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs04 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs05 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs06 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs07 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs08 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs09 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs10 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs11 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs12 : sliceAll (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 44 2 = true := by
  decide +kernel

theorem w150D6Packet0524_pairs_all : sliceLedger (List.range w150D6Packet0524Packet.geometry.faces.length) w150D6Packet0524Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0524_pairs01, w150D6Packet0524_pairs02, w150D6Packet0524_pairs03, w150D6Packet0524_pairs04, w150D6Packet0524_pairs05, w150D6Packet0524_pairs06, w150D6Packet0524_pairs07, w150D6Packet0524_pairs08, w150D6Packet0524_pairs09, w150D6Packet0524_pairs10, w150D6Packet0524_pairs11, w150D6Packet0524_pairs12] <;> decide

theorem w150D6Packet0524_volumes01 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes02 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes03 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes04 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes05 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes06 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes07 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes08 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes09 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes10 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes11 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes12 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes13 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes14 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes15 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes16 : sliceAll (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 1 = true := by
  decide +kernel

theorem w150D6Packet0524_volumes_all : sliceLedger (List.finRange w150D6Packet0524Packet.masses.length) (w150D6Packet0524Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0524_volumes01, w150D6Packet0524_volumes02, w150D6Packet0524_volumes03, w150D6Packet0524_volumes04, w150D6Packet0524_volumes05, w150D6Packet0524_volumes06, w150D6Packet0524_volumes07, w150D6Packet0524_volumes08, w150D6Packet0524_volumes09, w150D6Packet0524_volumes10, w150D6Packet0524_volumes11, w150D6Packet0524_volumes12, w150D6Packet0524_volumes13, w150D6Packet0524_volumes14, w150D6Packet0524_volumes15, w150D6Packet0524_volumes16] <;> decide

def w150D6Packet0524 : List (ChamberPacket 5) := [w150D6Packet0524Packet]

theorem w150D6Packet0524_checked : w150D6Packet0524.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0524_misc w150D6Packet0524_vertices_all_standard w150D6Packet0524_planes_all w150D6Packet0524_pairs_all w150D6Packet0524_volumes_all, rfl⟩

theorem w150D6Packet0524_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0524) 32651735040000000000000 57183436800 = true := by decide +kernel


end Goldbach.DS7.Finite
