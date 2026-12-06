import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part136
import Goldbach.DoubleSieve7Data150MassD6Part137
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0482Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13908, 14574, 15906, 18576, 18696, 19140], 28⟩, [⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![524, 524, 524, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![1580, 1580, 1580, 2016, 2016, 2028], 3⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 5, 7], ![0, 1, 8, 9, 5, 7], ![0, 2, 3, 10, 4, 5], ![0, 2, 3, 10, 11, 5], ![0, 2, 10, 4, 6, 7], ![0, 2, 10, 4, 5, 7], ![0, 2, 10, 12, 6, 7], ![0, 2, 10, 12, 13, 7], ![0, 2, 10, 11, 5, 7], ![0, 2, 10, 11, 13, 7], ![0, 14, 8, 2, 3, 5], ![0, 14, 8, 2, 5, 7], ![0, 14, 8, 9, 5, 7], ![0, 14, 2, 3, 11, 5], ![0, 14, 2, 11, 5, 7], ![0, 14, 2, 11, 13, 7], ![0, 14, 15, 9, 5, 7], ![0, 14, 15, 11, 5, 7], ![0, 14, 15, 11, 13, 7], ![0, 14, 15, 16, 11, 13], ![0, 14, 15, 16, 17, 13], ![0, 14, 18, 2, 3, 11], ![0, 14, 18, 2, 11, 13], ![0, 14, 18, 16, 11, 13], ![0, 14, 18, 16, 17, 13], ![0, 14, 18, 19, 2, 13], ![0, 14, 18, 19, 17, 13], ![0, 20, 2, 3, 10, 11], ![0, 20, 2, 10, 12, 13], ![0, 20, 2, 10, 11, 13], ![0, 20, 18, 2, 3, 11], ![0, 20, 18, 2, 11, 13], ![0, 20, 18, 16, 11, 13], ![0, 20, 18, 16, 17, 13], ![0, 20, 18, 19, 2, 13], ![0, 20, 18, 19, 17, 13], ![0, 20, 21, 2, 12, 13], ![0, 20, 21, 19, 2, 13], ![0, 20, 21, 19, 17, 13]], [
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [0, 6, 7, 31], [1, 2, 8, 9, 10, 11, 12, 13, 32, 33]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨21252, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨10092, 0⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨81804, 0⟩⟩, [0, 1, 2, 3, 4, 5], [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [3, 14], [4, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [3, 4, 14, 15], [5, 16]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 6⟩, ⟨76, 0⟩], ⟨108756, 0⟩⟩, [6, 8, 9, 10], [7, 11, 12, 13]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨50, 0⟩], ⟨43752, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨615, 0⟩, ⟨451, 0⟩, ⟨0, 312⟩, ⟨0, 312⟩], ⟨276276, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨117, 0⟩, ⟨650, 0⟩], ⟨568776, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨408, 0⟩, ⟨656, 0⟩, ⟨574, 0⟩, ⟨0, 207⟩, ⟨490, 0⟩], ⟨1062564, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨0, 6⟩, ⟨108, 0⟩], ⟨149124, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨8, 0⟩], ⟨8772, 0⟩⟩, [14, 15, 16], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨149124, 0⟩⟩, [14, 15, 16], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 13476⟩⟩, [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨106, 0⟩, ⟨0, 0⟩, ⟨0, 748⟩, ⟨850, 0⟩], ⟨149124, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩, ⟨50, 0⟩], ⟨8772, 0⟩⟩, [17, 18, 19], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨55, 0⟩], ⟨149124, 0⟩⟩, [17, 18, 19], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨848, 0⟩, ⟨742, 0⟩, ⟨0, 90⟩, ⟨1620, 0⟩], ⟨2236860, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨122808, 0⟩⟩, [20], [21, 22]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨149124, 0⟩⟩, [20], [23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨47, 0⟩, ⟨0, 35⟩], ⟨17544, 0⟩⟩, [20, 21, 22, 23, 24], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨240, 0⟩, ⟨376, 0⟩, ⟨329, 0⟩, ⟨315, 0⟩, ⟨315, 0⟩], ⟨921060, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [23, 27, 36], [24, 28, 37]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨17, 0⟩, ⟨85, 0⟩], ⟨149124, 0⟩⟩, [25, 34], [26, 35]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨8772, 0⟩⟩, [25, 26, 29, 34, 35, 38, 41], [27, 28, 30, 36, 37, 39, 42]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨55, 0⟩], ⟨149124, 0⟩⟩, [25, 26, 34, 35], [29, 30, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩, ⟨47, 0⟩, ⟨0, 35⟩], ⟨17544, 0⟩⟩, [27, 28, 36, 37], [29, 30, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨10092, 0⟩⟩, [31, 32, 33, 40], [34, 35, 36, 37, 38, 39, 41, 42]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨43, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [31, 32, 33], [40, 41, 42]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11220, 0⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 13476⟩⟩, [34, 35, 36, 37, 38, 39], [40, 41, 42]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [5, 11, 11, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 11, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [8, 12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [6, 7, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [7, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [21, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [25, 26, 26, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [26, 26, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [27, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [28, 29, 29, 30, 30, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [29, 29, 30, 30, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [27, 31, 31, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [31, 31, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [29, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [0, 0, 32, 32, 32, 32, 32, 32, 33, 33, 33], [34, 32, 32, 32, 32, 32, 32, 33, 33, 33], [32, 32, 32, 32, 32, 32, 33, 33, 33], [28, 29, 29, 30, 30, 35, 35, 35], [29, 29, 30, 30, 35, 35, 35], [27, 31, 31, 35, 35, 35], [31, 31, 35, 35, 35], [29, 35, 35, 35], [35, 35, 35], [32, 32], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨7, by decide⟩],
    161390602950985728260058146049113980437899296408019598837788505961243499570959463242366472000349802338888624348661284864⟩

theorem w150D6Packet0482_misc : w150D6Packet0482Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0482_vertices01 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0482_vertices02 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0482_vertices03 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0482_vertices04 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0482_vertices05 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0482_vertices06 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0482_vertices_all : sliceLedger w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0482_vertices01, w150D6Packet0482_vertices02, w150D6Packet0482_vertices03, w150D6Packet0482_vertices04, w150D6Packet0482_vertices05, w150D6Packet0482_vertices06] <;> decide

theorem w150D6Packet0482_vertices_all_standard : sliceLedger w150D6Packet0482Packet.geometry.vertices (w150D6Packet0482Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0482_vertices_all

theorem w150D6Packet0482_planes01 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes02 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes03 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes04 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes05 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes06 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes07 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes08 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes09 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes10 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes11 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes12 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0482_planes_all : sliceLedger w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0482_planes01, w150D6Packet0482_planes02, w150D6Packet0482_planes03, w150D6Packet0482_planes04, w150D6Packet0482_planes05, w150D6Packet0482_planes06, w150D6Packet0482_planes07, w150D6Packet0482_planes08, w150D6Packet0482_planes09, w150D6Packet0482_planes10, w150D6Packet0482_planes11, w150D6Packet0482_planes12] <;> decide

theorem w150D6Packet0482_pairs01 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs02 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs03 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs04 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs05 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs06 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs07 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs08 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs09 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs10 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs11 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 40 3 = true := by
  decide +kernel

theorem w150D6Packet0482_pairs_all : sliceLedger (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0482_pairs01, w150D6Packet0482_pairs02, w150D6Packet0482_pairs03, w150D6Packet0482_pairs04, w150D6Packet0482_pairs05, w150D6Packet0482_pairs06, w150D6Packet0482_pairs07, w150D6Packet0482_pairs08, w150D6Packet0482_pairs09, w150D6Packet0482_pairs10, w150D6Packet0482_pairs11] <;> decide

theorem w150D6Packet0482_volumes01 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes02 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes03 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes04 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes05 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes06 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes07 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes08 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes09 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes10 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes11 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes12 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes13 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes14 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes15 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 1 = true := by
  decide +kernel

theorem w150D6Packet0482_volumes_all : sliceLedger (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0482_volumes01, w150D6Packet0482_volumes02, w150D6Packet0482_volumes03, w150D6Packet0482_volumes04, w150D6Packet0482_volumes05, w150D6Packet0482_volumes06, w150D6Packet0482_volumes07, w150D6Packet0482_volumes08, w150D6Packet0482_volumes09, w150D6Packet0482_volumes10, w150D6Packet0482_volumes11, w150D6Packet0482_volumes12, w150D6Packet0482_volumes13, w150D6Packet0482_volumes14, w150D6Packet0482_volumes15] <;> decide

def w150D6Packet0482 : List (ChamberPacket 5) := [w150D6Packet0482Packet]

theorem w150D6Packet0482_checked : w150D6Packet0482.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0482_misc w150D6Packet0482_vertices_all_standard w150D6Packet0482_planes_all w150D6Packet0482_pairs_all w150D6Packet0482_volumes_all, rfl⟩

theorem w150D6Packet0482_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0482) 32651735040000000000000 188587008000 = true := by decide +kernel


end Goldbach.DS7.Finite
