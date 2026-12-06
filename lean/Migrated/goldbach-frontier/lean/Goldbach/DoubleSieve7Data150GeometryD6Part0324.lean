import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part089
import Goldbach.DoubleSieve7Data150MassD6Part090
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0324Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12578, 13226, 14526, 15906, 17532, 19832], 26⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 5, 7], ![0, 1, 8, 9, 2, 3], ![0, 1, 8, 9, 10, 3], ![0, 1, 8, 11, 2, 7], ![0, 1, 8, 11, 9, 2], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 8, 3, 5], ![0, 1, 12, 8, 10, 3], ![0, 2, 3, 4, 5, 13], ![0, 2, 3, 4, 14, 13], ![0, 2, 6, 5, 15, 13], ![0, 2, 6, 5, 7, 15], ![0, 2, 6, 4, 5, 13], ![0, 2, 6, 4, 14, 13], ![0, 2, 6, 16, 15, 13], ![0, 2, 6, 16, 14, 13], ![0, 17, 12, 3, 4, 5], ![0, 17, 12, 8, 3, 5], ![0, 17, 12, 8, 10, 3], ![0, 17, 3, 4, 5, 13], ![0, 17, 3, 4, 14, 13], ![0, 17, 18, 8, 3, 5], ![0, 17, 18, 8, 10, 3], ![0, 17, 18, 3, 5, 13], ![0, 17, 18, 19, 10, 3], ![0, 20, 8, 2, 3, 5], ![0, 20, 8, 2, 5, 7], ![0, 20, 8, 9, 2, 3], ![0, 20, 8, 9, 10, 3], ![0, 20, 8, 11, 2, 7], ![0, 20, 8, 11, 9, 2], ![0, 20, 2, 3, 5, 13], ![0, 20, 2, 5, 15, 13], ![0, 20, 2, 5, 7, 15], ![0, 20, 18, 8, 3, 5], ![0, 20, 18, 8, 10, 3], ![0, 20, 18, 3, 5, 13], ![0, 20, 18, 19, 10, 3], ![0, 20, 21, 9, 2, 3], ![0, 20, 21, 9, 10, 3], ![0, 20, 21, 19, 10, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 1188⟩⟩, [0, 12, 13, 35], [1, 2, 14, 15, 16, 17, 18, 19, 36, 37]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 12, 13, 14, 15, 16, 17, 18, 19, 35, 36, 37, 42], [9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27, 28, 38, 39, 40, 41, 43]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨34200, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨53724, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨41, 0⟩], ⟨14700, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨60, 0⟩, ⟨90, 0⟩, ⟨56, 0⟩, ⟨0, 555⟩], ⟨0, 218124⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 543⟩, ⟨102, 0⟩, ⟨0, 629⟩, ⟨0, 629⟩], ⟨0, 1020000⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 11⟩, ⟨0, 37⟩], ⟨0, 30984⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨37, 0⟩], ⟨16476, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 55⟩, ⟨0, 12⟩, ⟨0, 55⟩, ⟨74, 0⟩], ⟨0, 23964⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 37⟩], ⟨0, 12012⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [7, 33], [8, 34]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 35⟩, ⟨12, 0⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [9, 20], [10, 11, 21, 22]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [10, 21, 25, 38], [11, 22, 26, 39]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨22944, 0⟩⟩, [12, 14, 15, 16], [13, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 23856⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 39⟩, ⟨6, 0⟩, ⟨0, 45⟩, ⟨0, 139⟩], ⟨0, 132000⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨11, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨60, 0⟩], ⟨48900, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 3012⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨25956, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩], ⟨199248, 0⟩⟩, [20, 21, 22], [25, 26, 27, 28]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨0, 4⟩], ⟨42012, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 43836⟩⟩, [23, 24], [25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨54180, 0⟩⟩, [25, 26, 38, 39], [27, 40]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 76524⟩⟩, [25, 26, 38, 39], [28, 41]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [27, 40], [28, 41]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 735⟩], ⟨0, 454428⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 735⟩, ⟨0, 0⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 1466148⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 49⟩], ⟨0, 50532⟩⟩, [29, 30], [33, 34]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨29028, 0⟩⟩, [29, 30, 31, 32, 33, 34], [35, 36, 37]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨32676, 0⟩⟩, [29, 30, 31, 32, 33, 34], [38, 39, 40, 41]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36324⟩⟩, [29, 30, 31, 32, 33, 34], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 389⟩, ⟨0, 0⟩, ⟨0, 395⟩, ⟨637, 0⟩], ⟨0, 30540⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 637⟩], ⟨0, 353364⟩⟩, [31, 32], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29484⟩⟩, [35, 36, 37], [42, 43, 44]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 30216⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [38, 39, 40, 41], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 228⟩⟩, [42, 43], [44]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [16, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 19, 19, 16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 19, 16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 20, 20, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [20, 20, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [21, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [14, 14, 22, 22, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [15, 22, 22, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [22, 22, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [25, 26, 26, 26, 26, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [26, 26, 26, 26, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [15, 27, 28, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [27, 28, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [29, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [30, 31, 31, 32, 32, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35], [31, 31, 32, 32, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35], [36, 37, 37, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35], [37, 37, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35], [13, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35], [33, 33, 33, 34, 34, 34, 34, 35, 35, 35], [0, 0, 2, 2, 2, 2, 38, 38, 38], [39, 2, 2, 2, 2, 38, 38, 38], [2, 2, 2, 2, 38, 38, 38], [15, 27, 28, 40, 40, 40], [27, 28, 40, 40, 40], [29, 40, 40, 40], [40, 40, 40], [2, 41], [41], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0531 w150MassD6Chunk0531_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0531 w150MassD6Chunk0531_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0531 w150MassD6Chunk0531_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0531 w150MassD6Chunk0531_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0531 w150MassD6Chunk0531_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0532 w150MassD6Chunk0532_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0532 w150MassD6Chunk0532_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0532 w150MassD6Chunk0532_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0532 w150MassD6Chunk0532_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0532 w150MassD6Chunk0532_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0532 w150MassD6Chunk0532_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0532 w150MassD6Chunk0532_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0532 w150MassD6Chunk0532_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0532 w150MassD6Chunk0532_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0533 w150MassD6Chunk0533_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0533 w150MassD6Chunk0533_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0533 w150MassD6Chunk0533_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0533 w150MassD6Chunk0533_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0533 w150MassD6Chunk0533_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0534 w150MassD6Chunk0534_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0534 w150MassD6Chunk0534_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0534 w150MassD6Chunk0534_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0534 w150MassD6Chunk0534_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0534 w150MassD6Chunk0534_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0534 w150MassD6Chunk0534_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0534 w150MassD6Chunk0534_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0535 w150MassD6Chunk0535_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0535 w150MassD6Chunk0535_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0535 w150MassD6Chunk0535_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0535 w150MassD6Chunk0535_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0535 w150MassD6Chunk0535_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0536 w150MassD6Chunk0536_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0536 w150MassD6Chunk0536_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0536 w150MassD6Chunk0536_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0536 w150MassD6Chunk0536_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0536 w150MassD6Chunk0536_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0537 w150MassD6Chunk0537_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0537 w150MassD6Chunk0537_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0537 w150MassD6Chunk0537_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0537 w150MassD6Chunk0537_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0537 w150MassD6Chunk0537_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨3, by decide⟩],
    161390602950985728260060282036118072660851465084627830718664524753937969046549390963551027587342763043330087188464402432⟩

theorem w150D6Packet0324_misc : w150D6Packet0324Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0324_vertices01 : sliceAll w150D6Packet0324Packet.geometry.vertices (fastVertexTest w150D6Packet0324Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0324_vertices02 : sliceAll w150D6Packet0324Packet.geometry.vertices (fastVertexTest w150D6Packet0324Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0324_vertices03 : sliceAll w150D6Packet0324Packet.geometry.vertices (fastVertexTest w150D6Packet0324Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0324_vertices04 : sliceAll w150D6Packet0324Packet.geometry.vertices (fastVertexTest w150D6Packet0324Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0324_vertices05 : sliceAll w150D6Packet0324Packet.geometry.vertices (fastVertexTest w150D6Packet0324Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0324_vertices06 : sliceAll w150D6Packet0324Packet.geometry.vertices (fastVertexTest w150D6Packet0324Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0324_vertices_all : sliceLedger w150D6Packet0324Packet.geometry.vertices (fastVertexTest w150D6Packet0324Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0324_vertices01, w150D6Packet0324_vertices02, w150D6Packet0324_vertices03, w150D6Packet0324_vertices04, w150D6Packet0324_vertices05, w150D6Packet0324_vertices06] <;> decide

theorem w150D6Packet0324_vertices_all_standard : sliceLedger w150D6Packet0324Packet.geometry.vertices (w150D6Packet0324Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0324_vertices_all

theorem w150D6Packet0324_planes01 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes02 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes03 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes04 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes05 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes06 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes07 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes08 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes09 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes10 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes11 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes12 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes13 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes14 : sliceAll w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0324_planes_all : sliceLedger w150D6Packet0324Packet.geometry.planes (fun G => G.check w150D6Packet0324Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0324_planes01, w150D6Packet0324_planes02, w150D6Packet0324_planes03, w150D6Packet0324_planes04, w150D6Packet0324_planes05, w150D6Packet0324_planes06, w150D6Packet0324_planes07, w150D6Packet0324_planes08, w150D6Packet0324_planes09, w150D6Packet0324_planes10, w150D6Packet0324_planes11, w150D6Packet0324_planes12, w150D6Packet0324_planes13, w150D6Packet0324_planes14] <;> decide

theorem w150D6Packet0324_pairs01 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs02 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs03 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs04 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs05 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs06 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs07 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs08 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs09 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs10 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs11 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs12 : sliceAll (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0324_pairs_all : sliceLedger (List.range w150D6Packet0324Packet.geometry.faces.length) w150D6Packet0324Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0324_pairs01, w150D6Packet0324_pairs02, w150D6Packet0324_pairs03, w150D6Packet0324_pairs04, w150D6Packet0324_pairs05, w150D6Packet0324_pairs06, w150D6Packet0324_pairs07, w150D6Packet0324_pairs08, w150D6Packet0324_pairs09, w150D6Packet0324_pairs10, w150D6Packet0324_pairs11, w150D6Packet0324_pairs12] <;> decide

theorem w150D6Packet0324_volumes01 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes02 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes03 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes04 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes05 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes06 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes07 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes08 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes09 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes10 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes11 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes12 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes13 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes14 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes15 : sliceAll (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0324_volumes_all : sliceLedger (List.finRange w150D6Packet0324Packet.masses.length) (w150D6Packet0324Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0324_volumes01, w150D6Packet0324_volumes02, w150D6Packet0324_volumes03, w150D6Packet0324_volumes04, w150D6Packet0324_volumes05, w150D6Packet0324_volumes06, w150D6Packet0324_volumes07, w150D6Packet0324_volumes08, w150D6Packet0324_volumes09, w150D6Packet0324_volumes10, w150D6Packet0324_volumes11, w150D6Packet0324_volumes12, w150D6Packet0324_volumes13, w150D6Packet0324_volumes14, w150D6Packet0324_volumes15] <;> decide

def w150D6Packet0324 : List (ChamberPacket 5) := [w150D6Packet0324Packet]

theorem w150D6Packet0324_checked : w150D6Packet0324.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0324_misc w150D6Packet0324_vertices_all_standard w150D6Packet0324_planes_all w150D6Packet0324_pairs_all w150D6Packet0324_volumes_all, rfl⟩

theorem w150D6Packet0324_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0324) 32651735040000000000000 239821804800 = true := by decide +kernel


end Goldbach.DS7.Finite
