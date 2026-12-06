import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part135
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0478Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9264, 10029, 11271, 13248, 13344, 14844], 20⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 4, 5, 9], ![0, 1, 8, 4, 10, 9], ![0, 1, 6, 7, 5, 9], ![0, 1, 6, 7, 11, 9], ![0, 1, 6, 4, 5, 9], ![0, 1, 6, 4, 10, 9], ![0, 1, 6, 12, 11, 9], ![0, 1, 6, 12, 10, 9], ![0, 13, 1, 2, 3, 5], ![0, 13, 1, 2, 7, 5], ![0, 13, 1, 8, 3, 5], ![0, 13, 1, 8, 5, 9], ![0, 13, 1, 7, 5, 9], ![0, 13, 1, 7, 11, 9], ![0, 13, 14, 2, 3, 5], ![0, 13, 14, 2, 7, 5], ![0, 13, 14, 15, 3, 5], ![0, 13, 16, 8, 3, 5], ![0, 13, 16, 8, 5, 9], ![0, 13, 16, 15, 3, 5], ![0, 17, 8, 3, 4, 5], ![0, 17, 8, 4, 5, 9], ![0, 17, 8, 4, 10, 9], ![0, 17, 16, 8, 3, 5], ![0, 17, 16, 8, 5, 9], ![0, 17, 16, 15, 3, 5], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 15, 3, 5], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 6, 7, 5], ![0, 19, 2, 6, 4, 5], ![0, 19, 14, 2, 3, 5], ![0, 19, 14, 2, 7, 5], ![0, 19, 14, 15, 3, 5], ![0, 19, 18, 3, 4, 5], ![0, 19, 18, 15, 3, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨13, 0⟩], ⟨0, 5328⟩⟩, [0, 3, 4, 5, 32], [1, 2, 6, 7, 8, 9, 10, 11, 33, 34]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 12, 13, 18, 19, 20], [3, 4, 5, 14, 15, 21, 22, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨21, 0⟩], ⟨15360, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 30, 32, 33, 34, 38], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 35, 36, 37, 39]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 32, 33, 34], [24, 25, 26, 27, 28, 29, 30, 31, 38, 39]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨5628, 0⟩⟩, [1, 6, 7, 10, 33], [2, 8, 9, 11, 34]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨5016, 0⟩⟩, [3, 24], [4, 5, 25, 26]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 11⟩], ⟨5016, 0⟩⟩, [4, 25], [5, 26]⟩,
      ⟨⟨![⟨83, 0⟩, ⟨8, 0⟩, ⟨0, 112⟩, ⟨0, 307⟩, ⟨203, 0⟩], ⟨0, 84768⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 9⟩], ⟨4104, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 35⟩], ⟨15360, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨81, 0⟩, ⟨16, 0⟩, ⟨0, 88⟩, ⟨0, 189⟩, ⟨117, 0⟩], ⟨0, 47952⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨1212, 0⟩⟩, [12, 14, 15, 18, 35], [13, 16, 17, 19, 36]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨11556, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 12432⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 35, 36], [20, 21, 22, 23, 37]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 35, 36, 37], [24, 25, 26, 27, 28, 29, 30, 31, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6384, 0⟩⟩, [14, 21, 27], [15, 22, 28]⟩,
      ⟨⟨![⟨169, 0⟩, ⟨4, 0⟩, ⟨0, 56⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨15756, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [21, 22, 27, 28], [23, 29]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [24, 25, 26], [30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 10764⟩⟩, [27, 28, 29], [30, 31]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [9, 6, 6, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [13, 1, 1, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [1, 1, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [19, 13, 13, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [13, 13, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [20, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [13, 16, 1, 1, 1, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [16, 1, 1, 1, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [1, 1, 1, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [19, 21, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [21, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [7, 7, 3, 3, 3, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [8, 3, 3, 3, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [3, 3, 3, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [19, 21, 24, 24, 23, 23, 23, 23, 23, 23, 23, 23], [21, 24, 24, 23, 23, 23, 23, 23, 23, 23, 23], [24, 24, 23, 23, 23, 23, 23, 23, 23, 23], [3, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23], [0, 0, 3, 3, 3, 4, 4], [6, 3, 3, 3, 4, 4], [3, 3, 3, 4, 4], [13, 16, 17, 17], [16, 17, 17], [17, 17], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨5, by decide⟩],
    161390602950985728260058146049113980437899296408019605577775172748903448238426858843627120191708725930227817005650542592⟩

theorem w150D6Packet0478_misc : w150D6Packet0478Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0478_vertices01 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0478_vertices02 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0478_vertices03 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0478_vertices04 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0478_vertices05 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0478_vertices_all : sliceLedger w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0478_vertices01, w150D6Packet0478_vertices02, w150D6Packet0478_vertices03, w150D6Packet0478_vertices04, w150D6Packet0478_vertices05] <;> decide

theorem w150D6Packet0478_vertices_all_standard : sliceLedger w150D6Packet0478Packet.geometry.vertices (w150D6Packet0478Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0478_vertices_all

theorem w150D6Packet0478_planes01 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0478_planes02 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0478_planes03 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0478_planes04 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0478_planes05 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0478_planes06 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0478_planes07 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0478_planes08 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0478_planes09 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 24 1 = true := by
  decide +kernel

theorem w150D6Packet0478_planes_all : sliceLedger w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0478_planes01, w150D6Packet0478_planes02, w150D6Packet0478_planes03, w150D6Packet0478_planes04, w150D6Packet0478_planes05, w150D6Packet0478_planes06, w150D6Packet0478_planes07, w150D6Packet0478_planes08, w150D6Packet0478_planes09] <;> decide

theorem w150D6Packet0478_pairs01 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs02 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs03 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs04 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs05 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs06 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs07 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs08 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs09 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs10 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0478_pairs_all : sliceLedger (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0478_pairs01, w150D6Packet0478_pairs02, w150D6Packet0478_pairs03, w150D6Packet0478_pairs04, w150D6Packet0478_pairs05, w150D6Packet0478_pairs06, w150D6Packet0478_pairs07, w150D6Packet0478_pairs08, w150D6Packet0478_pairs09, w150D6Packet0478_pairs10] <;> decide

theorem w150D6Packet0478_volumes01 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes02 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes03 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes04 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes05 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes06 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes07 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes08 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes09 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes10 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes11 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes12 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes13 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes14 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0478_volumes_all : sliceLedger (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0478_volumes01, w150D6Packet0478_volumes02, w150D6Packet0478_volumes03, w150D6Packet0478_volumes04, w150D6Packet0478_volumes05, w150D6Packet0478_volumes06, w150D6Packet0478_volumes07, w150D6Packet0478_volumes08, w150D6Packet0478_volumes09, w150D6Packet0478_volumes10, w150D6Packet0478_volumes11, w150D6Packet0478_volumes12, w150D6Packet0478_volumes13, w150D6Packet0478_volumes14] <;> decide

def w150D6Packet0478 : List (ChamberPacket 5) := [w150D6Packet0478Packet]

theorem w150D6Packet0478_checked : w150D6Packet0478.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0478_misc w150D6Packet0478_vertices_all_standard w150D6Packet0478_planes_all w150D6Packet0478_pairs_all w150D6Packet0478_volumes_all, rfl⟩

theorem w150D6Packet0478_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0478) 32651735040000000000000 257541120000 = true := by decide +kernel


end Goldbach.DS7.Finite
