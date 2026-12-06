import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part25

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk271 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5464, 5632, 5908, 5964, 6488, 6544], 10⟩, [⟨![538, 566, 566, 566, 682, 682], 1⟩, ⟨![538, 566, 617, 617, 617, 645], 1⟩, ⟨![566, 566, 617, 617, 617, 617], 1⟩, ⟨![552, 552, 624, 624, 624, 624], 1⟩, ⟨![538, 566, 603, 631, 631, 631], 1⟩, ⟨![538, 566, 617, 617, 631, 631], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨0, 51⟩], ⟨0, 104400⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 25200⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 65⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨40456, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 15848⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨11, by decide⟩],
    95360024080275578941345740372100336723578841667430771783704393839187902201285625675513856⟩,
  ⟨⟨⟨![6582, 6750, 6989, 7270, 7664, 7945], 12⟩, [⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![566, 566, 566, 617, 617, 668], 1⟩, ⟨![566, 566, 617, 617, 617, 617], 1⟩, ⟨![552, 552, 624, 624, 624, 624], 1⟩, ⟨![538, 566, 603, 631, 631, 631], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![552, 552, 566, 624, 624, 682], 1⟩, ⟨![538, 566, 566, 631, 631, 668], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![538, 566, 617, 617, 617, 645], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 11, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 23⟩], ⟨0, 66600⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨79, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 23⟩], ⟨0, 944⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 79⟩, ⟨0, 28⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨0, 14904⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 51⟩, ⟨0, 23⟩], ⟨0, 41400⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨50752, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 65⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 25200⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨40456, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 41400⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 6, 7], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨21, by decide⟩],
    95360024080275578941345740372100336723581764670705433589540801170167708539656803950002176⟩]

theorem geometryD6Chunk271_checked :
    geometryD6Chunk271.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk272 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8804, 8972, 9202, 9964, 10256, 10402], 16⟩, [⟨![566, 566, 566, 634, 634, 634], 1⟩, ⟨![566, 566, 617, 617, 617, 617], 1⟩, ⟨![552, 552, 624, 624, 624, 624], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩, ⟨![538, 566, 566, 631, 631, 668], 1⟩, ⟨![552, 552, 566, 624, 624, 682], 1⟩, ⟨![538, 566, 603, 631, 631, 631], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![566, 566, 566, 617, 617, 668], 1⟩, ⟨![1614, 1698, 1698, 1930, 1930, 1930], 3⟩, ⟨![1656, 1656, 1698, 1930, 1930, 1930], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 3, 8, 9, 5], ![0, 1, 3, 9, 6, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 4, 5], ![0, 10, 11, 2, 3, 6]], [
      ⟨⟨![⟨9, 0⟩, ⟨0, 65⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 56⟩], ⟨0, 100800⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨65, 0⟩, ⟨28, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨100800, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 42⟩, ⟨0, 42⟩], ⟨0, 35144⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨6432, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩], ⟨0, 32828⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 14⟩, ⟨7, 0⟩, ⟨0, 7⟩], ⟨0, 40752⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨20376, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 44⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨9648, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 6, 7], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨31, by decide⟩],
    95360024080275578941345740372100336723581763957081587236561019097349752343584422846529536⟩]

theorem geometryD6Chunk272_checked :
    geometryD6Chunk272.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk273 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7728, 7840, 8186, 8397, 8819, 9430], 14⟩, [⟨![566, 566, 600, 600, 600, 668], 1⟩, ⟨![566, 566, 617, 617, 617, 617], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![566, 566, 566, 617, 617, 668], 1⟩, ⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 566, 624, 624, 682], 1⟩, ⟨![552, 552, 624, 624, 624, 624], 1⟩, ⟨![538, 566, 617, 617, 617, 645], 1⟩, ⟨![552, 552, 566, 617, 617, 696], 1⟩, ⟨![552, 552, 566, 566, 668, 696], 1⟩, ⟨![538, 566, 600, 600, 600, 696], 1⟩, ⟨![552, 552, 600, 600, 600, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 5, 6, 9], ![0, 1, 8, 2, 5, 6], ![0, 1, 8, 2, 5, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 5, 6], ![0, 10, 2, 4, 5, 7], ![0, 10, 11, 2, 3, 6], ![0, 12, 8, 5, 6, 9], ![0, 12, 8, 2, 5, 6], ![0, 12, 8, 2, 5, 7], ![0, 12, 13, 8, 2, 7], ![0, 12, 13, 10, 2, 7], ![0, 12, 13, 10, 11, 2], ![0, 12, 10, 2, 5, 6], ![0, 12, 10, 2, 5, 7], ![0, 12, 10, 11, 2, 6]], [
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨28, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩], ⟨0, 32828⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 65⟩, ⟨28, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 65656⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2366⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11, 12], [6, 7, 8, 9, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 31⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 43968⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 74⟩, ⟨0, 130⟩, ⟨0, 102⟩], ⟨0, 241332⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨58, 0⟩, ⟨65, 0⟩, ⟨51, 0⟩], ⟨104400, 0⟩⟩, [6, 7, 16], [8, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 51⟩], ⟨0, 120666⟩⟩, [6, 7, 8, 16, 17], [9, 18]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 10844⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 36⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 32976⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 21984⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 72⟩, ⟨0, 14⟩, ⟨0, 7⟩, ⟨0, 21⟩], ⟨0, 65952⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 24⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34800⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨5422, 0⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 65⟩, ⟨0, 51⟩], ⟨0, 104400⟩⟩, [14], [15]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10], [8, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10], [9, 10, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 11, 12, 12, 12, 3, 3, 3], [13, 12, 12, 12, 3, 3, 3], [12, 12, 12, 3, 3, 3], [14, 14, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk196 massD6Chunk196_checked ⟨13, by decide⟩],
    95360024080275578941345740372100336723581764715306923986599512152038688626150533555552256⟩]

theorem geometryD6Chunk273_checked :
    geometryD6Chunk273.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
