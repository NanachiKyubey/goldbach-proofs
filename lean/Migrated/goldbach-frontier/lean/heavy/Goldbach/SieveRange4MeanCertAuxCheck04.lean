import Goldbach.SieveRange4MeanCertAuxFinite

/-! Kernel checks, shard 04: 3 grid chunks and 28 box chunks (12485 boxes).
Generated certificate shard. -/

namespace Goldbach.SieveRange4MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_9185 : (List.range' 9185 512).all gridStep = true := by
  decide +kernel

theorem grid_9697 : (List.range' 9697 512).all gridStep = true := by
  decide +kernel

theorem grid_10209 : (List.range' 10209 512).all gridStep = true := by
  decide +kernel

theorem tmoments_147_147 : tripleSums 147 147 4 =
    (-711579311, 55078, 29630) := by
  decide +kernel

theorem tmoments_147_151 : tripleSums 147 151 4 =
    (-697393121, 53966, 66229) := by
  decide +kernel

theorem tmoments_147_155 : tripleSums 147 155 4 =
    (-598336323, 46325, 52707) := by
  decide +kernel

theorem tmoments_147_159 : tripleSums 147 159 4 =
    (-508831451, 39400, 57429) := by
  decide +kernel

theorem tmoments_147_163 : tripleSums 147 163 5 =
    (-524423114, 40650, 74871) := by
  decide +kernel

theorem tmoments_147_168 : tripleSums 147 168 6 =
    (-497727326, 38585, 91066) := by
  decide +kernel

theorem tmoments_147_174 : tripleSums 147 174 7 =
    (-405641167, 31476, 95616) := by
  decide +kernel

theorem tmoments_147_181 : tripleSums 147 181 9 =
    (-244829152, 19154, 90079) := by
  decide +kernel

theorem tmoments_147_190 : tripleSums 147 190 18 =
    (-34619250, 8485, 133953) := by
  decide +kernel

theorem tmoments_147_208 : tripleSums 147 208 5 =
    (7225237, 562, 69041) := by
  decide +kernel

theorem moments_3_147 : rangeSums 3 147 1 =
    (-4216154978, 333681, 760621) := by
  refine (rangeSums_three_one 147 66 rfl).trans ?_
  refine (tripleSums_chunks' 147 147 66 [4, 4, 4, 4, 5, 6, 7, 9, 18, 5] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_147_147,
    tmoments_147_151,
    tmoments_147_155,
    tmoments_147_159,
    tmoments_147_163,
    tmoments_147_168,
    tmoments_147_174,
    tmoments_147_181,
    tmoments_147_190,
    tmoments_147_208]
  decide +kernel

theorem tmoments_148_148 : tripleSums 148 148 4 =
    (-695070543, 53790, 37180) := by
  decide +kernel

theorem tmoments_148_152 : tripleSums 148 152 4 =
    (-688944841, 53314, 37690) := by
  decide +kernel

theorem tmoments_148_156 : tripleSums 148 156 4 =
    (-591190311, 45759, 41185) := by
  decide +kernel

theorem tmoments_148_160 : tripleSums 148 160 5 =
    (-610843550, 47299, 50963) := by
  decide +kernel

theorem tmoments_148_165 : tripleSums 148 165 5 =
    (-492199407, 38151, 48490) := by
  decide +kernel

theorem tmoments_148_170 : tripleSums 148 170 6 =
    (-459575170, 35635, 53230) := by
  decide +kernel

theorem tmoments_148_176 : tripleSums 148 176 7 =
    (-345308889, 26813, 50893) := by
  decide +kernel

theorem tmoments_148_183 : tripleSums 148 183 10 =
    (-194293582, 15440, 46627) := by
  decide +kernel

theorem tmoments_148_193 : tripleSums 148 193 19 =
    (2361305, 5691, 103834) := by
  decide +kernel

theorem moments_3_148 : rangeSums 3 148 1 =
    (-4075064988, 321892, 470092) := by
  refine (rangeSums_three_one 148 64 rfl).trans ?_
  refine (tripleSums_chunks' 148 148 64 [4, 4, 4, 5, 5, 6, 7, 10, 19] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_148_148,
    tmoments_148_152,
    tmoments_148_156,
    tmoments_148_160,
    tmoments_148_165,
    tmoments_148_170,
    tmoments_148_176,
    tmoments_148_183,
    tmoments_148_193]
  decide +kernel

theorem tmoments_149_149 : tripleSums 149 149 4 =
    (-667294093, 51646, 36099) := by
  decide +kernel

theorem tmoments_149_153 : tripleSums 149 153 4 =
    (-672656430, 52048, 31641) := by
  decide +kernel

theorem tmoments_149_157 : tripleSums 149 157 4 =
    (-579390311, 44840, 39681) := by
  decide +kernel

theorem tmoments_149_161 : tripleSums 149 161 5 =
    (-598139767, 46322, 38674) := by
  decide +kernel

theorem tmoments_149_166 : tripleSums 149 166 5 =
    (-482602446, 37403, 41658) := by
  decide +kernel

theorem tmoments_149_171 : tripleSums 149 171 6 =
    (-446983753, 34647, 42931) := by
  decide +kernel

theorem tmoments_149_177 : tripleSums 149 177 8 =
    (-351562488, 27305, 60210) := by
  decide +kernel

theorem tmoments_149_185 : tripleSums 149 185 12 =
    (-151317475, 12732, 40828) := by
  decide +kernel

theorem tmoments_149_197 : tripleSums 149 197 15 =
    (17352238, 2921, 84895) := by
  decide +kernel

theorem moments_3_149 : rangeSums 3 149 1 =
    (-3932594525, 309864, 416617) := by
  refine (rangeSums_three_one 149 63 rfl).trans ?_
  refine (tripleSums_chunks' 149 149 63 [4, 4, 4, 5, 5, 6, 8, 12, 15] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_149_149,
    tmoments_149_153,
    tmoments_149_157,
    tmoments_149_161,
    tmoments_149_166,
    tmoments_149_171,
    tmoments_149_177,
    tmoments_149_185,
    tmoments_149_197]
  decide +kernel

end Goldbach.SieveRange4MeanCert
