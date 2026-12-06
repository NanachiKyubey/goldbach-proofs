import Goldbach.SieveRange4MeanCertAuxFinite

/-! Kernel checks, shard 08: 2 grid chunks and 31 box chunks (12428 boxes).
Generated certificate shard. -/

namespace Goldbach.SieveRange4MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_15329 : (List.range' 15329 512).all gridStep = true := by
  decide +kernel

theorem grid_15841 : (List.range' 15841 176).all gridStep = true := by
  decide +kernel

theorem tmoments_166_166 : tripleSums 166 166 7 =
    (-708408398, 54791, -787) := by
  decide +kernel

theorem tmoments_166_173 : tripleSums 166 173 10 =
    (-675081551, 52195, 921) := by
  decide +kernel

theorem tmoments_166_183 : tripleSums 166 183 20 =
    (-202799328, 15789, 53418) := by
  decide +kernel

theorem moments_3_166 : rangeSums 3 166 1 =
    (-1586289277, 122775, 53552) := by
  refine (rangeSums_three_one 166 37 rfl).trans ?_
  refine (tripleSums_chunks' 166 166 37 [7, 10, 20] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_166_166,
    tmoments_166_173,
    tmoments_166_183]
  decide +kernel

theorem tmoments_167_167 : tripleSums 167 167 8 =
    (-764255576, 59103, -1926) := by
  decide +kernel

theorem tmoments_167_175 : tripleSums 167 175 11 =
    (-585619859, 45292, 5328) := by
  decide +kernel

theorem tmoments_167_186 : tripleSums 167 186 17 =
    (-108833676, 8497, 44995) := by
  decide +kernel

theorem moments_3_167 : rangeSums 3 167 1 =
    (-1458709111, 112892, 48397) := by
  refine (rangeSums_three_one 167 36 rfl).trans ?_
  refine (tripleSums_chunks' 167 167 36 [8, 11, 17] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_167_167,
    tmoments_167_175,
    tmoments_167_186]
  decide +kernel

theorem tmoments_168_168 : tripleSums 168 168 8 =
    (-728157897, 56302, -1875) := by
  decide +kernel

theorem tmoments_168_176 : tripleSums 168 176 12 =
    (-540398529, 41812, 9761) := by
  decide +kernel

theorem tmoments_168_188 : tripleSums 168 188 14 =
    (-67637499, 5289, 38701) := by
  decide +kernel

theorem moments_3_168 : rangeSums 3 168 1 =
    (-1336193925, 103403, 46587) := by
  refine (rangeSums_three_one 168 34 rfl).trans ?_
  refine (tripleSums_chunks' 168 168 34 [8, 12, 14] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_168_168,
    tmoments_168_176,
    tmoments_168_188]
  decide +kernel

theorem tmoments_169_169 : tripleSums 169 169 8 =
    (-690633035, 53401, -1780) := by
  decide +kernel

theorem tmoments_169_177 : tripleSums 169 177 14 =
    (-499079113, 38630, 22747) := by
  decide +kernel

theorem tmoments_169_191 : tripleSums 169 191 11 =
    (-28928282, 2276, 27716) := by
  decide +kernel

theorem moments_3_169 : rangeSums 3 169 1 =
    (-1218640430, 94307, 48683) := by
  refine (rangeSums_three_one 169 33 rfl).trans ?_
  refine (tripleSums_chunks' 169 169 33 [8, 14, 11] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_169_169,
    tmoments_169_177,
    tmoments_169_191]
  decide +kernel

theorem tmoments_170_170 : tripleSums 170 170 9 =
    (-713661982, 55179, -1448) := by
  decide +kernel

theorem tmoments_170_179 : tripleSums 170 179 22 =
    (-392295845, 30390, 57471) := by
  decide +kernel

theorem moments_3_170 : rangeSums 3 170 1 =
    (-1105957827, 85569, 56023) := by
  refine (rangeSums_three_one 170 31 rfl).trans ?_
  refine (tripleSums_chunks' 170 170 31 [9, 22] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_170_170,
    tmoments_170_179]
  decide +kernel

theorem tmoments_171_171 : tripleSums 171 171 10 =
    (-714537697, 55228, 363) := by
  decide +kernel

theorem tmoments_171_181 : tripleSums 171 181 20 =
    (-281337120, 21811, 40463) := by
  decide +kernel

theorem moments_3_171 : rangeSums 3 171 1 =
    (-995874817, 77039, 40826) := by
  refine (rangeSums_three_one 171 30 rfl).trans ?_
  refine (tripleSums_chunks' 171 171 30 [10, 20] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_171_171,
    tmoments_171_181]
  decide +kernel

theorem tmoments_172_172 : tripleSums 172 172 11 =
    (-698400366, 53974, 2358) := by
  decide +kernel

theorem tmoments_172_183 : tripleSums 172 183 17 =
    (-194023162, 15044, 35354) := by
  decide +kernel

theorem moments_3_172 : rangeSums 3 172 1 =
    (-892423528, 69018, 37712) := by
  refine (rangeSums_three_one 172 28 rfl).trans ?_
  refine (tripleSums_chunks' 172 172 28 [11, 17] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_172_172,
    tmoments_172_183]
  decide +kernel

theorem tmoments_173_173 : tripleSums 173 173 12 =
    (-666754492, 51527, 6128) := by
  decide +kernel

theorem tmoments_173_185 : tripleSums 173 185 15 =
    (-128459578, 9960, 39607) := by
  decide +kernel

theorem moments_3_173 : rangeSums 3 173 1 =
    (-795214070, 61487, 45735) := by
  refine (rangeSums_three_one 173 27 rfl).trans ?_
  refine (tripleSums_chunks' 173 173 27 [12, 15] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_173_173,
    tmoments_173_185]
  decide +kernel

theorem tmoments_174_174 : tripleSums 174 174 13 =
    (-623141488, 48171, 18112) := by
  decide +kernel

theorem tmoments_174_187 : tripleSums 174 187 12 =
    (-80757143, 6272, 50296) := by
  decide +kernel

theorem moments_3_174 : rangeSums 3 174 1 =
    (-703898631, 54443, 68408) := by
  refine (rangeSums_three_one 174 25 rfl).trans ?_
  refine (tripleSums_chunks' 174 174 25 [13, 12] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_174_174,
    tmoments_174_187]
  decide +kernel

theorem tmoments_175_175 : tripleSums 175 175 16 =
    (-593484044, 45864, 55829) := by
  decide +kernel

theorem tmoments_175_191 : tripleSums 175 191 8 =
    (-24651281, 1917, 57957) := by
  decide +kernel

theorem moments_3_175 : rangeSums 3 175 1 =
    (-618135325, 47781, 113786) := by
  refine (rangeSums_three_one 175 24 rfl).trans ?_
  refine (tripleSums_chunks' 175 175 24 [16, 8] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_175_175,
    tmoments_175_191]
  decide +kernel

theorem moments_3_176 : rangeSums 3 176 1 =
    (-523330173, 40458, 90945) := by
  decide +kernel

theorem moments_3_177 : rangeSums 3 177 1 =
    (-426631733, 32981, 41245) := by
  decide +kernel

theorem moments_3_178 : rangeSums 3 178 1 =
    (-343974232, 26598, 48560) := by
  decide +kernel

theorem moments_3_179 : rangeSums 3 179 1 =
    (-273729687, 21181, 81827) := by
  decide +kernel

theorem moments_3_180 : rangeSums 3 180 2 =
    (-379584038, 29388, 315681) := by
  decide +kernel

theorem moments_3_182 : rangeSums 3 182 3 =
    (-251568612, 19507, 215988) := by
  decide +kernel

theorem moments_3_185 : rangeSums 3 185 6 =
    (-64225375, 5010, 235414) := by
  decide +kernel

end Goldbach.SieveRange4MeanCert
