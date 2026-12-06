import Goldbach.SieveRange4MeanCertAuxFinite

/-! Kernel checks, shard 02: 3 grid chunks and 29 box chunks (13016 boxes).
Generated certificate shard. -/

namespace Goldbach.SieveRange4MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_6113 : (List.range' 6113 512).all gridStep = true := by
  decide +kernel

theorem grid_6625 : (List.range' 6625 512).all gridStep = true := by
  decide +kernel

theorem grid_7137 : (List.range' 7137 512).all gridStep = true := by
  decide +kernel

theorem moments_2_198 : rangeSums 2 198 2 =
    (8102386885, 549761, 64531754) := by
  decide +kernel

theorem moments_2_200 : rangeSums 2 200 3 =
    (11198620453, 802949, 96246327) := by
  decide +kernel

theorem moments_2_203 : rangeSums 2 203 3 =
    (10447594546, 793827, 95613070) := by
  decide +kernel

theorem moments_2_206 : rangeSums 2 206 3 =
    (10092689692, 798868, 95010675) := by
  decide +kernel

theorem moments_2_209 : rangeSums 2 209 3 =
    (10348346766, 779354, 94438137) := by
  decide +kernel

theorem moments_2_212 : rangeSums 2 212 3 =
    (11238838475, 727797, 93894513) := by
  decide +kernel

theorem moments_2_215 : rangeSums 2 215 3 =
    (12135801166, 676327, 93378927) := by
  decide +kernel

theorem moments_2_218 : rangeSums 2 218 3 =
    (12440887706, 655498, 92890559) := by
  decide +kernel

theorem moments_2_221 : rangeSums 2 221 4 =
    (16720236090, 859796, 123140016) := by
  decide +kernel

theorem moments_2_225 : rangeSums 2 225 4 =
    (16679520574, 851971, 122379516) := by
  decide +kernel

theorem moments_2_229 : rangeSums 2 229 4 =
    (16430793587, 839212, 121677732) := by
  decide +kernel

theorem moments_2_233 : rangeSums 2 233 5 =
    (19848234395, 1013683, 151196745) := by
  decide +kernel

theorem moments_2_238 : rangeSums 2 238 5 =
    (18972116388, 968860, 150296347) := by
  decide +kernel

theorem moments_2_243 : rangeSums 2 243 6 =
    (21143222082, 1079556, 179313049) := by
  decide +kernel

theorem moments_2_249 : rangeSums 2 249 7 =
    (21972370834, 1121600, 207979801) := by
  decide +kernel

theorem moments_2_256 : rangeSums 2 256 10 =
    (24929996821, 1271885, 295341098) := by
  decide +kernel

theorem moments_2_266 : rangeSums 2 266 20 =
    (21246786974, 1082477, 587174107) := by
  decide +kernel

theorem tmoments_143_143 : tripleSums 143 143 3 =
    (-562879649, 43604, 137155) := by
  decide +kernel

theorem tmoments_143_146 : tripleSums 143 146 3 =
    (-617109516, 47749, 108541) := by
  decide +kernel

theorem tmoments_143_149 : tripleSums 143 149 4 =
    (-695417231, 53828, 159395) := by
  decide +kernel

theorem tmoments_143_153 : tripleSums 143 153 4 =
    (-573560070, 44441, 66000) := by
  decide +kernel

theorem tmoments_143_157 : tripleSums 143 157 4 =
    (-496530633, 38472, 73721) := by
  decide +kernel

theorem tmoments_143_161 : tripleSums 143 161 4 =
    (-417760499, 32444, 31709) := by
  decide +kernel

theorem tmoments_143_165 : tripleSums 143 165 5 =
    (-441648674, 34324, 21383) := by
  decide +kernel

theorem tmoments_143_170 : tripleSums 143 170 6 =
    (-432184673, 33668, -2904) := by
  decide +kernel

theorem tmoments_143_176 : tripleSums 143 176 7 =
    (-351596395, 27630, -47295) := by
  decide +kernel

theorem tmoments_143_183 : tripleSums 143 183 9 =
    (-213630338, 17235, -53299) := by
  decide +kernel

theorem tmoments_143_192 : tripleSums 143 192 18 =
    (2890872, 8694, -180035) := by
  decide +kernel

theorem tmoments_143_210 : tripleSums 143 210 5 =
    (9475343, 736, -43032) := by
  decide +kernel

theorem moments_3_143 : rangeSums 3 143 1 =
    (-4789951463, 382825, 271339) := by
  refine (rangeSums_three_one 143 72 rfl).trans ?_
  refine (tripleSums_chunks' 143 143 72 [3, 3, 4, 4, 4, 4, 5, 6, 7, 9, 18, 5] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_143_143,
    tmoments_143_146,
    tmoments_143_149,
    tmoments_143_153,
    tmoments_143_157,
    tmoments_143_161,
    tmoments_143_165,
    tmoments_143_170,
    tmoments_143_176,
    tmoments_143_183,
    tmoments_143_192,
    tmoments_143_210]
  decide +kernel

end Goldbach.SieveRange4MeanCert
