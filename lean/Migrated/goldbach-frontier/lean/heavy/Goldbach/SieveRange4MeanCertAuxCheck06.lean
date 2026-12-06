import Goldbach.SieveRange4MeanCertAuxFinite

/-! Kernel checks, shard 06: 3 grid chunks and 31 box chunks (13803 boxes).
Generated certificate shard. -/

namespace Goldbach.SieveRange4MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_12257 : (List.range' 12257 512).all gridStep = true := by
  decide +kernel

theorem grid_12769 : (List.range' 12769 512).all gridStep = true := by
  decide +kernel

theorem grid_13281 : (List.range' 13281 512).all gridStep = true := by
  decide +kernel

theorem tmoments_154_154 : tripleSums 154 154 4 =
    (-601320576, 46541, 15809) := by
  decide +kernel

theorem tmoments_154_158 : tripleSums 154 158 5 =
    (-744833293, 57637, 10598) := by
  decide +kernel

theorem tmoments_154_163 : tripleSums 154 163 5 =
    (-603973435, 46746, 12614) := by
  decide +kernel

theorem tmoments_154_168 : tripleSums 154 168 6 =
    (-569974682, 44130, 19042) := by
  decide +kernel

theorem tmoments_154_174 : tripleSums 154 174 8 =
    (-508398464, 39396, 33206) := by
  decide +kernel

theorem tmoments_154_182 : tripleSums 154 182 11 =
    (-233917649, 18276, 36327) := by
  decide +kernel

theorem tmoments_154_193 : tripleSums 154 193 16 =
    (-15989989, 3125, 89754) := by
  decide +kernel

theorem moments_3_154 : rangeSums 3 154 1 =
    (-3278408088, 255851, 217350) := by
  refine (rangeSums_three_one 154 55 rfl).trans ?_
  refine (tripleSums_chunks' 154 154 55 [4, 5, 5, 6, 8, 11, 16] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_154_154,
    tmoments_154_158,
    tmoments_154_163,
    tmoments_154_168,
    tmoments_154_174,
    tmoments_154_182,
    tmoments_154_193]
  decide +kernel

theorem tmoments_155_155 : tripleSums 155 155 4 =
    (-585287095, 45305, 22712) := by
  decide +kernel

theorem tmoments_155_159 : tripleSums 155 159 5 =
    (-721676092, 55832, 12888) := by
  decide +kernel

theorem tmoments_155_164 : tripleSums 155 164 6 =
    (-688568191, 53297, 14176) := by
  decide +kernel

theorem tmoments_155_170 : tripleSums 155 170 7 =
    (-601084412, 46527, 21668) := by
  decide +kernel

theorem tmoments_155_177 : tripleSums 155 177 9 =
    (-416712075, 32328, 34669) := by
  decide +kernel

theorem tmoments_155_186 : tripleSums 155 186 18 =
    (-119512434, 10419, 63352) := by
  decide +kernel

theorem tmoments_155_204 : tripleSums 155 204 5 =
    (2754303, 221, 41743) := by
  decide +kernel

theorem moments_3_155 : rangeSums 3 155 1 =
    (-3130085996, 243929, 211208) := by
  refine (rangeSums_three_one 155 54 rfl).trans ?_
  refine (tripleSums_chunks' 155 155 54 [4, 5, 6, 7, 9, 18, 5] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_155_155,
    tmoments_155_159,
    tmoments_155_164,
    tmoments_155_170,
    tmoments_155_177,
    tmoments_155_186,
    tmoments_155_204]
  decide +kernel

theorem tmoments_156_156 : tripleSums 156 156 5 =
    (-722761532, 55937, 14736) := by
  decide +kernel

theorem tmoments_156_161 : tripleSums 156 161 5 =
    (-670975273, 51902, 11889) := by
  decide +kernel

theorem tmoments_156_166 : tripleSums 156 166 6 =
    (-639186141, 49480, 14944) := by
  decide +kernel

theorem tmoments_156_172 : tripleSums 156 172 7 =
    (-546638259, 42324, 22886) := by
  decide +kernel

theorem tmoments_156_179 : tripleSums 156 179 10 =
    (-347439953, 26983, 32153) := by
  decide +kernel

theorem tmoments_156_189 : tripleSums 156 189 19 =
    (-59500714, 5819, 93463) := by
  decide +kernel

theorem moments_3_156 : rangeSums 3 156 1 =
    (-2986501872, 232445, 190071) := by
  refine (rangeSums_three_one 156 52 rfl).trans ?_
  refine (tripleSums_chunks' 156 156 52 [5, 5, 6, 7, 10, 19] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_156_156,
    tmoments_156_161,
    tmoments_156_166,
    tmoments_156_172,
    tmoments_156_179,
    tmoments_156_189]
  decide +kernel

theorem tmoments_157_157 : tripleSums 157 157 5 =
    (-703885384, 54480, 10512) := by
  decide +kernel

theorem tmoments_157_162 : tripleSums 157 162 5 =
    (-650887323, 50369, 10926) := by
  decide +kernel

theorem tmoments_157_167 : tripleSums 157 167 6 =
    (-619906237, 47975, 14521) := by
  decide +kernel

theorem tmoments_157_173 : tripleSums 157 173 8 =
    (-572756977, 44339, 21603) := by
  decide +kernel

theorem tmoments_157_181 : tripleSums 157 181 12 =
    (-279581290, 21764, 36334) := by
  decide +kernel

theorem tmoments_157_193 : tripleSums 157 193 15 =
    (-19335173, 2349, 76495) := by
  decide +kernel

theorem moments_3_157 : rangeSums 3 157 1 =
    (-2846352384, 221276, 170391) := by
  refine (rangeSums_three_one 157 51 rfl).trans ?_
  refine (tripleSums_chunks' 157 157 51 [5, 5, 6, 8, 12, 15] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_157_157,
    tmoments_157_162,
    tmoments_157_167,
    tmoments_157_173,
    tmoments_157_181,
    tmoments_157_193]
  decide +kernel

theorem tmoments_158_158 : tripleSums 158 158 5 =
    (-684819264, 52999, 6697) := by
  decide +kernel

theorem tmoments_158_163 : tripleSums 158 163 6 =
    (-743205981, 57498, 9966) := by
  decide +kernel

theorem tmoments_158_169 : tripleSums 158 169 7 =
    (-658584242, 50962, 13790) := by
  decide +kernel

theorem tmoments_158_176 : tripleSums 158 176 9 =
    (-479974360, 37183, 20568) := by
  decide +kernel

theorem tmoments_158_185 : tripleSums 158 185 22 =
    (-142327065, 11735, 91918) := by
  decide +kernel

theorem moments_3_158 : rangeSums 3 158 1 =
    (-2708910912, 210377, 142939) := by
  refine (rangeSums_three_one 158 49 rfl).trans ?_
  refine (tripleSums_chunks' 158 158 49 [5, 6, 7, 9, 22] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_158_158,
    tmoments_158_163,
    tmoments_158_169,
    tmoments_158_176,
    tmoments_158_185]
  decide +kernel

end Goldbach.SieveRange4MeanCert
