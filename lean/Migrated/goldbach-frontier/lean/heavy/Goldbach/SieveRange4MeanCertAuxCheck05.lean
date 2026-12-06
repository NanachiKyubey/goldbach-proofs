import Goldbach.SieveRange4MeanCertAuxFinite

/-! Kernel checks, shard 05: 3 grid chunks and 31 box chunks (14053 boxes).
Generated certificate shard. -/

namespace Goldbach.SieveRange4MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_10721 : (List.range' 10721 512).all gridStep = true := by
  decide +kernel

theorem grid_11233 : (List.range' 11233 512).all gridStep = true := by
  decide +kernel

theorem grid_11745 : (List.range' 11745 512).all gridStep = true := by
  decide +kernel

theorem tmoments_150_150 : tripleSums 150 150 4 =
    (-648913484, 50225, 31666) := by
  decide +kernel

theorem tmoments_150_154 : tripleSums 150 154 4 =
    (-658526651, 50953, 47799) := by
  decide +kernel

theorem tmoments_150_158 : tripleSums 150 158 5 =
    (-695114986, 53806, 39289) := by
  decide +kernel

theorem tmoments_150_163 : tripleSums 150 163 5 =
    (-560465446, 43396, 35046) := by
  decide +kernel

theorem tmoments_150_168 : tripleSums 150 168 6 =
    (-528616433, 40957, 39271) := by
  decide +kernel

theorem tmoments_150_174 : tripleSums 150 174 7 =
    (-427067243, 33115, 44192) := by
  decide +kernel

theorem tmoments_150_181 : tripleSums 150 181 10 =
    (-256315425, 20021, 49802) := by
  decide +kernel

theorem tmoments_150_191 : tripleSums 150 191 20 =
    (-24804294, 6252, 109941) := by
  decide +kernel

theorem moments_3_150 : rangeSums 3 150 1 =
    (-3799823962, 298725, 397006) := by
  refine (rangeSums_three_one 150 61 rfl).trans ?_
  refine (tripleSums_chunks' 150 150 61 [4, 4, 5, 5, 6, 7, 10, 20] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_150_150,
    tmoments_150_154,
    tmoments_150_158,
    tmoments_150_163,
    tmoments_150_168,
    tmoments_150_174,
    tmoments_150_181,
    tmoments_150_191]
  decide +kernel

theorem tmoments_151_151 : tripleSums 151 151 4 =
    (-636270361, 49249, 23573) := by
  decide +kernel

theorem tmoments_151_155 : tripleSums 151 155 4 =
    (-645635931, 49956, 47291) := by
  decide +kernel

theorem tmoments_151_159 : tripleSums 151 159 5 =
    (-680335905, 52674, 29092) := by
  decide +kernel

theorem tmoments_151_164 : tripleSums 151 164 5 =
    (-548002629, 42428, 31722) := by
  decide +kernel

theorem tmoments_151_169 : tripleSums 151 169 6 =
    (-515221559, 39911, 35259) := by
  decide +kernel

theorem tmoments_151_175 : tripleSums 151 175 8 =
    (-442732439, 34339, 54893) := by
  decide +kernel

theorem tmoments_151_183 : tripleSums 151 183 11 =
    (-201290920, 15919, 46462) := by
  decide +kernel

theorem tmoments_151_194 : tripleSums 151 194 17 =
    (-2295962, 3577, 104392) := by
  decide +kernel

theorem moments_3_151 : rangeSums 3 151 1 =
    (-3671785706, 288053, 372684) := by
  refine (rangeSums_three_one 151 60 rfl).trans ?_
  refine (tripleSums_chunks' 151 151 60 [4, 4, 5, 5, 6, 8, 11, 17] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_151_151,
    tmoments_151_155,
    tmoments_151_159,
    tmoments_151_164,
    tmoments_151_169,
    tmoments_151_175,
    tmoments_151_183,
    tmoments_151_194]
  decide +kernel

theorem tmoments_152_152 : tripleSums 152 152 4 =
    (-625895212, 48458, 27150) := by
  decide +kernel

theorem tmoments_152_156 : tripleSums 152 156 4 =
    (-634621525, 49114, 30793) := by
  decide +kernel

theorem tmoments_152_160 : tripleSums 152 160 5 =
    (-664247721, 51411, 25027) := by
  decide +kernel

theorem tmoments_152_165 : tripleSums 152 165 6 =
    (-629653457, 48762, 30867) := by
  decide +kernel

theorem tmoments_152_171 : tripleSums 152 171 7 =
    (-540360095, 41866, 40686) := by
  decide +kernel

theorem tmoments_152_178 : tripleSums 152 178 9 =
    (-358730124, 27854, 51658) := by
  decide +kernel

theorem tmoments_152_187 : tripleSums 152 187 17 =
    (-98555426, 9637, 71774) := by
  decide +kernel

theorem tmoments_152_204 : tripleSums 152 204 6 =
    (6654876, 530, 58925) := by
  decide +kernel

theorem moments_3_152 : rangeSums 3 152 1 =
    (-3545408684, 277632, 336880) := by
  refine (rangeSums_three_one 152 58 rfl).trans ?_
  refine (tripleSums_chunks' 152 152 58 [4, 4, 5, 6, 7, 9, 17, 6] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_152_152,
    tmoments_152_156,
    tmoments_152_160,
    tmoments_152_165,
    tmoments_152_171,
    tmoments_152_178,
    tmoments_152_187,
    tmoments_152_204]
  decide +kernel

theorem tmoments_153_153 : tripleSums 153 153 4 =
    (-615552372, 47647, 15464) := by
  decide +kernel

theorem tmoments_153_157 : tripleSums 153 157 5 =
    (-764379657, 59148, 18326) := by
  decide +kernel

theorem tmoments_153_162 : tripleSums 153 162 5 =
    (-620945160, 48069, 18321) := by
  decide +kernel

theorem tmoments_153_167 : tripleSums 153 167 6 =
    (-587155937, 45469, 22942) := by
  decide +kernel

theorem tmoments_153_173 : tripleSums 153 173 7 =
    (-487322973, 37767, 33880) := by
  decide +kernel

theorem tmoments_153_180 : tripleSums 153 180 10 =
    (-299715671, 23312, 45648) := by
  decide +kernel

theorem tmoments_153_190 : tripleSums 153 190 20 =
    (-43497286, 5810, 110100) := by
  decide +kernel

theorem moments_3_153 : rangeSums 3 153 1 =
    (-3418569056, 267222, 264681) := by
  refine (rangeSums_three_one 153 57 rfl).trans ?_
  refine (tripleSums_chunks' 153 153 57 [4, 5, 5, 6, 7, 10, 20] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_153_153,
    tmoments_153_157,
    tmoments_153_162,
    tmoments_153_167,
    tmoments_153_173,
    tmoments_153_180,
    tmoments_153_190]
  decide +kernel

end Goldbach.SieveRange4MeanCert
