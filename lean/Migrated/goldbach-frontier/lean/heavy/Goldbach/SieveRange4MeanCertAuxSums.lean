import Goldbach.SieveRange4MeanCertAuxCheck01
import Goldbach.SieveRange4MeanCertAuxCheck02
import Goldbach.SieveRange4MeanCertAuxCheck03
import Goldbach.SieveRange4MeanCertAuxCheck04
import Goldbach.SieveRange4MeanCertAuxCheck05
import Goldbach.SieveRange4MeanCertAuxCheck06
import Goldbach.SieveRange4MeanCertAuxCheck07
import Goldbach.SieveRange4MeanCertAuxCheck08

namespace Goldbach.SieveRange4MeanCert

open Finset

set_option maxRecDepth 100000

private theorem initialGrid : (List.range' 2288 2289).all
    (fun i => decide (gridValue i = 10^12)) = true := by
  decide +kernel

/-- The density witness satisfies the frozen recurrence `sr4GridOK`. -/
theorem gridValue_ok : sr4GridOK gridValue := by
  constructor
  · intro i hi
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    exact of_decide_eq_true (rangeCheck initialGrid hlo (by omega))
  · intro i hi
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    have h : gridStep i = true := by
      by_cases hnext : i < 5089
      · exact rangeCheck grid_4577 (by omega) (by omega)
      by_cases hnext : i < 5601
      · exact rangeCheck grid_5089 (by omega) (by omega)
      by_cases hnext : i < 6113
      · exact rangeCheck grid_5601 (by omega) (by omega)
      by_cases hnext : i < 6625
      · exact rangeCheck grid_6113 (by omega) (by omega)
      by_cases hnext : i < 7137
      · exact rangeCheck grid_6625 (by omega) (by omega)
      by_cases hnext : i < 7649
      · exact rangeCheck grid_7137 (by omega) (by omega)
      by_cases hnext : i < 8161
      · exact rangeCheck grid_7649 (by omega) (by omega)
      by_cases hnext : i < 8673
      · exact rangeCheck grid_8161 (by omega) (by omega)
      by_cases hnext : i < 9185
      · exact rangeCheck grid_8673 (by omega) (by omega)
      by_cases hnext : i < 9697
      · exact rangeCheck grid_9185 (by omega) (by omega)
      by_cases hnext : i < 10209
      · exact rangeCheck grid_9697 (by omega) (by omega)
      by_cases hnext : i < 10721
      · exact rangeCheck grid_10209 (by omega) (by omega)
      by_cases hnext : i < 11233
      · exact rangeCheck grid_10721 (by omega) (by omega)
      by_cases hnext : i < 11745
      · exact rangeCheck grid_11233 (by omega) (by omega)
      by_cases hnext : i < 12257
      · exact rangeCheck grid_11745 (by omega) (by omega)
      by_cases hnext : i < 12769
      · exact rangeCheck grid_12257 (by omega) (by omega)
      by_cases hnext : i < 13281
      · exact rangeCheck grid_12769 (by omega) (by omega)
      by_cases hnext : i < 13793
      · exact rangeCheck grid_13281 (by omega) (by omega)
      by_cases hnext : i < 14305
      · exact rangeCheck grid_13793 (by omega) (by omega)
      by_cases hnext : i < 14817
      · exact rangeCheck grid_14305 (by omega) (by omega)
      by_cases hnext : i < 15329
      · exact rangeCheck grid_14817 (by omega) (by omega)
      by_cases hnext : i < 15841
      · exact rangeCheck grid_15329 (by omega) (by omega)
      exact rangeCheck grid_15841 (by omega) (by omega)
    exact of_decide_eq_true h

private theorem sums1 : rangeSums 1 143 429 = (-4846381028171, 128056199, 0) := by
  refine (rangeSums_chunks' 1 143 429 [429] (by decide +kernel)).trans ?_
  simp only [chunkSums, moments_1_143]
  decide +kernel

private theorem sums2 : rangeSums 2 143 143 = (1000494074312, 54047575, 4586631111) := by
  refine (rangeSums_chunks' 2 143 143 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6, 7, 10, 20] (by decide +kernel)).trans ?_
  simp only [chunkSums, Nat.reduceAdd,
    moments_2_143,
    moments_2_144,
    moments_2_145,
    moments_2_146,
    moments_2_147,
    moments_2_148,
    moments_2_149,
    moments_2_150,
    moments_2_151,
    moments_2_152,
    moments_2_153,
    moments_2_154,
    moments_2_155,
    moments_2_156,
    moments_2_157,
    moments_2_158,
    moments_2_160,
    moments_2_162,
    moments_2_164,
    moments_2_166,
    moments_2_168,
    moments_2_170,
    moments_2_172,
    moments_2_174,
    moments_2_176,
    moments_2_178,
    moments_2_180,
    moments_2_182,
    moments_2_184,
    moments_2_186,
    moments_2_188,
    moments_2_190,
    moments_2_192,
    moments_2_194,
    moments_2_196,
    moments_2_198,
    moments_2_200,
    moments_2_203,
    moments_2_206,
    moments_2_209,
    moments_2_212,
    moments_2_215,
    moments_2_218,
    moments_2_221,
    moments_2_225,
    moments_2_229,
    moments_2_233,
    moments_2_238,
    moments_2_243,
    moments_2_249,
    moments_2_256,
    moments_2_266]
  decide +kernel

private theorem sums3 : rangeSums 3 143 48 = (-87810909214, 6878381, 8385047) := by
  refine (rangeSums_chunks' 3 143 48 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6] (by decide +kernel)).trans ?_
  simp only [chunkSums, Nat.reduceAdd,
    moments_3_143,
    moments_3_144,
    moments_3_145,
    moments_3_146,
    moments_3_147,
    moments_3_148,
    moments_3_149,
    moments_3_150,
    moments_3_151,
    moments_3_152,
    moments_3_153,
    moments_3_154,
    moments_3_155,
    moments_3_156,
    moments_3_157,
    moments_3_158,
    moments_3_159,
    moments_3_160,
    moments_3_161,
    moments_3_162,
    moments_3_163,
    moments_3_164,
    moments_3_165,
    moments_3_166,
    moments_3_167,
    moments_3_168,
    moments_3_169,
    moments_3_170,
    moments_3_171,
    moments_3_172,
    moments_3_173,
    moments_3_174,
    moments_3_175,
    moments_3_176,
    moments_3_177,
    moments_3_178,
    moments_3_179,
    moments_3_180,
    moments_3_182,
    moments_3_185]
  decide +kernel

private lemma rangeSums_mid (k lo n : ℕ) :
    (((boxChunk k lo n).filter sr4CubeBox).map (sr4MidTerm gridValue)).sum = (rangeSums k lo n).1 := rfl

private lemma rangeSums_error (k lo n : ℕ) :
    (((boxChunk k lo n).filter sr4CubeBox).map sr4ErrorTerm).sum = (rangeSums k lo n).2.1 := rfl

private lemma rangeSums_simplex (k lo n : ℕ) :
    (((boxChunk k lo n).filter sr4SimplexBox).map (sr4SimplexTerm gridValue)).sum =
      (rangeSums k lo n).2.2 := rfl

/-- The three certified integers `MID`, `ERR`, `SIMP`. -/
theorem frozenSums :
    (gridValue 16016 : ℤ) + ((sr4MarkBoxes.filter sr4CubeBox).map (sr4MidTerm gridValue)).sum =
      -3481486783 ∧
    ((sr4MarkBoxes.filter sr4CubeBox).map sr4ErrorTerm).sum = 188982155 ∧
    ((sr4MarkBoxes.filter sr4SimplexBox).map (sr4SimplexTerm gridValue)).sum = 4595016158 := by
  have hEnd : gridValue 16016 = 3930216376290 := by decide +kernel
  have hBoxes : sr4MarkBoxes =
      boxChunk 1 143 429 ++ (boxChunk 2 143 143 ++ boxChunk 3 143 48) := by
    simp only [sr4MarkBoxes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [hEnd, hBoxes]
  simp only [List.filter_append, List.map_append, List.sum_append, rangeSums_mid, rangeSums_error,
    rangeSums_simplex, sums1, sums2, sums3]
  decide +kernel

end Goldbach.SieveRange4MeanCert

namespace Goldbach

open SieveRange4MeanCert

/-- The frozen interface `sr4_midpoint_certificate`, with the kernel-checked witness. -/
theorem sr4_midpoint_certificate_of : sr4_midpoint_certificate :=
  ⟨gridValue, gridValue_ok, frozenSums.1.ge, frozenSums.2.1.le, frozenSums.2.2.ge⟩

end Goldbach
