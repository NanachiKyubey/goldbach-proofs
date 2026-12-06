import Goldbach.SieveRange3MeanCertAuxCheck01
import Goldbach.SieveRange3MeanCertAuxCheck02
import Goldbach.SieveRange3MeanCertAuxCheck03
import Goldbach.SieveRange3MeanCertAuxCheck04
import Goldbach.SieveRange3MeanCertAuxCheck05
import Goldbach.SieveRange3MeanCertAuxCheck06

namespace Goldbach.SieveRange3MeanCert

open Finset

set_option maxRecDepth 100000

private theorem initialGrid : (List.range' 2208 2209).all
    (fun i => decide (gridValue i = 10^12)) = true := by
  decide +kernel

theorem gridValue_ok : sr3GridOK gridValue := by
  constructor
  · intro i hi
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    exact of_decide_eq_true (rangeCheck initialGrid hlo (by omega))
  · intro i hi
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    have h : gridStep i = true := by
      by_cases hnext : i < 4929
      · exact rangeCheck grid_4417 (by omega) (by omega)
      by_cases hnext : i < 5441
      · exact rangeCheck grid_4929 (by omega) (by omega)
      by_cases hnext : i < 5953
      · exact rangeCheck grid_5441 (by omega) (by omega)
      by_cases hnext : i < 6465
      · exact rangeCheck grid_5953 (by omega) (by omega)
      by_cases hnext : i < 6977
      · exact rangeCheck grid_6465 (by omega) (by omega)
      by_cases hnext : i < 7489
      · exact rangeCheck grid_6977 (by omega) (by omega)
      by_cases hnext : i < 8001
      · exact rangeCheck grid_7489 (by omega) (by omega)
      by_cases hnext : i < 8513
      · exact rangeCheck grid_8001 (by omega) (by omega)
      by_cases hnext : i < 9025
      · exact rangeCheck grid_8513 (by omega) (by omega)
      by_cases hnext : i < 9537
      · exact rangeCheck grid_9025 (by omega) (by omega)
      by_cases hnext : i < 10049
      · exact rangeCheck grid_9537 (by omega) (by omega)
      by_cases hnext : i < 10561
      · exact rangeCheck grid_10049 (by omega) (by omega)
      by_cases hnext : i < 11073
      · exact rangeCheck grid_10561 (by omega) (by omega)
      by_cases hnext : i < 11585
      · exact rangeCheck grid_11073 (by omega) (by omega)
      by_cases hnext : i < 12097
      · exact rangeCheck grid_11585 (by omega) (by omega)
      by_cases hnext : i < 12609
      · exact rangeCheck grid_12097 (by omega) (by omega)
      by_cases hnext : i < 13121
      · exact rangeCheck grid_12609 (by omega) (by omega)
      by_cases hnext : i < 13633
      · exact rangeCheck grid_13121 (by omega) (by omega)
      by_cases hnext : i < 14145
      · exact rangeCheck grid_13633 (by omega) (by omega)
      by_cases hnext : i < 14657
      · exact rangeCheck grid_14145 (by omega) (by omega)
      by_cases hnext : i < 15169
      · exact rangeCheck grid_14657 (by omega) (by omega)
      exact rangeCheck grid_15169 (by omega) (by omega)
    exact of_decide_eq_true h

private theorem sums1 : rangeSums 1 138 411 = (-4802270900643, 126566692) := by
  rw [show (411 : ℕ) = ([411] : List ℕ).sum from rfl, rangeSums_chunks]
  simp only [chunkSums, moments_1_138]
  decide +kernel

private theorem sums2 : rangeSums 2 138 136 = (951562338777, 55071404) := by
  rw [show (136 : ℕ) = ([7, 7, 8, 8, 9, 10, 11, 13, 17, 30, 16] : List ℕ).sum from rfl, rangeSums_chunks]
  simp only [chunkSums, Nat.reduceAdd,
    moments_2_138, moments_2_145, moments_2_152, moments_2_160,
    moments_2_168, moments_2_177, moments_2_187, moments_2_198,
    moments_2_211, moments_2_228, moments_2_258]
  decide +kernel

private theorem sums3 : rangeSums 3 138 45 = (-54113449669, 4347931) := by
  rw [show (45 : ℕ) = ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 5, 16] : List ℕ).sum from rfl, rangeSums_chunks]
  simp only [chunkSums, Nat.reduceAdd,
    moments_3_138, moments_3_139, moments_3_140, moments_3_141,
    moments_3_142, moments_3_143, moments_3_144, moments_3_145,
    moments_3_146, moments_3_147, moments_3_148, moments_3_149,
    moments_3_150, moments_3_151, moments_3_152, moments_3_153,
    moments_3_155, moments_3_157, moments_3_159, moments_3_162,
    moments_3_167]
  decide +kernel

private lemma rangeSums_mid (k lo n : ℕ) :
    ((boxChunk k lo n).map (sr3MidTerm gridValue)).sum = (rangeSums k lo n).1 := rfl

private lemma rangeSums_error (k lo n : ℕ) :
    ((boxChunk k lo n).map sr3ErrorTerm).sum = (rangeSums k lo n).2 := rfl

theorem frozenSums :
    (gridValue 15360 : ℤ) + (sr3MarkBoxes.map (sr3MidTerm gridValue)).sum = 983074972 ∧
    (sr3MarkBoxes.map sr3ErrorTerm).sum = 185986027 := by
  have hEnd : gridValue 15360 = 3905805086507 := by decide +kernel
  have hBoxes : sr3MarkBoxes = boxChunk 1 138 411 ++
      boxChunk 2 138 136 ++ boxChunk 3 138 45 := by
    simp only [sr3MarkBoxes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [hEnd, hBoxes]
  simp only [List.map_append, List.sum_append, rangeSums_mid, rangeSums_error, sums1, sums2, sums3]
  decide +kernel

end Goldbach.SieveRange3MeanCert
