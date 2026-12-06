import Goldbach.SieveRange4MeanCertAuxFinite

/-! Kernel checks, shard 01: 3 grid chunks and 36 box chunks (13189 boxes).
Generated certificate shard. -/

namespace Goldbach.SieveRange4MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_4577 : (List.range' 4577 512).all gridStep = true := by
  decide +kernel

theorem grid_5089 : (List.range' 5089 512).all gridStep = true := by
  decide +kernel

theorem grid_5601 : (List.range' 5601 512).all gridStep = true := by
  decide +kernel

theorem moments_1_143 : rangeSums 1 143 429 =
    (-4846381028171, 128056199, 0) := by
  decide +kernel

theorem moments_2_143 : rangeSums 2 143 1 =
    (23625622259, 1234715, 31972942) := by
  decide +kernel

theorem moments_2_144 : rangeSums 2 144 1 =
    (23173997670, 1211467, 34589373) := by
  decide +kernel

theorem moments_2_145 : rangeSums 2 145 1 =
    (22740098416, 1189134, 36492501) := by
  decide +kernel

theorem moments_2_146 : rangeSums 2 146 1 =
    (22321912325, 1167607, 37698442) := by
  decide +kernel

theorem moments_2_147 : rangeSums 2 147 1 =
    (21917245858, 1146781, 38210329) := by
  decide +kernel

theorem moments_2_148 : rangeSums 2 148 1 =
    (21524071580, 1126543, 38043615) := by
  decide +kernel

theorem moments_2_149 : rangeSums 2 149 1 =
    (21035786513, 1101436, 37879547) := by
  decide +kernel

theorem moments_2_150 : rangeSums 2 150 1 =
    (20578496786, 1077935, 37718074) := by
  decide +kernel

theorem moments_2_151 : rangeSums 2 151 1 =
    (20150914588, 1055937, 37559148) := by
  decide +kernel

theorem moments_2_152 : rangeSums 2 152 1 =
    (19751589750, 1035400, 37402723) := by
  decide +kernel

theorem moments_2_153 : rangeSums 2 153 1 =
    (19379261784, 1016244, 37248752) := by
  decide +kernel

theorem moments_2_154 : rangeSums 2 154 1 =
    (18985319480, 995996, 37097192) := by
  decide +kernel

theorem moments_2_155 : rangeSums 2 155 1 =
    (18572734652, 974785, 36947999) := by
  decide +kernel

theorem moments_2_156 : rangeSums 2 156 1 =
    (18186585642, 954938, 36801130) := by
  decide +kernel

theorem moments_2_157 : rangeSums 2 157 1 =
    (17824204733, 936300, 36656545) := by
  decide +kernel

theorem moments_2_158 : rangeSums 2 158 2 =
    (34642949188, 1820889, 72888272) := by
  decide +kernel

theorem moments_2_160 : rangeSums 2 160 2 =
    (33121716694, 1742710, 72336356) := by
  decide +kernel

theorem moments_2_162 : rangeSums 2 162 2 =
    (31687498393, 1669017, 71801334) := by
  decide +kernel

theorem moments_2_164 : rangeSums 2 164 2 =
    (30402855099, 1603507, 71282645) := by
  decide +kernel

theorem moments_2_166 : rangeSums 2 166 2 =
    (29038600618, 1533630, 70779751) := by
  decide +kernel

theorem moments_2_168 : rangeSums 2 168 2 =
    (27787232096, 1470073, 70292147) := by
  decide +kernel

theorem moments_2_170 : rangeSums 2 170 2 =
    (26614726977, 1410213, 69819344) := by
  decide +kernel

theorem moments_2_172 : rangeSums 2 172 2 =
    (25341141122, 1344867, 69360885) := by
  decide +kernel

theorem moments_2_174 : rangeSums 2 174 2 =
    (24214065315, 1287144, 68916328) := by
  decide +kernel

theorem moments_2_176 : rangeSums 2 176 2 =
    (22713935499, 1210575, 68485258) := by
  decide +kernel

theorem moments_2_178 : rangeSums 2 178 2 =
    (20853592369, 1115419, 68067276) := by
  decide +kernel

theorem moments_2_180 : rangeSums 2 180 2 =
    (19146876868, 1029118, 67661999) := by
  decide +kernel

theorem moments_2_182 : rangeSums 2 182 2 =
    (17412218992, 941297, 67269069) := by
  decide +kernel

theorem moments_2_184 : rangeSums 2 184 2 =
    (15762386996, 857143, 66888140) := by
  decide +kernel

theorem moments_2_186 : rangeSums 2 186 2 =
    (14266304559, 781519, 66518881) := by
  decide +kernel

theorem moments_2_188 : rangeSums 2 188 2 =
    (12922745803, 712951, 66160976) := by
  decide +kernel

theorem moments_2_190 : rangeSums 2 190 2 =
    (11724288130, 655478, 65814129) := by
  decide +kernel

theorem moments_2_192 : rangeSums 2 192 2 =
    (10655817338, 613404, 65478051) := by
  decide +kernel

theorem moments_2_194 : rangeSums 2 194 2 =
    (9661095019, 584903, 65152467) := by
  decide +kernel

theorem moments_2_196 : rangeSums 2 196 2 =
    (8807741767, 565079, 64837118) := by
  decide +kernel

end Goldbach.SieveRange4MeanCert
