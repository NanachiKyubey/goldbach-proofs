import Goldbach.SieveRange4MeanCertAuxFinite

/-! Kernel checks, shard 03: 3 grid chunks and 32 box chunks (14287 boxes).
Generated certificate shard. -/

namespace Goldbach.SieveRange4MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_7649 : (List.range' 7649 512).all gridStep = true := by
  decide +kernel

theorem grid_8161 : (List.range' 8161 512).all gridStep = true := by
  decide +kernel

theorem grid_8673 : (List.range' 8673 512).all gridStep = true := by
  decide +kernel

theorem tmoments_144_144 : tripleSums 144 144 3 =
    (-545929722, 42285, -19848) := by
  decide +kernel

theorem tmoments_144_147 : tripleSums 144 147 3 =
    (-601503027, 46549, 39415) := by
  decide +kernel

theorem tmoments_144_150 : tripleSums 144 150 4 =
    (-676991219, 52406, 54118) := by
  decide +kernel

theorem tmoments_144_154 : tripleSums 144 154 4 =
    (-569172996, 44086, 70720) := by
  decide +kernel

theorem tmoments_144_158 : tripleSums 144 158 4 =
    (-490426419, 38014, 59744) := by
  decide +kernel

theorem tmoments_144_162 : tripleSums 144 162 5 =
    (-507189343, 39337, 51216) := by
  decide +kernel

theorem tmoments_144_167 : tripleSums 144 167 5 =
    (-419153639, 32546, 44204) := by
  decide +kernel

theorem tmoments_144_172 : tripleSums 144 172 6 =
    (-398579263, 31001, 43526) := by
  decide +kernel

theorem tmoments_144_178 : tripleSums 144 178 7 =
    (-297621221, 23341, 23887) := by
  decide +kernel

theorem tmoments_144_185 : tripleSums 144 185 10 =
    (-166488561, 13745, 14679) := by
  decide +kernel

theorem tmoments_144_195 : tripleSums 144 195 19 =
    (34037139, 6434, 16452) := by
  decide +kernel

theorem moments_3_144 : rangeSums 3 144 1 =
    (-4639018271, 369744, 398113) := by
  refine (rangeSums_three_one 144 70 rfl).trans ?_
  refine (tripleSums_chunks' 144 144 70 [3, 3, 4, 4, 4, 5, 5, 6, 7, 10, 19] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_144_144,
    tmoments_144_147,
    tmoments_144_150,
    tmoments_144_154,
    tmoments_144_158,
    tmoments_144_162,
    tmoments_144_167,
    tmoments_144_172,
    tmoments_144_178,
    tmoments_144_185,
    tmoments_144_195]
  decide +kernel

theorem tmoments_145_145 : tripleSums 145 145 3 =
    (-535964269, 41510, 9521) := by
  decide +kernel

theorem tmoments_145_148 : tripleSums 145 148 4 =
    (-761615575, 58933, 18928) := by
  decide +kernel

theorem tmoments_145_152 : tripleSums 145 152 4 =
    (-635471825, 49196, 68307) := by
  decide +kernel

theorem tmoments_145_156 : tripleSums 145 156 4 =
    (-546428524, 42329, 77045) := by
  decide +kernel

theorem tmoments_145_160 : tripleSums 145 160 4 =
    (-461425604, 35758, 60530) := by
  decide +kernel

theorem tmoments_145_164 : tripleSums 145 164 5 =
    (-480876093, 37288, 70681) := by
  decide +kernel

theorem tmoments_145_169 : tripleSums 145 169 6 =
    (-462080674, 35857, 91364) := by
  decide +kernel

theorem tmoments_145_175 : tripleSums 145 175 7 =
    (-377362449, 29332, 90546) := by
  decide +kernel

theorem tmoments_145_182 : tripleSums 145 182 9 =
    (-228411695, 18074, 74117) := by
  decide +kernel

theorem tmoments_145_191 : tripleSums 145 191 18 =
    (-15886714, 8541, 120704) := by
  decide +kernel

theorem tmoments_145_209 : tripleSums 145 209 5 =
    (8427204, 656, 54433) := by
  decide +kernel

theorem moments_3_145 : rangeSums 3 145 1 =
    (-4497096218, 357474, 736176) := by
  refine (rangeSums_three_one 145 69 rfl).trans ?_
  refine (tripleSums_chunks' 145 145 69 [3, 4, 4, 4, 4, 5, 6, 7, 9, 18, 5] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_145_145,
    tmoments_145_148,
    tmoments_145_152,
    tmoments_145_156,
    tmoments_145_160,
    tmoments_145_164,
    tmoments_145_169,
    tmoments_145_175,
    tmoments_145_182,
    tmoments_145_191,
    tmoments_145_209]
  decide +kernel

theorem tmoments_146_146 : tripleSums 146 146 3 =
    (-529174892, 40969, 34680) := by
  decide +kernel

theorem tmoments_146_149 : tripleSums 146 149 4 =
    (-740600796, 57299, 26857) := by
  decide +kernel

theorem tmoments_146_153 : tripleSums 146 153 4 =
    (-628161342, 48625, 76366) := by
  decide +kernel

theorem tmoments_146_157 : tripleSums 146 157 4 =
    (-539895365, 41820, 64895) := by
  decide +kernel

theorem tmoments_146_161 : tripleSums 146 161 5 =
    (-556741480, 43129, 83224) := by
  decide +kernel

theorem tmoments_146_166 : tripleSums 146 166 5 =
    (-454223529, 35228, 89302) := by
  decide +kernel

theorem tmoments_146_171 : tripleSums 146 171 6 =
    (-426488047, 33081, 101468) := by
  decide +kernel

theorem tmoments_146_177 : tripleSums 146 177 7 =
    (-319660171, 24849, 97379) := by
  decide +kernel

theorem tmoments_146_184 : tripleSums 146 184 10 =
    (-180123028, 14495, 106497) := by
  decide +kernel

theorem tmoments_146_194 : tripleSums 146 194 19 =
    (18143186, 6005, 196349) := by
  decide +kernel

theorem moments_3_146 : rangeSums 3 146 1 =
    (-4356925464, 345500, 877017) := by
  refine (rangeSums_three_one 146 67 rfl).trans ?_
  refine (tripleSums_chunks' 146 146 67 [3, 4, 4, 4, 5, 5, 6, 7, 10, 19] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_146_146,
    tmoments_146_149,
    tmoments_146_153,
    tmoments_146_157,
    tmoments_146_161,
    tmoments_146_166,
    tmoments_146_171,
    tmoments_146_177,
    tmoments_146_184,
    tmoments_146_194]
  decide +kernel

end Goldbach.SieveRange4MeanCert
