import Goldbach.SieveRange4MeanCertAuxFinite

/-! Kernel checks, shard 07: 3 grid chunks and 31 box chunks (13308 boxes).
Generated certificate shard. -/

namespace Goldbach.SieveRange4MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_13793 : (List.range' 13793 512).all gridStep = true := by
  decide +kernel

theorem grid_14305 : (List.range' 14305 512).all gridStep = true := by
  decide +kernel

theorem grid_14817 : (List.range' 14817 512).all gridStep = true := by
  decide +kernel

theorem tmoments_159_159 : tripleSums 159 159 5 =
    (-665337684, 51487, 253) := by
  decide +kernel

theorem tmoments_159_164 : tripleSums 159 164 6 =
    (-721846768, 55851, 3946) := by
  decide +kernel

theorem tmoments_159_170 : tripleSums 159 170 7 =
    (-638068518, 49370, 6277) := by
  decide +kernel

theorem tmoments_159_177 : tripleSums 159 177 10 =
    (-456032389, 35333, 11032) := by
  decide +kernel

theorem tmoments_159_187 : tripleSums 159 187 20 =
    (-92510773, 7668, 82394) := by
  decide +kernel

theorem moments_3_159 : rangeSums 3 159 1 =
    (-2573796132, 199709, 103902) := by
  refine (rangeSums_three_one 159 48 rfl).trans ?_
  refine (tripleSums_chunks' 159 159 48 [5, 6, 7, 10, 20] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_159_159,
    tmoments_159_164,
    tmoments_159_170,
    tmoments_159_177,
    tmoments_159_187]
  decide +kernel

theorem tmoments_160_160 : tripleSums 160 160 5 =
    (-639714831, 49511, 1495) := by
  decide +kernel

theorem tmoments_160_165 : tripleSums 160 165 6 =
    (-693968644, 53683, 4280) := by
  decide +kernel

theorem tmoments_160_171 : tripleSums 160 171 8 =
    (-672198812, 52011, 4184) := by
  decide +kernel

theorem tmoments_160_179 : tripleSums 160 179 11 =
    (-365703594, 28378, 15597) := by
  decide +kernel

theorem tmoments_160_190 : tripleSums 160 190 16 =
    (-45610650, 3862, 70280) := by
  decide +kernel

theorem moments_3_160 : rangeSums 3 160 1 =
    (-2417196531, 187445, 95836) := by
  refine (rangeSums_three_one 160 46 rfl).trans ?_
  refine (tripleSums_chunks' 160 160 46 [5, 6, 8, 11, 16] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_160_160,
    tmoments_160_165,
    tmoments_160_171,
    tmoments_160_179,
    tmoments_160_190]
  decide +kernel

theorem tmoments_161_161 : tripleSums 161 161 6 =
    (-739222553, 57194, 3974) := by
  decide +kernel

theorem tmoments_161_167 : tripleSums 161 167 7 =
    (-732412381, 56667, 4178) := by
  decide +kernel

theorem tmoments_161_174 : tripleSums 161 174 9 =
    (-588063150, 45518, 2266) := by
  decide +kernel

theorem tmoments_161_183 : tripleSums 161 183 18 =
    (-208499725, 16325, 52653) := by
  decide +kernel

theorem tmoments_161_201 : tripleSums 161 201 5 =
    (256617, 69, 25226) := by
  decide +kernel

theorem moments_3_161 : rangeSums 3 161 1 =
    (-2267941192, 175773, 88297) := by
  refine (rangeSums_three_one 161 45 rfl).trans ?_
  refine (tripleSums_chunks' 161 161 45 [6, 7, 9, 18, 5] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_161_161,
    tmoments_161_167,
    tmoments_161_174,
    tmoments_161_183,
    tmoments_161_201]
  decide +kernel

theorem tmoments_162_162 : tripleSums 162 162 6 =
    (-712681842, 55148, 4958) := by
  decide +kernel

theorem tmoments_162_168 : tripleSums 162 168 7 =
    (-704440438, 54482, 1667) := by
  decide +kernel

theorem tmoments_162_175 : tripleSums 162 175 10 =
    (-568009018, 43955, 4051) := by
  decide +kernel

theorem tmoments_162_185 : tripleSums 162 185 20 =
    (-139711741, 11012, 70608) := by
  decide +kernel

theorem moments_3_162 : rangeSums 3 162 1 =
    (-2124843039, 164597, 81284) := by
  refine (rangeSums_three_one 162 43 rfl).trans ?_
  refine (tripleSums_chunks' 162 162 43 [6, 7, 10, 20] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_162_162,
    tmoments_162_168,
    tmoments_162_175,
    tmoments_162_185]
  decide +kernel

theorem tmoments_163_163 : tripleSums 163 163 6 =
    (-687726494, 53207, 3209) := by
  decide +kernel

theorem tmoments_163_169 : tripleSums 163 169 8 =
    (-754603885, 58363, -619) := by
  decide +kernel

theorem tmoments_163_177 : tripleSums 163 177 11 =
    (-473060145, 36643, 9180) := by
  decide +kernel

theorem tmoments_163_188 : tripleSums 163 188 17 =
    (-71604664, 5667, 60351) := by
  decide +kernel

theorem moments_3_163 : rangeSums 3 163 1 =
    (-1986995188, 153880, 72121) := by
  refine (rangeSums_three_one 163 42 rfl).trans ?_
  refine (tripleSums_chunks' 163 163 42 [6, 8, 11, 17] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_163_163,
    tmoments_163_169,
    tmoments_163_177,
    tmoments_163_188]
  decide +kernel

theorem tmoments_164_164 : tripleSums 164 164 6 =
    (-664032818, 51376, 427) := by
  decide +kernel

theorem tmoments_164_170 : tripleSums 164 170 8 =
    (-717770821, 55521, -1769) := by
  decide +kernel

theorem tmoments_164_178 : tripleSums 164 178 12 =
    (-429136691, 33263, 13868) := by
  decide +kernel

theorem tmoments_164_190 : tripleSums 164 190 14 =
    (-42712856, 3384, 50535) := by
  decide +kernel

theorem moments_3_164 : rangeSums 3 164 1 =
    (-1853653186, 143544, 63061) := by
  refine (rangeSums_three_one 164 40 rfl).trans ?_
  refine (tripleSums_chunks' 164 164 40 [6, 8, 12, 14] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_164_164,
    tmoments_164_170,
    tmoments_164_178,
    tmoments_164_190]
  decide +kernel

theorem tmoments_165_165 : tripleSums 165 165 7 =
    (-740107231, 57254, -873) := by
  decide +kernel

theorem tmoments_165_172 : tripleSums 165 172 9 =
    (-686164489, 53061, -834) := by
  decide +kernel

theorem tmoments_165_181 : tripleSums 165 181 18 =
    (-292075139, 22696, 42888) := by
  decide +kernel

theorem tmoments_165_199 : tripleSums 165 199 5 =
    (-1103729, 95, 16811) := by
  decide +kernel

theorem moments_3_165 : rangeSums 3 165 1 =
    (-1719450588, 133106, 57992) := by
  refine (rangeSums_three_one 165 39 rfl).trans ?_
  refine (tripleSums_chunks' 165 165 39 [7, 9, 18, 5] rfl).trans ?_
  simp only [tripleChunkSums, Nat.reduceAdd,
    tmoments_165_165,
    tmoments_165_172,
    tmoments_165_181,
    tmoments_165_199]
  decide +kernel

end Goldbach.SieveRange4MeanCert
