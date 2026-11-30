import GBLinnikSelbergPackedGridSlim
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergCountGSlim
theorem count_G18000 : (phiStarSet 18000).card = 7296 ∧ Gint scale 18000 = 8382847589257 := by
  constructor
  · rw [← batch_cnt, ← batchVector_get (by decide : 1 ≤ 18000) 0 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix18000]
    decide +kernel
  · rw [← batch_G, ← batchVector_get (by decide : 1 ≤ 18000) 1 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix18000]
    decide +kernel
theorem count_G24000 : (phiStarSet 24000).card = 9731 ∧ Gint scale 24000 = 8601227531424 := by
  constructor
  · rw [← batch_cnt, ← batchVector_get (by decide : 1 ≤ 24000) 0 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix24000]
    decide +kernel
  · rw [← batch_G, ← batchVector_get (by decide : 1 ≤ 24000) 1 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix24000]
    decide +kernel
theorem count_G32000 : (phiStarSet 32000).card = 12967 ∧ Gint scale 32000 = 8818792744507 := by
  constructor
  · rw [← batch_cnt, ← batchVector_get (by decide : 1 ≤ 32000) 0 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix32000]
    decide +kernel
  · rw [← batch_G, ← batchVector_get (by decide : 1 ≤ 32000) 1 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix32000]
    decide +kernel
theorem count_G44000 : (phiStarSet 44000).card = 17834 ∧ Gint scale 44000 = 9060168807462 := by
  constructor
  · rw [← batch_cnt, ← batchVector_get (by decide : 1 ≤ 44000) 0 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix44000]
    decide +kernel
  · rw [← batch_G, ← batchVector_get (by decide : 1 ≤ 44000) 1 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix44000]
    decide +kernel
theorem count_G60000 : (phiStarSet 60000).card = 24312 ∧ Gint scale 60000 = 9294695131859 := by
  constructor
  · rw [← batch_cnt, ← batchVector_get (by decide : 1 ≤ 60000) 0 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix60000]
    decide +kernel
  · rw [← batch_G, ← batchVector_get (by decide : 1 ≤ 60000) 1 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix60000]
    decide +kernel
theorem count_G90000 : (phiStarSet 90000).card = 36472 ∧ Gint scale 90000 = 9602023685943 := by
  constructor
  · rw [← batch_cnt, ← batchVector_get (by decide : 1 ≤ 90000) 0 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix90000]
    decide +kernel
  · rw [← batch_G, ← batchVector_get (by decide : 1 ≤ 90000) 1 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix90000]
    decide +kernel
theorem count_G140000 : (phiStarSet 140000).card = 56741 ∧ Gint scale 140000 = 9936831021516 := by
  constructor
  · rw [← batch_cnt, ← batchVector_get (by decide : 1 ≤ 140000) 0 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix140000]
    decide +kernel
  · rw [← batch_G, ← batchVector_get (by decide : 1 ≤ 140000) 1 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix140000]
    decide +kernel
theorem count_G220000 : (phiStarSet 220000).card = 89157 ∧ Gint scale 220000 = 10279065295805 := by
  constructor
  · rw [← batch_cnt, ← batchVector_get (by decide : 1 ≤ 220000) 0 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix220000]
    decide +kernel
  · rw [← batch_G, ← batchVector_get (by decide : 1 ≤ 220000) 1 (by decide), GBLinnikSelbergPackedGridSlim.selbergPrefix220000]
    decide +kernel
#print axioms count_G220000
end GBLinnikSelbergCountGSlim
