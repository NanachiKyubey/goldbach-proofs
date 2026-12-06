import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `1604, ..., 2415` of `signBlocks4 5` pass the sign test
(`32` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1604 : signRange4 5 1604 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1620 : signRange4 5 1620 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1636 : signRange4 5 1636 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1652 : signRange4 5 1652 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1668 : signRange4 5 1668 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1684 : signRange4 5 1684 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1700 : signRange4 5 1700 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1716 : signRange4 5 1716 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1732 : signRange4 5 1732 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1748 : signRange4 5 1748 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1764 : signRange4 5 1764 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1780 : signRange4 5 1780 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1796 : signRange4 5 1796 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1812 : signRange4 5 1812 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1828 : signRange4 5 1828 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1844 : signRange4 5 1844 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1860 : signRange4 5 1860 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1876 : signRange4 5 1876 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1892 : signRange4 5 1892 80 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c1972 : signRange4 5 1972 68 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2040 : signRange4 5 2040 56 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2096 : signRange4 5 2096 35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2131 : signRange4 5 2131 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2147 : signRange4 5 2147 22 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2169 : signRange4 5 2169 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2185 : signRange4 5 2185 19 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2204 : signRange4 5 2204 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2220 : signRange4 5 2220 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2237 : signRange4 5 2237 18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2255 : signRange4 5 2255 19 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2274 : signRange4 5 2274 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1604_c2358 : signRange4 5 2358 58 = true := by
  decide +kernel

theorem sign5At1604 : signRange4 5 1604 812 = true := by
  have h1 := sign_join4 5 1604 16 16 sign5At1604_c1604 sign5At1604_c1620
  have h2 := sign_join4 5 1604 32 16 h1 sign5At1604_c1636
  have h3 := sign_join4 5 1604 48 16 h2 sign5At1604_c1652
  have h4 := sign_join4 5 1604 64 16 h3 sign5At1604_c1668
  have h5 := sign_join4 5 1604 80 16 h4 sign5At1604_c1684
  have h6 := sign_join4 5 1604 96 16 h5 sign5At1604_c1700
  have h7 := sign_join4 5 1604 112 16 h6 sign5At1604_c1716
  have h8 := sign_join4 5 1604 128 16 h7 sign5At1604_c1732
  have h9 := sign_join4 5 1604 144 16 h8 sign5At1604_c1748
  have h10 := sign_join4 5 1604 160 16 h9 sign5At1604_c1764
  have h11 := sign_join4 5 1604 176 16 h10 sign5At1604_c1780
  have h12 := sign_join4 5 1604 192 16 h11 sign5At1604_c1796
  have h13 := sign_join4 5 1604 208 16 h12 sign5At1604_c1812
  have h14 := sign_join4 5 1604 224 16 h13 sign5At1604_c1828
  have h15 := sign_join4 5 1604 240 16 h14 sign5At1604_c1844
  have h16 := sign_join4 5 1604 256 16 h15 sign5At1604_c1860
  have h17 := sign_join4 5 1604 272 16 h16 sign5At1604_c1876
  have h18 := sign_join4 5 1604 288 80 h17 sign5At1604_c1892
  have h19 := sign_join4 5 1604 368 68 h18 sign5At1604_c1972
  have h20 := sign_join4 5 1604 436 56 h19 sign5At1604_c2040
  have h21 := sign_join4 5 1604 492 35 h20 sign5At1604_c2096
  have h22 := sign_join4 5 1604 527 16 h21 sign5At1604_c2131
  have h23 := sign_join4 5 1604 543 22 h22 sign5At1604_c2147
  have h24 := sign_join4 5 1604 565 16 h23 sign5At1604_c2169
  have h25 := sign_join4 5 1604 581 19 h24 sign5At1604_c2185
  have h26 := sign_join4 5 1604 600 16 h25 sign5At1604_c2204
  have h27 := sign_join4 5 1604 616 17 h26 sign5At1604_c2220
  have h28 := sign_join4 5 1604 633 18 h27 sign5At1604_c2237
  have h29 := sign_join4 5 1604 651 19 h28 sign5At1604_c2255
  have h30 := sign_join4 5 1604 670 84 h29 sign5At1604_c2274
  have h31 := sign_join4 5 1604 754 58 h30 sign5At1604_c2358
  exact h31

end Goldbach.SieveRange4Sign
