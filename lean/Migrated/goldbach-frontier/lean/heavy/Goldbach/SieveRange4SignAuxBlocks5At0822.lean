import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `822, ..., 1603` of `signBlocks4 5` pass the sign test
(`33` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c0822 : signRange4 5 822 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c0838 : signRange4 5 838 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c0854 : signRange4 5 854 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c0870 : signRange4 5 870 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c0887 : signRange4 5 887 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c0903 : signRange4 5 903 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c0923 : signRange4 5 923 37 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c0960 : signRange4 5 960 72 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1032 : signRange4 5 1032 54 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1086 : signRange4 5 1086 41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1127 : signRange4 5 1127 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1143 : signRange4 5 1143 31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1174 : signRange4 5 1174 19 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1193 : signRange4 5 1193 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1209 : signRange4 5 1209 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1225 : signRange4 5 1225 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1241 : signRange4 5 1241 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1258 : signRange4 5 1258 19 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1277 : signRange4 5 1277 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1328 : signRange4 5 1328 19 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1347 : signRange4 5 1347 38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1385 : signRange4 5 1385 25 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1410 : signRange4 5 1410 18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1428 : signRange4 5 1428 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1445 : signRange4 5 1445 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1461 : signRange4 5 1461 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1477 : signRange4 5 1477 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1493 : signRange4 5 1493 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1509 : signRange4 5 1509 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1526 : signRange4 5 1526 31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1557 : signRange4 5 1557 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1573 : signRange4 5 1573 21 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0822_c1594 : signRange4 5 1594 10 = true := by
  decide +kernel

theorem sign5At0822 : signRange4 5 822 782 = true := by
  have h1 := sign_join4 5 822 16 16 sign5At0822_c0822 sign5At0822_c0838
  have h2 := sign_join4 5 822 32 16 h1 sign5At0822_c0854
  have h3 := sign_join4 5 822 48 17 h2 sign5At0822_c0870
  have h4 := sign_join4 5 822 65 16 h3 sign5At0822_c0887
  have h5 := sign_join4 5 822 81 20 h4 sign5At0822_c0903
  have h6 := sign_join4 5 822 101 37 h5 sign5At0822_c0923
  have h7 := sign_join4 5 822 138 72 h6 sign5At0822_c0960
  have h8 := sign_join4 5 822 210 54 h7 sign5At0822_c1032
  have h9 := sign_join4 5 822 264 41 h8 sign5At0822_c1086
  have h10 := sign_join4 5 822 305 16 h9 sign5At0822_c1127
  have h11 := sign_join4 5 822 321 31 h10 sign5At0822_c1143
  have h12 := sign_join4 5 822 352 19 h11 sign5At0822_c1174
  have h13 := sign_join4 5 822 371 16 h12 sign5At0822_c1193
  have h14 := sign_join4 5 822 387 16 h13 sign5At0822_c1209
  have h15 := sign_join4 5 822 403 16 h14 sign5At0822_c1225
  have h16 := sign_join4 5 822 419 17 h15 sign5At0822_c1241
  have h17 := sign_join4 5 822 436 19 h16 sign5At0822_c1258
  have h18 := sign_join4 5 822 455 51 h17 sign5At0822_c1277
  have h19 := sign_join4 5 822 506 19 h18 sign5At0822_c1328
  have h20 := sign_join4 5 822 525 38 h19 sign5At0822_c1347
  have h21 := sign_join4 5 822 563 25 h20 sign5At0822_c1385
  have h22 := sign_join4 5 822 588 18 h21 sign5At0822_c1410
  have h23 := sign_join4 5 822 606 17 h22 sign5At0822_c1428
  have h24 := sign_join4 5 822 623 16 h23 sign5At0822_c1445
  have h25 := sign_join4 5 822 639 16 h24 sign5At0822_c1461
  have h26 := sign_join4 5 822 655 16 h25 sign5At0822_c1477
  have h27 := sign_join4 5 822 671 16 h26 sign5At0822_c1493
  have h28 := sign_join4 5 822 687 17 h27 sign5At0822_c1509
  have h29 := sign_join4 5 822 704 31 h28 sign5At0822_c1526
  have h30 := sign_join4 5 822 735 16 h29 sign5At0822_c1557
  have h31 := sign_join4 5 822 751 21 h30 sign5At0822_c1573
  have h32 := sign_join4 5 822 772 10 h31 sign5At0822_c1594
  exact h32

end Goldbach.SieveRange4Sign
