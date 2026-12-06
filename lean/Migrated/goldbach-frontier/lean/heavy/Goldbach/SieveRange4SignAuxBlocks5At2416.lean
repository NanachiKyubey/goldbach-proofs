import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `2416, ..., 2825` of `signBlocks4 5` pass the sign test
(`27` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2416 : signRange4 5 2416 36 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2452 : signRange4 5 2452 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2462 : signRange4 5 2462 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2472 : signRange4 5 2472 27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2499 : signRange4 5 2499 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2509 : signRange4 5 2509 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2525 : signRange4 5 2525 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2535 : signRange4 5 2535 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2545 : signRange4 5 2545 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2555 : signRange4 5 2555 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2565 : signRange4 5 2565 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2575 : signRange4 5 2575 12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2587 : signRange4 5 2587 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2601 : signRange4 5 2601 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2652 : signRange4 5 2652 34 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2686 : signRange4 5 2686 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2700 : signRange4 5 2700 24 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2724 : signRange4 5 2724 12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2736 : signRange4 5 2736 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2746 : signRange4 5 2746 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2762 : signRange4 5 2762 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2772 : signRange4 5 2772 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2782 : signRange4 5 2782 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2792 : signRange4 5 2792 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2802 : signRange4 5 2802 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2812 : signRange4 5 2812 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2416_c2822 : signRange4 5 2822 4 = true := by
  decide +kernel

theorem sign5At2416 : signRange4 5 2416 410 = true := by
  have h1 := sign_join4 5 2416 36 10 sign5At2416_c2416 sign5At2416_c2452
  have h2 := sign_join4 5 2416 46 10 h1 sign5At2416_c2462
  have h3 := sign_join4 5 2416 56 27 h2 sign5At2416_c2472
  have h4 := sign_join4 5 2416 83 10 h3 sign5At2416_c2499
  have h5 := sign_join4 5 2416 93 16 h4 sign5At2416_c2509
  have h6 := sign_join4 5 2416 109 10 h5 sign5At2416_c2525
  have h7 := sign_join4 5 2416 119 10 h6 sign5At2416_c2535
  have h8 := sign_join4 5 2416 129 10 h7 sign5At2416_c2545
  have h9 := sign_join4 5 2416 139 10 h8 sign5At2416_c2555
  have h10 := sign_join4 5 2416 149 10 h9 sign5At2416_c2565
  have h11 := sign_join4 5 2416 159 12 h10 sign5At2416_c2575
  have h12 := sign_join4 5 2416 171 14 h11 sign5At2416_c2587
  have h13 := sign_join4 5 2416 185 51 h12 sign5At2416_c2601
  have h14 := sign_join4 5 2416 236 34 h13 sign5At2416_c2652
  have h15 := sign_join4 5 2416 270 14 h14 sign5At2416_c2686
  have h16 := sign_join4 5 2416 284 24 h15 sign5At2416_c2700
  have h17 := sign_join4 5 2416 308 12 h16 sign5At2416_c2724
  have h18 := sign_join4 5 2416 320 10 h17 sign5At2416_c2736
  have h19 := sign_join4 5 2416 330 16 h18 sign5At2416_c2746
  have h20 := sign_join4 5 2416 346 10 h19 sign5At2416_c2762
  have h21 := sign_join4 5 2416 356 10 h20 sign5At2416_c2772
  have h22 := sign_join4 5 2416 366 10 h21 sign5At2416_c2782
  have h23 := sign_join4 5 2416 376 10 h22 sign5At2416_c2792
  have h24 := sign_join4 5 2416 386 10 h23 sign5At2416_c2802
  have h25 := sign_join4 5 2416 396 10 h24 sign5At2416_c2812
  have h26 := sign_join4 5 2416 406 4 h25 sign5At2416_c2822
  exact h26

end Goldbach.SieveRange4Sign
