import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `3116, ..., 3625` of `signBlocks4 5` pass the sign test
(`27` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3116 : signRange4 5 3116 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3126 : signRange4 5 3126 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3136 : signRange4 5 3136 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3146 : signRange4 5 3146 60 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3206 : signRange4 5 3206 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3257 : signRange4 5 3257 38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3295 : signRange4 5 3295 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3306 : signRange4 5 3306 29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3335 : signRange4 5 3335 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3345 : signRange4 5 3345 18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3363 : signRange4 5 3363 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3373 : signRange4 5 3373 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3383 : signRange4 5 3383 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3396 : signRange4 5 3396 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3406 : signRange4 5 3406 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3416 : signRange4 5 3416 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3426 : signRange4 5 3426 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3473 : signRange4 5 3473 41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3514 : signRange4 5 3514 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3524 : signRange4 5 3524 29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3553 : signRange4 5 3553 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3567 : signRange4 5 3567 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3580 : signRange4 5 3580 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3590 : signRange4 5 3590 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3600 : signRange4 5 3600 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3610 : signRange4 5 3610 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3116_c3620 : signRange4 5 3620 6 = true := by
  decide +kernel

theorem sign5At3116 : signRange4 5 3116 510 = true := by
  have h1 := sign_join4 5 3116 10 10 sign5At3116_c3116 sign5At3116_c3126
  have h2 := sign_join4 5 3116 20 10 h1 sign5At3116_c3136
  have h3 := sign_join4 5 3116 30 60 h2 sign5At3116_c3146
  have h4 := sign_join4 5 3116 90 51 h3 sign5At3116_c3206
  have h5 := sign_join4 5 3116 141 38 h4 sign5At3116_c3257
  have h6 := sign_join4 5 3116 179 11 h5 sign5At3116_c3295
  have h7 := sign_join4 5 3116 190 29 h6 sign5At3116_c3306
  have h8 := sign_join4 5 3116 219 10 h7 sign5At3116_c3335
  have h9 := sign_join4 5 3116 229 18 h8 sign5At3116_c3345
  have h10 := sign_join4 5 3116 247 10 h9 sign5At3116_c3363
  have h11 := sign_join4 5 3116 257 10 h10 sign5At3116_c3373
  have h12 := sign_join4 5 3116 267 13 h11 sign5At3116_c3383
  have h13 := sign_join4 5 3116 280 10 h12 sign5At3116_c3396
  have h14 := sign_join4 5 3116 290 10 h13 sign5At3116_c3406
  have h15 := sign_join4 5 3116 300 10 h14 sign5At3116_c3416
  have h16 := sign_join4 5 3116 310 47 h15 sign5At3116_c3426
  have h17 := sign_join4 5 3116 357 41 h16 sign5At3116_c3473
  have h18 := sign_join4 5 3116 398 10 h17 sign5At3116_c3514
  have h19 := sign_join4 5 3116 408 29 h18 sign5At3116_c3524
  have h20 := sign_join4 5 3116 437 14 h19 sign5At3116_c3553
  have h21 := sign_join4 5 3116 451 13 h20 sign5At3116_c3567
  have h22 := sign_join4 5 3116 464 10 h21 sign5At3116_c3580
  have h23 := sign_join4 5 3116 474 10 h22 sign5At3116_c3590
  have h24 := sign_join4 5 3116 484 10 h23 sign5At3116_c3600
  have h25 := sign_join4 5 3116 494 10 h24 sign5At3116_c3610
  have h26 := sign_join4 5 3116 504 6 h25 sign5At3116_c3620
  exact h26

end Goldbach.SieveRange4Sign
