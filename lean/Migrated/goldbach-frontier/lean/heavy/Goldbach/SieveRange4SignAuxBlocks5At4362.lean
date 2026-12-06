import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `4362, ..., 4627` of `signBlocks4 5` pass the sign test
(`25` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4362 : signRange4 5 4362 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4382 : signRange4 5 4382 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4392 : signRange4 5 4392 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4403 : signRange4 5 4403 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4413 : signRange4 5 4413 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4423 : signRange4 5 4423 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4433 : signRange4 5 4433 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4447 : signRange4 5 4447 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4457 : signRange4 5 4457 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4467 : signRange4 5 4467 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4477 : signRange4 5 4477 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4487 : signRange4 5 4487 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4497 : signRange4 5 4497 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4507 : signRange4 5 4507 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4517 : signRange4 5 4517 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4527 : signRange4 5 4527 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4537 : signRange4 5 4537 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4547 : signRange4 5 4547 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4557 : signRange4 5 4557 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4567 : signRange4 5 4567 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4577 : signRange4 5 4577 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4587 : signRange4 5 4587 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4597 : signRange4 5 4597 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4607 : signRange4 5 4607 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4362_c4617 : signRange4 5 4617 11 = true := by
  decide +kernel

theorem sign5At4362 : signRange4 5 4362 266 = true := by
  have h1 := sign_join4 5 4362 20 10 sign5At4362_c4362 sign5At4362_c4382
  have h2 := sign_join4 5 4362 30 11 h1 sign5At4362_c4392
  have h3 := sign_join4 5 4362 41 10 h2 sign5At4362_c4403
  have h4 := sign_join4 5 4362 51 10 h3 sign5At4362_c4413
  have h5 := sign_join4 5 4362 61 10 h4 sign5At4362_c4423
  have h6 := sign_join4 5 4362 71 14 h5 sign5At4362_c4433
  have h7 := sign_join4 5 4362 85 10 h6 sign5At4362_c4447
  have h8 := sign_join4 5 4362 95 10 h7 sign5At4362_c4457
  have h9 := sign_join4 5 4362 105 10 h8 sign5At4362_c4467
  have h10 := sign_join4 5 4362 115 10 h9 sign5At4362_c4477
  have h11 := sign_join4 5 4362 125 10 h10 sign5At4362_c4487
  have h12 := sign_join4 5 4362 135 10 h11 sign5At4362_c4497
  have h13 := sign_join4 5 4362 145 10 h12 sign5At4362_c4507
  have h14 := sign_join4 5 4362 155 10 h13 sign5At4362_c4517
  have h15 := sign_join4 5 4362 165 10 h14 sign5At4362_c4527
  have h16 := sign_join4 5 4362 175 10 h15 sign5At4362_c4537
  have h17 := sign_join4 5 4362 185 10 h16 sign5At4362_c4547
  have h18 := sign_join4 5 4362 195 10 h17 sign5At4362_c4557
  have h19 := sign_join4 5 4362 205 10 h18 sign5At4362_c4567
  have h20 := sign_join4 5 4362 215 10 h19 sign5At4362_c4577
  have h21 := sign_join4 5 4362 225 10 h20 sign5At4362_c4587
  have h22 := sign_join4 5 4362 235 10 h21 sign5At4362_c4597
  have h23 := sign_join4 5 4362 245 10 h22 sign5At4362_c4607
  have h24 := sign_join4 5 4362 255 11 h23 sign5At4362_c4617
  exact h24

end Goldbach.SieveRange4Sign
