import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `0, ..., 821` of `signBlocks4 5` pass the sign test
(`33` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0000 : signRange4 5 0 27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0027 : signRange4 5 27 65 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0092 : signRange4 5 92 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0108 : signRange4 5 108 53 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0161 : signRange4 5 161 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0177 : signRange4 5 177 27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0204 : signRange4 5 204 31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0235 : signRange4 5 235 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0251 : signRange4 5 251 30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0281 : signRange4 5 281 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0297 : signRange4 5 297 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0313 : signRange4 5 313 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0330 : signRange4 5 330 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0346 : signRange4 5 346 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0362 : signRange4 5 362 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0378 : signRange4 5 378 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0394 : signRange4 5 394 18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0412 : signRange4 5 412 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0428 : signRange4 5 428 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0448 : signRange4 5 448 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0464 : signRange4 5 464 23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0487 : signRange4 5 487 42 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0529 : signRange4 5 529 34 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0563 : signRange4 5 563 52 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0615 : signRange4 5 615 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0666 : signRange4 5 666 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0683 : signRange4 5 683 41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0724 : signRange4 5 724 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0740 : signRange4 5 740 23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0763 : signRange4 5 763 18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0781 : signRange4 5 781 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0797 : signRange4 5 797 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At0000_c0813 : signRange4 5 813 9 = true := by
  decide +kernel

theorem sign5At0000 : signRange4 5 0 822 = true := by
  have h1 := sign_join4 5 0 27 65 sign5At0000_c0000 sign5At0000_c0027
  have h2 := sign_join4 5 0 92 16 h1 sign5At0000_c0092
  have h3 := sign_join4 5 0 108 53 h2 sign5At0000_c0108
  have h4 := sign_join4 5 0 161 16 h3 sign5At0000_c0161
  have h5 := sign_join4 5 0 177 27 h4 sign5At0000_c0177
  have h6 := sign_join4 5 0 204 31 h5 sign5At0000_c0204
  have h7 := sign_join4 5 0 235 16 h6 sign5At0000_c0235
  have h8 := sign_join4 5 0 251 30 h7 sign5At0000_c0251
  have h9 := sign_join4 5 0 281 16 h8 sign5At0000_c0281
  have h10 := sign_join4 5 0 297 16 h9 sign5At0000_c0297
  have h11 := sign_join4 5 0 313 17 h10 sign5At0000_c0313
  have h12 := sign_join4 5 0 330 16 h11 sign5At0000_c0330
  have h13 := sign_join4 5 0 346 16 h12 sign5At0000_c0346
  have h14 := sign_join4 5 0 362 16 h13 sign5At0000_c0362
  have h15 := sign_join4 5 0 378 16 h14 sign5At0000_c0378
  have h16 := sign_join4 5 0 394 18 h15 sign5At0000_c0394
  have h17 := sign_join4 5 0 412 16 h16 sign5At0000_c0412
  have h18 := sign_join4 5 0 428 20 h17 sign5At0000_c0428
  have h19 := sign_join4 5 0 448 16 h18 sign5At0000_c0448
  have h20 := sign_join4 5 0 464 23 h19 sign5At0000_c0464
  have h21 := sign_join4 5 0 487 42 h20 sign5At0000_c0487
  have h22 := sign_join4 5 0 529 34 h21 sign5At0000_c0529
  have h23 := sign_join4 5 0 563 52 h22 sign5At0000_c0563
  have h24 := sign_join4 5 0 615 51 h23 sign5At0000_c0615
  have h25 := sign_join4 5 0 666 17 h24 sign5At0000_c0666
  have h26 := sign_join4 5 0 683 41 h25 sign5At0000_c0683
  have h27 := sign_join4 5 0 724 16 h26 sign5At0000_c0724
  have h28 := sign_join4 5 0 740 23 h27 sign5At0000_c0740
  have h29 := sign_join4 5 0 763 18 h28 sign5At0000_c0763
  have h30 := sign_join4 5 0 781 16 h29 sign5At0000_c0781
  have h31 := sign_join4 5 0 797 16 h30 sign5At0000_c0797
  have h32 := sign_join4 5 0 813 9 h31 sign5At0000_c0813
  exact h32

end Goldbach.SieveRange4Sign
