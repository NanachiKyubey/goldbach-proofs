import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `3626, ..., 4023` of `signBlocks4 5` pass the sign test
(`26` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3626 : signRange4 5 3626 37 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3663 : signRange4 5 3663 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3673 : signRange4 5 3673 27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3700 : signRange4 5 3700 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3713 : signRange4 5 3713 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3723 : signRange4 5 3723 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3733 : signRange4 5 3733 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3743 : signRange4 5 3743 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3753 : signRange4 5 3753 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3763 : signRange4 5 3763 15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3778 : signRange4 5 3778 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3788 : signRange4 5 3788 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3798 : signRange4 5 3798 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3808 : signRange4 5 3808 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3818 : signRange4 5 3818 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3828 : signRange4 5 3828 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3838 : signRange4 5 3838 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3848 : signRange4 5 3848 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3858 : signRange4 5 3858 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3868 : signRange4 5 3868 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3878 : signRange4 5 3878 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3888 : signRange4 5 3888 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3898 : signRange4 5 3898 41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3939 : signRange4 5 3939 44 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3983 : signRange4 5 3983 15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At3626_c3998 : signRange4 5 3998 26 = true := by
  decide +kernel

theorem sign5At3626 : signRange4 5 3626 398 = true := by
  have h1 := sign_join4 5 3626 37 10 sign5At3626_c3626 sign5At3626_c3663
  have h2 := sign_join4 5 3626 47 27 h1 sign5At3626_c3673
  have h3 := sign_join4 5 3626 74 13 h2 sign5At3626_c3700
  have h4 := sign_join4 5 3626 87 10 h3 sign5At3626_c3713
  have h5 := sign_join4 5 3626 97 10 h4 sign5At3626_c3723
  have h6 := sign_join4 5 3626 107 10 h5 sign5At3626_c3733
  have h7 := sign_join4 5 3626 117 10 h6 sign5At3626_c3743
  have h8 := sign_join4 5 3626 127 10 h7 sign5At3626_c3753
  have h9 := sign_join4 5 3626 137 15 h8 sign5At3626_c3763
  have h10 := sign_join4 5 3626 152 10 h9 sign5At3626_c3778
  have h11 := sign_join4 5 3626 162 10 h10 sign5At3626_c3788
  have h12 := sign_join4 5 3626 172 10 h11 sign5At3626_c3798
  have h13 := sign_join4 5 3626 182 10 h12 sign5At3626_c3808
  have h14 := sign_join4 5 3626 192 10 h13 sign5At3626_c3818
  have h15 := sign_join4 5 3626 202 10 h14 sign5At3626_c3828
  have h16 := sign_join4 5 3626 212 10 h15 sign5At3626_c3838
  have h17 := sign_join4 5 3626 222 10 h16 sign5At3626_c3848
  have h18 := sign_join4 5 3626 232 10 h17 sign5At3626_c3858
  have h19 := sign_join4 5 3626 242 10 h18 sign5At3626_c3868
  have h20 := sign_join4 5 3626 252 10 h19 sign5At3626_c3878
  have h21 := sign_join4 5 3626 262 10 h20 sign5At3626_c3888
  have h22 := sign_join4 5 3626 272 41 h21 sign5At3626_c3898
  have h23 := sign_join4 5 3626 313 44 h22 sign5At3626_c3939
  have h24 := sign_join4 5 3626 357 15 h23 sign5At3626_c3983
  have h25 := sign_join4 5 3626 372 26 h24 sign5At3626_c3998
  exact h25

end Goldbach.SieveRange4Sign
