import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `2826, ..., 3115` of `signBlocks4 5` pass the sign test
(`25` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2826 : signRange4 5 2826 36 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2862 : signRange4 5 2862 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2872 : signRange4 5 2872 23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2895 : signRange4 5 2895 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2905 : signRange4 5 2905 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2915 : signRange4 5 2915 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2925 : signRange4 5 2925 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2935 : signRange4 5 2935 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2945 : signRange4 5 2945 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2955 : signRange4 5 2955 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2965 : signRange4 5 2965 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2975 : signRange4 5 2975 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2986 : signRange4 5 2986 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c2996 : signRange4 5 2996 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3006 : signRange4 5 3006 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3016 : signRange4 5 3016 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3026 : signRange4 5 3026 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3036 : signRange4 5 3036 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3046 : signRange4 5 3046 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3056 : signRange4 5 3056 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3066 : signRange4 5 3066 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3076 : signRange4 5 3076 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3086 : signRange4 5 3086 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3096 : signRange4 5 3096 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At2826_c3106 : signRange4 5 3106 10 = true := by
  decide +kernel

theorem sign5At2826 : signRange4 5 2826 290 = true := by
  have h1 := sign_join4 5 2826 36 10 sign5At2826_c2826 sign5At2826_c2862
  have h2 := sign_join4 5 2826 46 23 h1 sign5At2826_c2872
  have h3 := sign_join4 5 2826 69 10 h2 sign5At2826_c2895
  have h4 := sign_join4 5 2826 79 10 h3 sign5At2826_c2905
  have h5 := sign_join4 5 2826 89 10 h4 sign5At2826_c2915
  have h6 := sign_join4 5 2826 99 10 h5 sign5At2826_c2925
  have h7 := sign_join4 5 2826 109 10 h6 sign5At2826_c2935
  have h8 := sign_join4 5 2826 119 10 h7 sign5At2826_c2945
  have h9 := sign_join4 5 2826 129 10 h8 sign5At2826_c2955
  have h10 := sign_join4 5 2826 139 10 h9 sign5At2826_c2965
  have h11 := sign_join4 5 2826 149 11 h10 sign5At2826_c2975
  have h12 := sign_join4 5 2826 160 10 h11 sign5At2826_c2986
  have h13 := sign_join4 5 2826 170 10 h12 sign5At2826_c2996
  have h14 := sign_join4 5 2826 180 10 h13 sign5At2826_c3006
  have h15 := sign_join4 5 2826 190 10 h14 sign5At2826_c3016
  have h16 := sign_join4 5 2826 200 10 h15 sign5At2826_c3026
  have h17 := sign_join4 5 2826 210 10 h16 sign5At2826_c3036
  have h18 := sign_join4 5 2826 220 10 h17 sign5At2826_c3046
  have h19 := sign_join4 5 2826 230 10 h18 sign5At2826_c3056
  have h20 := sign_join4 5 2826 240 10 h19 sign5At2826_c3066
  have h21 := sign_join4 5 2826 250 10 h20 sign5At2826_c3076
  have h22 := sign_join4 5 2826 260 10 h21 sign5At2826_c3086
  have h23 := sign_join4 5 2826 270 10 h22 sign5At2826_c3096
  have h24 := sign_join4 5 2826 280 10 h23 sign5At2826_c3106
  exact h24

end Goldbach.SieveRange4Sign
