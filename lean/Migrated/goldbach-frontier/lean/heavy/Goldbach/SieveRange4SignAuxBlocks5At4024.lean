import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `4024, ..., 4361` of `signBlocks4 5` pass the sign test
(`26` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4024 : signRange4 5 4024 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4038 : signRange4 5 4038 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4051 : signRange4 5 4051 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4061 : signRange4 5 4061 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4072 : signRange4 5 4072 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4082 : signRange4 5 4082 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4092 : signRange4 5 4092 34 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4126 : signRange4 5 4126 26 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4152 : signRange4 5 4152 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4162 : signRange4 5 4162 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4176 : signRange4 5 4176 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4186 : signRange4 5 4186 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4196 : signRange4 5 4196 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4206 : signRange4 5 4206 18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4224 : signRange4 5 4224 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4234 : signRange4 5 4234 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4244 : signRange4 5 4244 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4254 : signRange4 5 4254 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4264 : signRange4 5 4264 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4274 : signRange4 5 4274 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4284 : signRange4 5 4284 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4294 : signRange4 5 4294 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4304 : signRange4 5 4304 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4314 : signRange4 5 4314 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4324 : signRange4 5 4324 29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At4024_c4353 : signRange4 5 4353 9 = true := by
  decide +kernel

theorem sign5At4024 : signRange4 5 4024 338 = true := by
  have h1 := sign_join4 5 4024 14 13 sign5At4024_c4024 sign5At4024_c4038
  have h2 := sign_join4 5 4024 27 10 h1 sign5At4024_c4051
  have h3 := sign_join4 5 4024 37 11 h2 sign5At4024_c4061
  have h4 := sign_join4 5 4024 48 10 h3 sign5At4024_c4072
  have h5 := sign_join4 5 4024 58 10 h4 sign5At4024_c4082
  have h6 := sign_join4 5 4024 68 34 h5 sign5At4024_c4092
  have h7 := sign_join4 5 4024 102 26 h6 sign5At4024_c4126
  have h8 := sign_join4 5 4024 128 10 h7 sign5At4024_c4152
  have h9 := sign_join4 5 4024 138 14 h8 sign5At4024_c4162
  have h10 := sign_join4 5 4024 152 10 h9 sign5At4024_c4176
  have h11 := sign_join4 5 4024 162 10 h10 sign5At4024_c4186
  have h12 := sign_join4 5 4024 172 10 h11 sign5At4024_c4196
  have h13 := sign_join4 5 4024 182 18 h12 sign5At4024_c4206
  have h14 := sign_join4 5 4024 200 10 h13 sign5At4024_c4224
  have h15 := sign_join4 5 4024 210 10 h14 sign5At4024_c4234
  have h16 := sign_join4 5 4024 220 10 h15 sign5At4024_c4244
  have h17 := sign_join4 5 4024 230 10 h16 sign5At4024_c4254
  have h18 := sign_join4 5 4024 240 10 h17 sign5At4024_c4264
  have h19 := sign_join4 5 4024 250 10 h18 sign5At4024_c4274
  have h20 := sign_join4 5 4024 260 10 h19 sign5At4024_c4284
  have h21 := sign_join4 5 4024 270 10 h20 sign5At4024_c4294
  have h22 := sign_join4 5 4024 280 10 h21 sign5At4024_c4304
  have h23 := sign_join4 5 4024 290 10 h22 sign5At4024_c4314
  have h24 := sign_join4 5 4024 300 29 h23 sign5At4024_c4324
  have h25 := sign_join4 5 4024 329 9 h24 sign5At4024_c4353
  exact h25

end Goldbach.SieveRange4Sign
