import GBLinnikDir6ShortCore
import GBLinnikDir6PureSharedPowerLink
import GBLinnikDir6BaseComplete

namespace GBLinnikDir6ShortCore
open GBLinnikDir6 GBLinnikGateFree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def sw0 := pureSharedPower 78 sharedBase
theorem sw0_len : sw0.length=4096 := by
  simp [sw0,pureSharedPower,sharedBase_length]
theorem sw0_cap : cap 11 a b (tiltOf (0:Fin 4)/3) sw0 := by
  unfold sw0
  rw [pureSharedPower_eq,show tiltOf (0:Fin 4)/3=((78:ℕ):ℚ)/60 by norm_num [tiltOf,tilts]]
  exact (shared_cap (m:=78) (by decide) sharedBase_rawCap sharedBase_length).1
def sw1 := pureSharedPower 125 sharedBase
theorem sw1_len : sw1.length=4096 := by
  simp [sw1,pureSharedPower,sharedBase_length]
theorem sw1_cap : cap 11 a b (tiltOf (1:Fin 4)/3) sw1 := by
  unfold sw1
  rw [pureSharedPower_eq,show tiltOf (1:Fin 4)/3=((125:ℕ):ℚ)/60 by norm_num [tiltOf,tilts]]
  exact (shared_cap (m:=125) (by decide) sharedBase_rawCap sharedBase_length).1
def sw2 := pureSharedPower 62 sharedBase
theorem sw2_len : sw2.length=4096 := by
  simp [sw2,pureSharedPower,sharedBase_length]
theorem sw2_cap : cap 11 a b (tiltOf (2:Fin 4)/3) sw2 := by
  unfold sw2
  rw [pureSharedPower_eq,show tiltOf (2:Fin 4)/3=((62:ℕ):ℚ)/60 by norm_num [tiltOf,tilts]]
  exact (shared_cap (m:=62) (by decide) sharedBase_rawCap sharedBase_length).1
def sw3 := pureSharedPower 50 sharedBase
theorem sw3_len : sw3.length=4096 := by
  simp [sw3,pureSharedPower,sharedBase_length]
theorem sw3_cap : cap 11 a b (tiltOf (3:Fin 4)/3) sw3 := by
  unfold sw3
  rw [pureSharedPower_eq,show tiltOf (3:Fin 4)/3=((50:ℕ):ℚ)/60 by norm_num [tiltOf,tilts]]
  exact (shared_cap (m:=50) (by decide) sharedBase_rawCap sharedBase_length).1
end GBLinnikDir6ShortCore
