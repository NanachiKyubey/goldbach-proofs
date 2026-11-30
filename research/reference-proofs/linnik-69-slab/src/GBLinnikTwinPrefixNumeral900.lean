import GBLinnikTwinPrefixNumeralBlock0000
import GBLinnikTwinPrefixNumeralBlock0100
import GBLinnikTwinPrefixNumeralBlock0200
import GBLinnikTwinPrefixNumeralBlock0300
import GBLinnikTwinPrefixNumeralBlock0400
import GBLinnikTwinPrefixNumeralBlock0500
import GBLinnikTwinPrefixNumeralBlock0600
import GBLinnikTwinPrefixNumeralBlock0700
import GBLinnikTwinPrefixNumeralBlock0800
namespace GBLinnikTwinPrefixNumeral
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem trimmed_prefix_cross900 :
    131973980 * (1796 * denom 900) ≤ (2 * 1795 * numer 900) * 100000000 := by
  rw [←numer_zero,←denom_zero]
  rw [← segNumer_join (by decide : 0 ≤ 800) (by decide : 800 ≤ 900)]
  rw [← segDenom_join (by decide : 0 ≤ 800) (by decide : 800 ≤ 900)]
  rw [← segNumer_join (by decide : 0 ≤ 700) (by decide : 700 ≤ 800)]
  rw [← segDenom_join (by decide : 0 ≤ 700) (by decide : 700 ≤ 800)]
  rw [← segNumer_join (by decide : 0 ≤ 600) (by decide : 600 ≤ 700)]
  rw [← segDenom_join (by decide : 0 ≤ 600) (by decide : 600 ≤ 700)]
  rw [← segNumer_join (by decide : 0 ≤ 500) (by decide : 500 ≤ 600)]
  rw [← segDenom_join (by decide : 0 ≤ 500) (by decide : 500 ≤ 600)]
  rw [← segNumer_join (by decide : 0 ≤ 400) (by decide : 400 ≤ 500)]
  rw [← segDenom_join (by decide : 0 ≤ 400) (by decide : 400 ≤ 500)]
  rw [← segNumer_join (by decide : 0 ≤ 300) (by decide : 300 ≤ 400)]
  rw [← segDenom_join (by decide : 0 ≤ 300) (by decide : 300 ≤ 400)]
  rw [← segNumer_join (by decide : 0 ≤ 200) (by decide : 200 ≤ 300)]
  rw [← segDenom_join (by decide : 0 ≤ 200) (by decide : 200 ≤ 300)]
  rw [← segNumer_join (by decide : 0 ≤ 100) (by decide : 100 ≤ 200)]
  rw [← segDenom_join (by decide : 0 ≤ 100) (by decide : 100 ≤ 200)]
  rw [blockN0, blockD0]
  rw [blockN100, blockD100]
  rw [blockN200, blockD200]
  rw [blockN300, blockD300]
  rw [blockN400, blockD400]
  rw [blockN500, blockD500]
  rw [blockN600, blockD600]
  rw [blockN700, blockD700]
  rw [blockN800, blockD800]
  decide +kernel
#print axioms trimmed_prefix_cross900
end GBLinnikTwinPrefixNumeral
