import GBLinnikTwinPrefixNumeralBase
namespace GBLinnikTwinPrefixNumeral
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem blockN0 : segNumer 0 100 = 50893355710582207818167121697153088801316138084183916459445757347578125 := by decide +kernel
theorem blockD0 : segDenom 0 100 = 76950588249404788591467010453354186351927998947274697274818560000000000 := by decide +kernel
end GBLinnikTwinPrefixNumeral
