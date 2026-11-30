import GBLinnikTwinPrefixNumeralBase
namespace GBLinnikTwinPrefixNumeral
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem blockN300 : segNumer 300 400 = 2258771671294529456273882810055775467010533005881241817580178234887117787884640625 := by decide +kernel
theorem blockD300 : segDenom 300 400 = 2259073146968729361248870820135535761085827635669773208179051325415551863357440000 := by decide +kernel
end GBLinnikTwinPrefixNumeral
