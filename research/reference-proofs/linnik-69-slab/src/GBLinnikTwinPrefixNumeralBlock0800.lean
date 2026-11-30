import GBLinnikTwinPrefixNumeralBase
namespace GBLinnikTwinPrefixNumeral
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem blockN800 : segNumer 800 900 = 6749285408217223462081142978501059839880093436557313183665057522464448629673949184609375 := by decide +kernel
theorem blockD800 : segDenom 800 900 = 6749426954056369560992500100112998261077312240182112949659189677394297769611493376000000 := by decide +kernel
end GBLinnikTwinPrefixNumeral
