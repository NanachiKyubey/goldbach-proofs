import GBLinnikTwinPrefixNumeralBase
namespace GBLinnikTwinPrefixNumeral
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem blockN700 : segNumer 700 800 = 273992098820666247164292322593670910767028574401220139338673208033385409792565625 := by decide +kernel
theorem blockD700 : segDenom 700 800 = 273999009115752023152991321104137271984340113288184226665357339787264000000000000 := by decide +kernel
end GBLinnikTwinPrefixNumeral
