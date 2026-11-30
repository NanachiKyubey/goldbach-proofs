import GBLinnikTwinPrefixNumeralBase
namespace GBLinnikTwinPrefixNumeral
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem blockN200 : segNumer 200 300 = 60398864734148210096441775106233229379447589788784566995013285345064660290625 := by decide +kernel
theorem blockD200 : segDenom 200 300 = 60414511931519953053848739203491043075267683858866649987389849600000000000000 := by decide +kernel
end GBLinnikTwinPrefixNumeral
