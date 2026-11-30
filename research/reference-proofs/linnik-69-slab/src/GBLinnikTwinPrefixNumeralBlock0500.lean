import GBLinnikTwinPrefixNumeralBase
namespace GBLinnikTwinPrefixNumeral
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem blockN500 : segNumer 500 600 = 60868120551815099936006697109430408720435913499123267232431706449690746553125 := by decide +kernel
theorem blockD500 : segDenom 500 600 = 60870929650684753814852985416678403469084012648905256688144879361982464000000 := by decide +kernel
end GBLinnikTwinPrefixNumeral
