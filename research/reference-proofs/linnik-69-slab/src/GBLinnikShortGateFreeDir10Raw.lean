import GBLinnikShortGateFreeDir10Cache
namespace GBLinnikShortDirection
open GBLinnikTransfer GBLinnikGateFree GBLinnikPureDir7

def shortM10 (n : ℕ) : ℕ := [15295*10^83, 28177*10^84, 51907*10^85, 9563*10^87, 17619*10^88, 32456*10^89, 59794*10^90, 11016*10^92, 20294*10^93, 37387*10^94, 68878*10^95, 1269*10^98, 23377*10^98, 43067*10^99, 79341*10^100].getD n 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem raw10 : rawBatchCheck 9 67 15 shortM10 d10W1 d10W2 d10W3 = true := by decide +kernel

end GBLinnikShortDirection
