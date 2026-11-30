import GBLinnikShortGateFreeDir11Cache
namespace GBLinnikShortDirection
open GBLinnikTransfer GBLinnikGateFree GBLinnikPureDir7

def shortM11 (n : ℕ) : ℕ := [11405*10^84, 21649*10^85, 411*10^88, 78016*10^87, 1481*10^90, 28115*10^90, 53369*10^91, 10131*10^93, 19233*10^94, 36509*10^95, 69302*10^96, 13157*10^98, 24975*10^99, 47409*10^100, 89997*10^101].getD n 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem raw11 : rawBatchCheck 9 67 15 shortM11 d11W1 d11W2 d11W3 = true := by decide +kernel

end GBLinnikShortDirection
