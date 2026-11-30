import GBLinnikHighQ4WideS1_128
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_128_0caps : List Nat := [46413942152433651196763104457441621385754,95937845508805569142312666846740446263853,198304013316374780023315831612089703062716,409895436171644667462795203198605599529919]
theorem Win1_128_0 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_128 0) Win1_128_0caps = true := by decide +kernel
end GBLinnikHighQ4
