import GBLinnikHighQ4WideS0_96
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_96_4caps : List Nat := [7548904049515959067,11615569382399523032,17872985509311461688,27501330485876402185]
theorem Win0_96_4 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_96 4) Win0_96_4caps = true := by decide +kernel
end GBLinnikHighQ4
