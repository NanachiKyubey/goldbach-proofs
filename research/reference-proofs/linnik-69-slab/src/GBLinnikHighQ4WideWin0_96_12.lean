import GBLinnikHighQ4WideS0_96
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_96_12caps : List Nat := [237212045030137304171,365000406534732573422,561629562711438593572,864184699078443361228]
theorem Win0_96_12 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_96 12) Win0_96_12caps = true := by decide +kernel
end GBLinnikHighQ4
