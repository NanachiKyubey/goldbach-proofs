import GBLinnikHighQ4WideS0_80
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_80_4caps : List Nat := [7645022194592516,11763465675863262,18100552627437831,27851486846541348]
theorem Win0_80_4 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_80 4) Win0_80_4caps = true := by decide +kernel
end GBLinnikHighQ4
