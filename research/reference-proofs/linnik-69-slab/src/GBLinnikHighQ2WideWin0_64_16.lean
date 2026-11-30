import GBLinnikHighQ2WideS0_64
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_64_16caps : List Nat := [12583058017573118,12583058017573118,12583058017573118,19690320067618314,30811962337513053,48215419163871873,75448835376060592,118064447541872909]
theorem Win0_64_16 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_64 16) Win0_64_16caps = true := by decide +kernel
end GBLinnikHighQ2
