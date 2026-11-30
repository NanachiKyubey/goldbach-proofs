import GBLinnikHighQ1PilotS96
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def M111 : Nat := 1382412793532774171847
theorem Mcheck111 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) u96 11) [M111] = true := by decide +kernel

end GBLinnikHighQ1
