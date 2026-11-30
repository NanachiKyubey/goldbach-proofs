import GBLinnikHighQ1PilotS80
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def win0_80_8caps : List Nat := [259160914064681951,407127996406307349,639576407777853941,1004740492751189678,1578393841573763529,2479572735388126754,3895276842997365503,6119272702795453972]
theorem win0_80_8 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) u80 8) win0_80_8caps=true := by decide +kernel

end GBLinnikHighQ1
