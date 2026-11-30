import GBLinnikHighQ2WideS0_96
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_96_0caps : List Nat := [6642304365921608269,10394064545224937574,16264924418360387320,25451811157610901228,39827710127619887345,62323521613314187378,97525600999678065936,152610806503828509017]
theorem Win0_96_0 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_96 0) Win0_96_0caps = true := by decide +kernel
end GBLinnikHighQ2
