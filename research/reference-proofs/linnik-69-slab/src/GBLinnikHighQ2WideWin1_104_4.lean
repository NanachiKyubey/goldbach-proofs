import GBLinnikHighQ2WideS1_104
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_104_4caps : List Nat := [20053704264384731549218737837077166,41427298490171760435925259899791436,85581256882636626224991458376909968,176795312475742549392660788509836852]
theorem Win1_104_4 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_104 4) Win1_104_4caps = true := by decide +kernel
end GBLinnikHighQ2
