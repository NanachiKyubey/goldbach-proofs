import GBLinnikHighQ4WideS1_112
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_112_8caps : List Nat := [139289349290577749494095672616730652696,287911539312697030342009086070842784924,595114155286907995110248019091743894184,1230103162871473185902867936636583364722]
theorem Win1_112_8 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_112 8) Win1_112_8caps = true := by decide +kernel
end GBLinnikHighQ4
