import GBLinnikHighQ4WideS1_112
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_112_12caps : List Nat := [2542628053802098598187279486564183298818,5255622666589932535164524106428738947091,10863394767583399616207594342599477919376,22454686059927387527562136925083546648175]
theorem Win1_112_12 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_112 12) Win1_112_12caps = true := by decide +kernel
end GBLinnikHighQ4
