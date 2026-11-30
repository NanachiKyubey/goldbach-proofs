import GBLinnikHighQ4WideS1_96
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_96_12caps : List Nat := [22899612771465603375148757978399703,47333500580712506546578984140381478,97838362411357272812850839924308553,202231959177332887679199603529417089]
theorem Win1_96_12 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_96 12) Win1_96_12caps = true := by decide +kernel
end GBLinnikHighQ4
