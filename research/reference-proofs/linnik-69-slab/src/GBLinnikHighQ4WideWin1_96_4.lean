import GBLinnikHighQ4WideS1_96
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_96_4caps : List Nat := [68723746293318601438452394441857,142051793432890538067968747063406,293620718744915449532798711081482,606913436591219522465385053965531]
theorem Win1_96_4 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_96 4) Win1_96_4caps = true := by decide +kernel
end GBLinnikHighQ4
