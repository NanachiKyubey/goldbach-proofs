import GBLinnikHighQ2WideS0_96
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_96_8caps : List Nat := [238809688251776393875,373696127840404371610,584770230952190355114,915064938864159066517,1431919412432092648935,2240707871082699511957,3506322867773405999932,5486792924405109805011]
theorem Win0_96_8 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_96 8) Win0_96_8caps = true := by decide +kernel
end GBLinnikHighQ2
