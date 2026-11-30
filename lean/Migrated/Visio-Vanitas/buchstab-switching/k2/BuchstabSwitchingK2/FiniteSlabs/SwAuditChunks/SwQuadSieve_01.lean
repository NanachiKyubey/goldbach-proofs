import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_225_0 : evalQuadMassHi28Seg 16 601302 38781 = 44338028518998916655075255 := by decide +kernel
theorem certQuadMassHi28_225 : certQuadMassHi28 225 = 44338028518998916655075255 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 601302) (L1 := 640083) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 38781) (by decide +kernel) (by decide +kernel) qseg_225_0 ?_
  change runQuadMassHi28 16 131072 1 640083 640083 44338028518998916655075255 = 44338028518998916655075255
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_226_0 : evalQuadMassHi28Seg 16 640083 41282 = 44172014215316394084117770 := by decide +kernel
theorem certQuadMassHi28_226 : certQuadMassHi28 226 = 44172014215316394084117770 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 640083) (L1 := 681365) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 41282) (by decide +kernel) (by decide +kernel) qseg_226_0 ?_
  change runQuadMassHi28 16 131072 1 681365 681365 44172014215316394084117770 = 44172014215316394084117770
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_227_0 : evalQuadMassHi28Seg 16 681365 43944 = 44232160051668530583227323 := by decide +kernel
theorem certQuadMassHi28_227 : certQuadMassHi28 227 = 44232160051668530583227323 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 681365) (L1 := 725309) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 43944) (by decide +kernel) (by decide +kernel) qseg_227_0 ?_
  change runQuadMassHi28 16 131072 1 725309 725309 44232160051668530583227323 = 44232160051668530583227323
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_228_0 : evalQuadMassHi28Seg 16 725309 46778 = 43930913798298638302379809 := by decide +kernel
theorem certQuadMassHi28_228 : certQuadMassHi28 228 = 43930913798298638302379809 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 725309) (L1 := 772087) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 46778) (by decide +kernel) (by decide +kernel) qseg_228_0 ?_
  change runQuadMassHi28 16 131072 1 772087 772087 43930913798298638302379809 = 43930913798298638302379809
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_229_0 : evalQuadMassHi28Seg 16 772087 49796 = 43605722136876208438632962 := by decide +kernel
theorem certQuadMassHi28_229 : certQuadMassHi28 229 = 43605722136876208438632962 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 772087) (L1 := 821883) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 49796) (by decide +kernel) (by decide +kernel) qseg_229_0 ?_
  change runQuadMassHi28 16 131072 1 821883 821883 43605722136876208438632962 = 43605722136876208438632962
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_230_0 : evalQuadMassHi28Seg 16 821883 53006 = 43604971978738988448489571 := by decide +kernel
theorem certQuadMassHi28_230 : certQuadMassHi28 230 = 43604971978738988448489571 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 821883) (L1 := 874889) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 53006) (by decide +kernel) (by decide +kernel) qseg_230_0 ?_
  change runQuadMassHi28 16 131072 1 874889 874889 43604971978738988448489571 = 43604971978738988448489571
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_231_0 : evalQuadMassHi28Seg 16 874889 56426 = 43393911977360432045458822 := by decide +kernel
theorem certQuadMassHi28_231 : certQuadMassHi28 231 = 43393911977360432045458822 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 874889) (L1 := 931315) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 56426) (by decide +kernel) (by decide +kernel) qseg_231_0 ?_
  change runQuadMassHi28 16 131072 1 931315 931315 43393911977360432045458822 = 43393911977360432045458822
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_232_0 : evalQuadMassHi28Seg 16 931315 60065 = 43179184424601119042798637 := by decide +kernel
theorem certQuadMassHi28_232 : certQuadMassHi28 232 = 43179184424601119042798637 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 931315) (L1 := 991380) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 60065) (by decide +kernel) (by decide +kernel) qseg_232_0 ?_
  change runQuadMassHi28 16 131072 1 991380 991380 43179184424601119042798637 = 43179184424601119042798637
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_233_0 : evalQuadMassHi28Seg 16 991380 63938 = 43117539401178819957144014 := by decide +kernel
theorem certQuadMassHi28_233 : certQuadMassHi28 233 = 43117539401178819957144014 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 991380) (L1 := 1055318) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 63938) (by decide +kernel) (by decide +kernel) qseg_233_0 ?_
  change runQuadMassHi28 16 131072 1 1055318 1055318 43117539401178819957144014 = 43117539401178819957144014
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_234_0 : evalQuadMassHi28Seg 16 1055318 68062 = 42748700987515250388659648 := by decide +kernel
theorem certQuadMassHi28_234 : certQuadMassHi28 234 = 42748700987515250388659648 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1055318) (L1 := 1123380) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 68062) (by decide +kernel) (by decide +kernel) qseg_234_0 ?_
  change runQuadMassHi28 16 131072 1 1123380 1123380 42748700987515250388659648 = 42748700987515250388659648
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_235_0 : evalQuadMassHi28Seg 16 1123380 72452 = 42598961863823176088209130 := by decide +kernel
theorem certQuadMassHi28_235 : certQuadMassHi28 235 = 42598961863823176088209130 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1123380) (L1 := 1195832) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 72452) (by decide +kernel) (by decide +kernel) qseg_235_0 ?_
  change runQuadMassHi28 16 131072 1 1195832 1195832 42598961863823176088209130 = 42598961863823176088209130
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_236_0 : evalQuadMassHi28Seg 16 1195832 77125 = 42357138766068869809506807 := by decide +kernel
theorem certQuadMassHi28_236 : certQuadMassHi28 236 = 42357138766068869809506807 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1195832) (L1 := 1272957) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 77125) (by decide +kernel) (by decide +kernel) qseg_236_0 ?_
  change runQuadMassHi28 16 131072 1 1272957 1272957 42357138766068869809506807 = 42357138766068869809506807
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_237_0 : evalQuadMassHi28Seg 16 1272957 82098 = 42414821113357214750964690 := by decide +kernel
theorem certQuadMassHi28_237 : certQuadMassHi28 237 = 42414821113357214750964690 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1272957) (L1 := 1355055) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 82098) (by decide +kernel) (by decide +kernel) qseg_237_0 ?_
  change runQuadMassHi28 16 131072 1 1355055 1355055 42414821113357214750964690 = 42414821113357214750964690
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_238_0 : evalQuadMassHi28Seg 16 1355055 87394 = 42090081303070720741540490 := by decide +kernel
theorem certQuadMassHi28_238 : certQuadMassHi28 238 = 42090081303070720741540490 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1355055) (L1 := 1442449) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 87394) (by decide +kernel) (by decide +kernel) qseg_238_0 ?_
  change runQuadMassHi28 16 131072 1 1442449 1442449 42090081303070720741540490 = 42090081303070720741540490
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_239_0 : evalQuadMassHi28Seg 16 1442449 93030 = 41729441693977181508242910 := by decide +kernel
theorem certQuadMassHi28_239 : certQuadMassHi28 239 = 41729441693977181508242910 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1442449) (L1 := 1535479) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 93030) (by decide +kernel) (by decide +kernel) qseg_239_0 ?_
  change runQuadMassHi28 16 131072 1 1535479 1535479 41729441693977181508242910 = 41729441693977181508242910
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_240_0 : evalQuadMassHi28Seg 16 1535479 99030 = 42065538075402652003937006 := by decide +kernel
theorem certQuadMassHi28_240 : certQuadMassHi28 240 = 42065538075402652003937006 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1535479) (L1 := 1634509) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 99030) (by decide +kernel) (by decide +kernel) qseg_240_0 ?_
  change runQuadMassHi28 16 131072 1 1634509 1634509 42065538075402652003937006 = 42065538075402652003937006
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_241_0 : evalQuadMassHi28Seg 16 1634509 105416 = 41441107659343748874077498 := by decide +kernel
theorem certQuadMassHi28_241 : certQuadMassHi28 241 = 41441107659343748874077498 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1634509) (L1 := 1739925) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 105416) (by decide +kernel) (by decide +kernel) qseg_241_0 ?_
  change runQuadMassHi28 16 131072 1 1739925 1739925 41441107659343748874077498 = 41441107659343748874077498
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_242_0 : evalQuadMassHi28Seg 16 1739925 112216 = 41353963079540555505413689 := by decide +kernel
theorem certQuadMassHi28_242 : certQuadMassHi28 242 = 41353963079540555505413689 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1739925) (L1 := 1852141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 112216) (by decide +kernel) (by decide +kernel) qseg_242_0 ?_
  change runQuadMassHi28 16 131072 1 1852141 1852141 41353963079540555505413689 = 41353963079540555505413689
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_243_0 : evalQuadMassHi28Seg 16 1852141 119453 = 41265745927164049476178694 := by decide +kernel
theorem certQuadMassHi28_243 : certQuadMassHi28 243 = 41265745927164049476178694 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1852141) (L1 := 1971594) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 119453) (by decide +kernel) (by decide +kernel) qseg_243_0 ?_
  change runQuadMassHi28 16 131072 1 1971594 1971594 41265745927164049476178694 = 41265745927164049476178694
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_244_0 : evalQuadMassHi28Seg 16 1971594 127157 = 41033034409137004211969598 := by decide +kernel
theorem certQuadMassHi28_244 : certQuadMassHi28 244 = 41033034409137004211969598 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1971594) (L1 := 2098751) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 127157) (by decide +kernel) (by decide +kernel) qseg_244_0 ?_
  change runQuadMassHi28 16 131072 1 2098751 2098751 41033034409137004211969598 = 41033034409137004211969598
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
