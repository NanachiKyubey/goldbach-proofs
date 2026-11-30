import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_293_0 : evalQuadMassHi28Seg 512 42154535 524288 = 6759805033588326725594443 := by decide +kernel
private theorem qseg_293_1 : evalQuadMassHi28Seg 512 42678823 524288 = 6683127549181141554787180 := by decide +kernel
private theorem qseg_293_2 : evalQuadMassHi28Seg 512 43203111 524288 = 6593463966849099915820636 := by decide +kernel
private theorem qseg_293_3 : evalQuadMassHi28Seg 512 43727399 524288 = 6527195373252301793005949 := by decide +kernel
private theorem qseg_293_4 : evalQuadMassHi28Seg 512 44251687 524288 = 6425172288582745547646197 := by decide +kernel
private theorem qseg_293_5 : evalQuadMassHi28Seg 512 44775975 97294 = 1175698830079805123116406 := by decide +kernel
theorem certQuadMassHi28_293 : certQuadMassHi28 293 = 34164463041533420659970811 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 7) (L0 := 42154535) (L1 := 44873269) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_0 ?_
  change runQuadMassHi28 512 524288 6 42678823 44873269 6759805033588326725594443 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_1 ?_
  change runQuadMassHi28 512 524288 5 43203111 44873269 13442932582769468280381623 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_2 ?_
  change runQuadMassHi28 512 524288 4 43727399 44873269 20036396549618568196202259 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_3 ?_
  change runQuadMassHi28 512 524288 3 44251687 44873269 26563591922870869989208208 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_4 ?_
  change runQuadMassHi28 512 524288 2 44775975 44873269 32988764211453615536854405 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 97294) (by decide +kernel) (by decide +kernel) qseg_293_5 ?_
  change runQuadMassHi28 512 524288 1 44873269 44873269 34164463041533420659970811 = 34164463041533420659970811
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_294_0 : evalQuadMassHi28Seg 512 44873269 524288 = 6348742726462490457697907 := by decide +kernel
private theorem qseg_294_1 : evalQuadMassHi28Seg 512 45397557 524288 = 6265592867711812005452665 := by decide +kernel
private theorem qseg_294_2 : evalQuadMassHi28Seg 512 45921845 524288 = 6190836700849552250462239 := by decide +kernel
private theorem qseg_294_3 : evalQuadMassHi28Seg 512 46446133 524288 = 6107385595352188001630381 := by decide +kernel
private theorem qseg_294_4 : evalQuadMassHi28Seg 512 46970421 524288 = 6060433042234535408189881 := by decide +kernel
private theorem qseg_294_5 : evalQuadMassHi28Seg 512 47494709 272637 = 3118850600704985325656971 := by decide +kernel
theorem certQuadMassHi28_294 : certQuadMassHi28 294 = 34091841533315563449090044 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 7) (L0 := 44873269) (L1 := 47767346) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_0 ?_
  change runQuadMassHi28 512 524288 6 45397557 47767346 6348742726462490457697907 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_1 ?_
  change runQuadMassHi28 512 524288 5 45921845 47767346 12614335594174302463150572 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_2 ?_
  change runQuadMassHi28 512 524288 4 46446133 47767346 18805172295023854713612811 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_3 ?_
  change runQuadMassHi28 512 524288 3 46970421 47767346 24912557890376042715243192 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_4 ?_
  change runQuadMassHi28 512 524288 2 47494709 47767346 30972990932610578123433073 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 272637) (by decide +kernel) (by decide +kernel) qseg_294_5 ?_
  change runQuadMassHi28 512 524288 1 47767346 47767346 34091841533315563449090044 = 34091841533315563449090044
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_295_0 : evalQuadMassHi28Seg 512 47767346 524288 = 5926510420840020690110904 := by decide +kernel
private theorem qseg_295_1 : evalQuadMassHi28Seg 512 48291634 524288 = 5885986313646093320439571 := by decide +kernel
private theorem qseg_295_2 : evalQuadMassHi28Seg 512 48815922 524288 = 5804254721163170656203784 := by decide +kernel
private theorem qseg_295_3 : evalQuadMassHi28Seg 512 49340210 524288 = 5726512347337840695235348 := by decide +kernel
private theorem qseg_295_4 : evalQuadMassHi28Seg 512 49864498 524288 = 5667125587439385073922518 := by decide +kernel
private theorem qseg_295_5 : evalQuadMassHi28Seg 512 50388786 459289 = 4929283634988496497880117 := by decide +kernel
theorem certQuadMassHi28_295 : certQuadMassHi28 295 = 33939673025415006933792242 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 7) (L0 := 47767346) (L1 := 50848075) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_0 ?_
  change runQuadMassHi28 512 524288 6 48291634 50848075 5926510420840020690110904 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_1 ?_
  change runQuadMassHi28 512 524288 5 48815922 50848075 11812496734486114010550475 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_2 ?_
  change runQuadMassHi28 512 524288 4 49340210 50848075 17616751455649284666754259 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_3 ?_
  change runQuadMassHi28 512 524288 3 49864498 50848075 23343263802987125361989607 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_4 ?_
  change runQuadMassHi28 512 524288 2 50388786 50848075 29010389390426510435912125 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 459289) (by decide +kernel) (by decide +kernel) qseg_295_5 ?_
  change runQuadMassHi28 512 524288 1 50848075 50848075 33939673025415006933792242 = 33939673025415006933792242
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
