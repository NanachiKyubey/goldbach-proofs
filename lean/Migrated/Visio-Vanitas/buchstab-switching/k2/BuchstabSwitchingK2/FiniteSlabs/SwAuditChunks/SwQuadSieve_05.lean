import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_278_0 : evalQuadMassHi28Seg 256 16507953 524288 = 18032488177069096261112762 := by decide +kernel
private theorem qseg_278_1 : evalQuadMassHi28Seg 256 17032241 524288 = 17405518654800068794196678 := by decide +kernel
private theorem qseg_278_2 : evalQuadMassHi28Seg 256 17556529 16095 = 518656220597746445602729 := by decide +kernel
theorem certQuadMassHi28_278 : certQuadMassHi28 278 = 35956663052466911500912169 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 16507953) (L1 := 17572624) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_278_0 ?_
  change runQuadMassHi28 256 524288 3 17032241 17572624 18032488177069096261112762 = 35956663052466911500912169
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_278_1 ?_
  change runQuadMassHi28 256 524288 2 17556529 17572624 35438006831869165055309440 = 35956663052466911500912169
  refine runQuadMassHi28_step (W := 16095) (by decide +kernel) (by decide +kernel) qseg_278_2 ?_
  change runQuadMassHi28 256 524288 1 17572624 17572624 35956663052466911500912169 = 35956663052466911500912169
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_279_0 : evalQuadMassHi28Seg 256 17572624 524288 = 16906766510456338218719800 := by decide +kernel
private theorem qseg_279_1 : evalQuadMassHi28Seg 256 18096912 524288 = 16401666721112959519576845 := by decide +kernel
private theorem qseg_279_2 : evalQuadMassHi28Seg 256 18621200 84761 = 2607460000323288764356444 := by decide +kernel
theorem certQuadMassHi28_279 : certQuadMassHi28 279 = 35915893231892586502653089 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 17572624) (L1 := 18705961) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_279_0 ?_
  change runQuadMassHi28 256 524288 3 18096912 18705961 16906766510456338218719800 = 35915893231892586502653089
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_279_1 ?_
  change runQuadMassHi28 256 524288 2 18621200 18705961 33308433231569297738296645 = 35915893231892586502653089
  refine runQuadMassHi28_step (W := 84761) (by decide +kernel) (by decide +kernel) qseg_279_2 ?_
  change runQuadMassHi28 256 524288 1 18705961 18705961 35915893231892586502653089 = 35915893231892586502653089
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_280_0 : evalQuadMassHi28Seg 256 18705961 524288 = 15854802379506393101897642 := by decide +kernel
private theorem qseg_280_1 : evalQuadMassHi28Seg 256 19230249 524288 = 15431428314073742096864764 := by decide +kernel
private theorem qseg_280_2 : evalQuadMassHi28Seg 256 19754537 157855 = 4553507268190877980432088 := by decide +kernel
theorem certQuadMassHi28_280 : certQuadMassHi28 280 = 35839737961771013179194494 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 18705961) (L1 := 19912392) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_280_0 ?_
  change runQuadMassHi28 256 524288 3 19230249 19912392 15854802379506393101897642 = 35839737961771013179194494
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_280_1 ?_
  change runQuadMassHi28 256 524288 2 19754537 19912392 31286230693580135198762406 = 35839737961771013179194494
  refine runQuadMassHi28_step (W := 157855) (by decide +kernel) (by decide +kernel) qseg_280_2 ?_
  change runQuadMassHi28 256 524288 1 19912392 19912392 35839737961771013179194494 = 35839737961771013179194494
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_281_0 : evalQuadMassHi28Seg 256 19912392 524288 = 14852213414454958934131476 := by decide +kernel
private theorem qseg_281_1 : evalQuadMassHi28Seg 256 20436680 524288 = 14402895586471309760784892 := by decide +kernel
private theorem qseg_281_2 : evalQuadMassHi28Seg 256 20960968 235663 = 6372949225495704318488358 := by decide +kernel
theorem certQuadMassHi28_281 : certQuadMassHi28 281 = 35628058226421973013404726 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 19912392) (L1 := 21196631) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_281_0 ?_
  change runQuadMassHi28 256 524288 3 20436680 21196631 14852213414454958934131476 = 35628058226421973013404726
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_281_1 ?_
  change runQuadMassHi28 256 524288 2 20960968 21196631 29255109000926268694916368 = 35628058226421973013404726
  refine runQuadMassHi28_step (W := 235663) (by decide +kernel) (by decide +kernel) qseg_281_2 ?_
  change runQuadMassHi28 256 524288 1 21196631 21196631 35628058226421973013404726 = 35628058226421973013404726
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_282_0 : evalQuadMassHi28Seg 256 21196631 524288 = 13878441386840771455667640 := by decide +kernel
private theorem qseg_282_1 : evalQuadMassHi28Seg 256 21720919 524288 = 13542015103035045369609484 := by decide +kernel
private theorem qseg_282_2 : evalQuadMassHi28Seg 256 22245207 318489 = 8086951972224523744159222 := by decide +kernel
theorem certQuadMassHi28_282 : certQuadMassHi28 282 = 35507408462100340569436346 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 21196631) (L1 := 22563696) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_282_0 ?_
  change runQuadMassHi28 256 524288 3 21720919 22563696 13878441386840771455667640 = 35507408462100340569436346
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_282_1 ?_
  change runQuadMassHi28 256 524288 2 22245207 22563696 27420456489875816825277124 = 35507408462100340569436346
  refine runQuadMassHi28_step (W := 318489) (by decide +kernel) (by decide +kernel) qseg_282_2 ?_
  change runQuadMassHi28 256 524288 1 22563696 22563696 35507408462100340569436346 = 35507408462100340569436346
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_283_0 : evalQuadMassHi28Seg 256 22563696 524288 = 13048338965071193297787838 := by decide +kernel
private theorem qseg_283_1 : evalQuadMassHi28Seg 256 23087984 524288 = 12714167091192119213274994 := by decide +kernel
private theorem qseg_283_2 : evalQuadMassHi28Seg 256 23612272 406658 = 9639752919144571585746412 := by decide +kernel
theorem certQuadMassHi28_283 : certQuadMassHi28 283 = 35402258975407884096809244 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 22563696) (L1 := 24018930) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_283_0 ?_
  change runQuadMassHi28 256 524288 3 23087984 24018930 13048338965071193297787838 = 35402258975407884096809244
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_283_1 ?_
  change runQuadMassHi28 256 524288 2 23612272 24018930 25762506056263312511062832 = 35402258975407884096809244
  refine runQuadMassHi28_step (W := 406658) (by decide +kernel) (by decide +kernel) qseg_283_2 ?_
  change runQuadMassHi28 256 524288 1 24018930 24018930 35402258975407884096809244 = 35402258975407884096809244
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
