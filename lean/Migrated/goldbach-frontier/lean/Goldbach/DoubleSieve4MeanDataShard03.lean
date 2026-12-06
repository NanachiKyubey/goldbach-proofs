import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk12 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [87] 87 119 =
      1161969455709192116515383119 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [87] 87 119 =
      8546982444976581176209766779 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [87] 87 119 =
      2283089913763520430076476201 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [87] 87 119 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk13 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [87] 119 138 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [87] 119 138 =
      1446840167539857105556809699 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [87] 119 138 =
      250430840292175499650062035 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [87] 119 138 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk14 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [88] 88 121 =
      1050502709814619461869670819 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [88] 88 121 =
      8266761094068885716748531284 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [88] 88 121 =
      2143077235300756148246081935 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [88] 88 121 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk15 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [88] 121 137 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [88] 121 137 =
      1058289688170967198344003587 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [88] 121 137 =
      180959581884772035373167914 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [88] 121 137 =
      0 := by
  decide +kernel

end Goldbach.DS4Mean
