import Goldbach.LinnikConstantsAuxOrderMomentData

namespace Goldbach.Linnik

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem tile16 : (orderTile checkedOrderBlocks 16).moments 4097 = (495553471049, 2093575686458107) := by
  decide +kernel

private theorem tile17 : (orderTile checkedOrderBlocks 17).moments 4353 = (496379578082, 2224197110939538) := by
  decide +kernel

private theorem tile18 : (orderTile checkedOrderBlocks 18).moments 4609 = (495615942834, 2347703159142563) := by
  decide +kernel

private theorem tile19 : (orderTile checkedOrderBlocks 19).moments 4865 = (495660819140, 2474777576117982) := by
  decide +kernel

private theorem tile20 : (orderTile checkedOrderBlocks 20).moments 5121 = (496043950342, 2603701407186131) := by
  decide +kernel

private theorem tile21 : (orderTile checkedOrderBlocks 21).moments 5377 = (495557739931, 2728018088883807) := by
  decide +kernel

private theorem tile22 : (orderTile checkedOrderBlocks 22).moments 5633 = (495556549983, 2854827989147517) := by
  decide +kernel

private theorem tile23 : (orderTile checkedOrderBlocks 23).moments 5889 = (496244143095, 2985855281086955) := by
  decide +kernel

private theorem tile24 : (orderTile checkedOrderBlocks 24).moments 6145 = (495561795535, 3108648472748965) := by
  decide +kernel

private theorem tile25 : (orderTile checkedOrderBlocks 25).moments 6401 = (495024666182, 3231888327848932) := by
  decide +kernel

private theorem tile26 : (orderTile checkedOrderBlocks 26).moments 6657 = (496943451900, 3371685662213948) := by
  decide +kernel

private theorem tile27 : (orderTile checkedOrderBlocks 27).moments 6913 = (495095472638, 3485957002341744) := by
  decide +kernel

private theorem tile28 : (orderTile checkedOrderBlocks 28).moments 7169 = (495794971382, 3617720375175168) := by
  decide +kernel

private theorem tile29 : (orderTile checkedOrderBlocks 29).moments 7425 = (496553782543, 3750477570018108) := by
  decide +kernel

private theorem tile30 : (orderTile checkedOrderBlocks 30).moments 7681 = (494886256018, 3864563551095663) := by
  decide +kernel

private theorem tile31 : (orderTile checkedOrderBlocks 31).moments 7937 = (496007870880, 4000203632114945) := by
  decide +kernel

theorem orderMoments1 (i : ℕ) (hlo : 16 ≤ i) (hhi : i < 32) :
    (orderTile checkedOrderBlocks i).moments (256 * i + 1) = checkedOrderMoments[i]?.getD (0, 0) := by
  interval_cases i
  · exact tile16
  · exact tile17
  · exact tile18
  · exact tile19
  · exact tile20
  · exact tile21
  · exact tile22
  · exact tile23
  · exact tile24
  · exact tile25
  · exact tile26
  · exact tile27
  · exact tile28
  · exact tile29
  · exact tile30
  · exact tile31

end Goldbach.Linnik
