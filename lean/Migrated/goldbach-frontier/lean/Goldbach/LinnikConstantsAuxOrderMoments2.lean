import Goldbach.LinnikConstantsAuxOrderMomentData

namespace Goldbach.Linnik

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem tile32 : (orderTile checkedOrderBlocks 32).moments 8193 = (496032225175, 4127464361225104) := by
  decide +kernel

private theorem tile33 : (orderTile checkedOrderBlocks 33).moments 8449 = (495361254603, 4248666262640178) := by
  decide +kernel

private theorem tile34 : (orderTile checkedOrderBlocks 34).moments 8705 = (495776212583, 4379091446546043) := by
  decide +kernel

private theorem tile35 : (orderTile checkedOrderBlocks 35).moments 8961 = (496314244158, 4510977381286198) := by
  decide +kernel

private theorem tile36 : (orderTile checkedOrderBlocks 36).moments 9217 = (495339588125, 4628920537338945) := by
  decide +kernel

private theorem tile37 : (orderTile checkedOrderBlocks 37).moments 9473 = (495680689594, 4758954408877067) := by
  decide +kernel

private theorem tile38 : (orderTile checkedOrderBlocks 38).moments 9729 = (496225762915, 4891258513360761) := by
  decide +kernel

private theorem tile39 : (orderTile checkedOrderBlocks 39).moments 9985 = (495349571865, 5009438232616391) := by
  decide +kernel

private theorem tile40 : (orderTile checkedOrderBlocks 40).moments 10241 = (495319488926, 5135827726953997) := by
  decide +kernel

private theorem tile41 : (orderTile checkedOrderBlocks 41).moments 10497 = (496649974208, 5276809638737837) := by
  decide +kernel

private theorem tile42 : (orderTile checkedOrderBlocks 42).moments 10753 = (495150047221, 5387669466289826) := by
  decide +kernel

private theorem tile43 : (orderTile checkedOrderBlocks 43).moments 11009 = (495794367657, 5521522050586993) := by
  decide +kernel

private theorem tile44 : (orderTile checkedOrderBlocks 44).moments 11265 = (496937787582, 5661633870543000) := by
  decide +kernel

private theorem tile45 : (orderTile checkedOrderBlocks 45).moments 11521 = (494960253144, 5765847582710767) := by
  decide +kernel

private theorem tile46 : (orderTile checkedOrderBlocks 46).moments 11777 = (495492778269, 5898752751943974) := by
  decide +kernel

private theorem tile47 : (orderTile checkedOrderBlocks 47).moments 12033 = (496157999962, 6033707325458375) := by
  decide +kernel

theorem orderMoments2 (i : ℕ) (hlo : 32 ≤ i) (hhi : i < 48) :
    (orderTile checkedOrderBlocks i).moments (256 * i + 1) = checkedOrderMoments[i]?.getD (0, 0) := by
  interval_cases i
  · exact tile32
  · exact tile33
  · exact tile34
  · exact tile35
  · exact tile36
  · exact tile37
  · exact tile38
  · exact tile39
  · exact tile40
  · exact tile41
  · exact tile42
  · exact tile43
  · exact tile44
  · exact tile45
  · exact tile46
  · exact tile47

end Goldbach.Linnik
