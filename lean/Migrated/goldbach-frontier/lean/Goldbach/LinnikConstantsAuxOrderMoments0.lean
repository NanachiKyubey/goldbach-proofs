import Goldbach.LinnikConstantsAuxOrderMomentData

namespace Goldbach.Linnik

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem tile0 : (orderTile checkedOrderBlocks 0).moments 1 = (493047214917, 63747561306867) := by
  decide +kernel

private theorem tile1 : (orderTile checkedOrderBlocks 1).moments 257 = (495429709646, 190651882733797) := by
  decide +kernel

private theorem tile2 : (orderTile checkedOrderBlocks 2).moments 513 = (495734201452, 317686985229779) := by
  decide +kernel

private theorem tile3 : (orderTile checkedOrderBlocks 3).moments 769 = (495676089842, 444555461953430) := by
  decide +kernel

private theorem tile4 : (orderTile checkedOrderBlocks 4).moments 1025 = (495744108983, 571541063799169) := by
  decide +kernel

private theorem tile5 : (orderTile checkedOrderBlocks 5).moments 1281 = (495601513989, 698244394039814) := by
  decide +kernel

private theorem tile6 : (orderTile checkedOrderBlocks 6).moments 1537 = (495406192672, 824738470121199) := by
  decide +kernel

private theorem tile7 : (orderTile checkedOrderBlocks 7).moments 1793 = (495845566628, 952381512339233) := by
  decide +kernel

private theorem tile8 : (orderTile checkedOrderBlocks 8).moments 2049 = (496452030166, 1080747334899091) := by
  decide +kernel

private theorem tile9 : (orderTile checkedOrderBlocks 9).moments 2305 = (495524565239, 1205640713260455) := by
  decide +kernel

private theorem tile10 : (orderTile checkedOrderBlocks 10).moments 2561 = (495341248654, 1331924426602481) := by
  decide +kernel

private theorem tile11 : (orderTile checkedOrderBlocks 11).moments 2817 = (496154823513, 1461133481446122) := by
  decide +kernel

private theorem tile12 : (orderTile checkedOrderBlocks 12).moments 3073 = (495148424644, 1584898944226432) := by
  decide +kernel

private theorem tile13 : (orderTile checkedOrderBlocks 13).moments 3329 = (495712380545, 1713525965386548) := by
  decide +kernel

private theorem tile14 : (orderTile checkedOrderBlocks 14).moments 3585 = (496806400952, 1844622874477616) := by
  decide +kernel

private theorem tile15 : (orderTile checkedOrderBlocks 15).moments 3841 = (494894116451, 1964230701941221) := by
  decide +kernel

theorem orderMoments0 (i : ℕ) (hlo : 0 ≤ i) (hhi : i < 16) :
    (orderTile checkedOrderBlocks i).moments (256 * i + 1) = checkedOrderMoments[i]?.getD (0, 0) := by
  interval_cases i
  · exact tile0
  · exact tile1
  · exact tile2
  · exact tile3
  · exact tile4
  · exact tile5
  · exact tile6
  · exact tile7
  · exact tile8
  · exact tile9
  · exact tile10
  · exact tile11
  · exact tile12
  · exact tile13
  · exact tile14
  · exact tile15

end Goldbach.Linnik
