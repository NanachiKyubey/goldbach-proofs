import Goldbach.DoubleSieve6Data225DegreeD4
import Goldbach.DoubleSieve6Data225PriceValues
import Goldbach.DoubleSieve6Data225ChargesD4Part01
import Goldbach.DoubleSieve6Data225ChargesD4Part01B
import Goldbach.DoubleSieve6Data225ChargesD4Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactDegreePeaksD4 : compactPacketsD4.all compactPeakCheck = true := by
  simp only [compactPacketsD4, List.all_append, Bool.and_self,
    compactChargeCheck_peaks priceD4Chunk001_checked,
    compactChargeCheck_peaks priceD4Chunk002_checked,
    compactChargeCheck_peaks priceD4Chunk003_checked,
    compactChargeCheck_peaks priceD4Chunk004_checked,
    compactChargeCheck_peaks priceD4Chunk005_checked,
    compactChargeCheck_peaks priceD4Chunk006_checked]

theorem compactDegreePriceD4_left (b : CompactComponent) :
    (compactPacketPrices compactPacketsD4 b).1.value = (compactDegreePriceD4 b).1.value := by
  simp only [compactPacketsD4, compactPacketPrices_append_left,
    (compactChargeCheck_prices priceD4Chunk001_checked b).1,
    (compactChargeCheck_prices priceD4Chunk002_checked b).1,
    (compactChargeCheck_prices priceD4Chunk003_checked b).1,
    (compactChargeCheck_prices priceD4Chunk004_checked b).1,
    (compactChargeCheck_prices priceD4Chunk005_checked b).1,
    (compactChargeCheck_prices priceD4Chunk006_checked b).1]
  cases b <;> norm_num [compactDegreePriceD4, DS5Score.Lanes.value, priceD4Chunk001,
    priceD4Chunk002,
    priceD4Chunk003,
    priceD4Chunk004,
    priceD4Chunk005,
    priceD4Chunk006]

theorem compactDegreePriceD4_right (b : CompactComponent) :
    (compactPacketPrices compactPacketsD4 b).2.value = (compactDegreePriceD4 b).2.value := by
  simp only [compactPacketsD4, compactPacketPrices_append_right,
    (compactChargeCheck_prices priceD4Chunk001_checked b).2,
    (compactChargeCheck_prices priceD4Chunk002_checked b).2,
    (compactChargeCheck_prices priceD4Chunk003_checked b).2,
    (compactChargeCheck_prices priceD4Chunk004_checked b).2,
    (compactChargeCheck_prices priceD4Chunk005_checked b).2,
    (compactChargeCheck_prices priceD4Chunk006_checked b).2]
  cases b <;> norm_num [compactDegreePriceD4, DS5Score.Lanes.value, priceD4Chunk001,
    priceD4Chunk002,
    priceD4Chunk003,
    priceD4Chunk004,
    priceD4Chunk005,
    priceD4Chunk006]

end Goldbach.DS6.Finite
