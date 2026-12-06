import Goldbach.DoubleSieve6Data225DegreeD2
import Goldbach.DoubleSieve6Data225PriceValues
import Goldbach.DoubleSieve6Data225ChargesD2Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactDegreePeaksD2 : compactPacketsD2.all compactPeakCheck = true := by
  exact compactChargeCheck_peaks priceD2Chunk001_checked

theorem compactDegreePriceD2_left (b : CompactComponent) :
    (compactPacketPrices compactPacketsD2 b).1.value = (compactDegreePriceD2 b).1.value := by
  exact (compactChargeCheck_prices priceD2Chunk001_checked b).1

theorem compactDegreePriceD2_right (b : CompactComponent) :
    (compactPacketPrices compactPacketsD2 b).2.value = (compactDegreePriceD2 b).2.value := by
  exact (compactChargeCheck_prices priceD2Chunk001_checked b).2

end Goldbach.DS6.Finite
