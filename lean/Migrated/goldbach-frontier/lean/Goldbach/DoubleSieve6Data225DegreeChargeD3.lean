import Goldbach.DoubleSieve6Data225DegreeD3
import Goldbach.DoubleSieve6Data225PriceValues
import Goldbach.DoubleSieve6Data225ChargesD3Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactDegreePeaksD3 : compactPacketsD3.all compactPeakCheck = true := by
  exact compactChargeCheck_peaks priceD3Chunk001_checked

theorem compactDegreePriceD3_left (b : CompactComponent) :
    (compactPacketPrices compactPacketsD3 b).1.value = (compactDegreePriceD3 b).1.value := by
  exact (compactChargeCheck_prices priceD3Chunk001_checked b).1

theorem compactDegreePriceD3_right (b : CompactComponent) :
    (compactPacketPrices compactPacketsD3 b).2.value = (compactDegreePriceD3 b).2.value := by
  exact (compactChargeCheck_prices priceD3Chunk001_checked b).2

end Goldbach.DS6.Finite
