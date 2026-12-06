import Goldbach.DoubleSieve6Data225GeometryD2Part01
import Goldbach.DoubleSieve6Data225ChargeCheck

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD2Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨25813551782418194325280000000, 0⟩, ⟨25813553706555890466140000000, 0⟩)
  | .score2 => (⟨174568994062455023879114120116, 0⟩, ⟨174569131253047197208969984922, 0⟩)
  | .score3 => (⟨25813551782418194325280000000, 0⟩, ⟨25813553706555890466140000000, 0⟩)
  | .score4 => (⟨24941755090529139290456890572, 0⟩, ⟨24941760173315901869867582536, 0⟩)
  | .residual1 => (⟨25813551782418194325280000000, 0⟩, ⟨25813553706555890466140000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨382163483455112994320820000000, 0⟩, ⟨382164048200245725728760000000, 0⟩)

theorem priceD2Chunk001_checked : compactChargeCheck geometryD2Chunk001 priceD2Chunk001 = true := by decide +kernel

end Goldbach.DS6.Finite
