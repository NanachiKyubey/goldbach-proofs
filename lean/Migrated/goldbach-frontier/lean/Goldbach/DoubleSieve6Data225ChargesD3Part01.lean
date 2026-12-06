import Goldbach.DoubleSieve6Data225GeometryD3Part01
import Goldbach.DoubleSieve6Data225ChargeCheck

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD3Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 166037611758076343789680000000⟩, ⟨0, 166037301468687020953380000000⟩)
  | .score2 => (⟨0, 18912672897261162149586254226⟩, ⟨0, 18912637572573718996351932004⟩)
  | .score3 => (⟨26143746205786923800580000000, 0⟩, ⟨26143773810359968604680000000, 0⟩)
  | .score4 => (⟨28292527750378757830761777424, 0⟩, ⟨28292568020387965251591379378, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨18912638956944929111079596766, 0⟩, ⟨18912674281631560197214074482, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨5196699810666095033988, 0⟩, ⟨5196703890873227329338, 0⟩)
  | .rough => (⟨231393779349821138174560000000, 0⟩, ⟨231395199695457882310800000000, 0⟩)

theorem priceD3Chunk001_checked : compactChargeCheck geometryD3Chunk001 priceD3Chunk001 = true := by decide +kernel

end Goldbach.DS6.Finite
