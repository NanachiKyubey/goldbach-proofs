import GBLinnikMajorAnalyticCompactPrefixMemoBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem prefBlock2 : (((List.range 500).drop 100).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
theorem prefBlock3 : (((List.range 500).drop 150).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
