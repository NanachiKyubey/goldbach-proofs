import GBLinnikMajorAnalyticCompactPrefixMemoBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem prefBlock4 : (((List.range 500).drop 200).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
theorem prefBlock5 : (((List.range 500).drop 250).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
