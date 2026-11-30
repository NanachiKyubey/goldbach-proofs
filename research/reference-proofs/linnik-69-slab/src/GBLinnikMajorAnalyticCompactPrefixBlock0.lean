import GBLinnikMajorAnalyticCompactPrefixMemoBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem prefBlock0 : (((List.range 500).drop 0).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
theorem prefBlock1 : (((List.range 500).drop 50).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
