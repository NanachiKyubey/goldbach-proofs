import GBLinnikMajorAnalyticCompactPrefixMemoBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem prefBlock8 : (((List.range 500).drop 400).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
theorem prefBlock9 : (((List.range 500).drop 450).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
