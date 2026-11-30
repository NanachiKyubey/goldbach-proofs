import GBLinnikMajorAnalyticCompactPrefixMemoBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem prefBlock6 : (((List.range 500).drop 300).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
theorem prefBlock7 : (((List.range 500).drop 350).take 50).all (fun b => decide (expectPrefix b))=true := by decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
