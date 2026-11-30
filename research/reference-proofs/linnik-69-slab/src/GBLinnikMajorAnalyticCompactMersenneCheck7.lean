import GBLinnikMajorAnalyticCompactMersenneCheckBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedLag21 :
    ((lagItems.drop 126).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag22 :
    ((lagItems.drop 132).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel

end GBLinnikMajorAnalyticCompactGeometryPull
