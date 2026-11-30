import GBLinnikMajorAnalyticCompactMersenneCheckBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedLag9 :
    ((lagItems.drop 54).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag10 :
    ((lagItems.drop 60).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag11 :
    ((lagItems.drop 66).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel

end GBLinnikMajorAnalyticCompactGeometryPull
