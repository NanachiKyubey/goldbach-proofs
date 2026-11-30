import GBLinnikMajorAnalyticCompactMersenneCheckBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedLag12 :
    ((lagItems.drop 72).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag13 :
    ((lagItems.drop 78).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag14 :
    ((lagItems.drop 84).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel

end GBLinnikMajorAnalyticCompactGeometryPull
