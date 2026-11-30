import GBLinnikMajorAnalyticCompactPrimeFast
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem quarter11 : primeBlock 1728 1792 = 164631016011157872351560694541 := by
  rw [←fastPrimeBlock_eq]
  decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
