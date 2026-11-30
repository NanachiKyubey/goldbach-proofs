import GBLinnikMajorAnalyticCompactPrimeFast
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem quarter6 : primeBlock 1408 1472 = 55201210562212603267787029180922003 := by
  rw [←fastPrimeBlock_eq]
  decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
