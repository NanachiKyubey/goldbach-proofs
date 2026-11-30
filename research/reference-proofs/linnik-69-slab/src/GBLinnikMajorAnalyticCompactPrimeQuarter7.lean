import GBLinnikMajorAnalyticCompactPrimeFast
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem quarter7 : primeBlock 1472 1536 = 38344481961062049856380289789 := by
  rw [←fastPrimeBlock_eq]
  decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
