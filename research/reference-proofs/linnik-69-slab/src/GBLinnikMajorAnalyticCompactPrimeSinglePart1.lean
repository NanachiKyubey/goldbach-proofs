import GBLinnikMajorAnalyticCompactPrimeQuarter4
import GBLinnikMajorAnalyticCompactPrimeQuarter5
import GBLinnikMajorAnalyticCompactPrimeQuarter6
import GBLinnikMajorAnalyticCompactPrimeQuarter7
import GBLinnikMajorAnalyticCompactPrimeSplit64
namespace GBLinnikMajorAnalyticCompactGeometryPull
theorem block5 : primeBlock 1280 1536 = 148190947463009339122093756137812321368040206042474168753373276466964918428696138276007594615453910044030538591 := by
  rw [block_split (a:=1280) (b:=1472) (c:=1536) (by decide) (by decide),quarter7]
  rw [block_split (a:=1280) (b:=1408) (c:=1472) (by decide) (by decide),quarter6]
  rw [block_split (a:=1280) (b:=1344) (c:=1408) (by decide) (by decide),quarter5]
  rw [quarter4] <;> decide
end GBLinnikMajorAnalyticCompactGeometryPull
