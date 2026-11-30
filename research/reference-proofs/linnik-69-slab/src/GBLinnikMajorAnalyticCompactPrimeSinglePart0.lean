import GBLinnikMajorAnalyticCompactPrimeQuarter0
import GBLinnikMajorAnalyticCompactPrimeQuarter1
import GBLinnikMajorAnalyticCompactPrimeQuarter2
import GBLinnikMajorAnalyticCompactPrimeQuarter3
import GBLinnikMajorAnalyticCompactPrimeSplit64
namespace GBLinnikMajorAnalyticCompactGeometryPull
theorem block4 : primeBlock 1024 1280 = 114137011352762466980117931150245542473719436883329409539588216670274479196621944327686659505013127464620773 := by
  rw [block_split (a:=1024) (b:=1216) (c:=1280) (by decide) (by decide),quarter3]
  rw [block_split (a:=1024) (b:=1152) (c:=1216) (by decide) (by decide),quarter2]
  rw [block_split (a:=1024) (b:=1088) (c:=1152) (by decide) (by decide),quarter1]
  rw [quarter0] <;> decide
end GBLinnikMajorAnalyticCompactGeometryPull
