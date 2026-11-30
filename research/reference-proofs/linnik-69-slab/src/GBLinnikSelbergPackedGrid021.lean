import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock51200_52000 : batchVector 51200 52000 = #v[322, 11648718753, 601110612687670, 301048125317096, 450257613664398, 225585378792329, 502304701778138, 253282614959468, 376818065146726, 187636613315389] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock52000_52800 : batchVector 52000 52800 = #v[325, 11474856412, 601268117790770, 306662431066848, 463841578948856, 229375344843130, 493875149438887, 253068363356098, 378392321858479, 190696819379801] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
