import GBLinnikPureDir12WideCaps
namespace GBLinnikPureDir7.Wide12
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem wideCapBlock12 : weightBlockCheck 12 = true := by decide +kernel
end GBLinnikPureDir7.Wide12
