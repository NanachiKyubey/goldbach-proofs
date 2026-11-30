import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock172000_172800 : batchVector 172000 172800 = #v[328, 3608452698, 622093569440342, 304614219953822, 462913752538046, 229711202475469, 515830343758942, 254704107574045, 385208010689668, 191910416121529] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock172800_173600 : batchVector 172800 173600 = #v[326, 3564566408, 617408337653696, 302704587379791, 454609669449903, 227044718096009, 512119755225522, 253575653252509, 375693969862644, 187783225023358] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
