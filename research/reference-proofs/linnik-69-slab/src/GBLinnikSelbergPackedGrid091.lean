import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock162400_163200 : batchVector 162400 163200 = #v[324, 3727286960, 606825672499170, 302638385997581, 455029028283436, 228229484395919, 501617520273181, 251192585663902, 375654238935412, 188598970731890] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock163200_164000 : batchVector 163200 164000 = #v[322, 3587459389, 586901833509482, 301564012599787, 450187994845426, 230724958600301, 494349146772277, 252557795614795, 376948054976659, 194022496833136] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
