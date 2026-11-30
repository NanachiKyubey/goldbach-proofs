import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock124400_125200 : batchVector 124400 125200 = #v[324, 4844301700, 604570399395180, 301407105860674, 458988099021250, 224361012729488, 506276073126063, 254717691214150, 385121180935549, 187183108349637] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock125200_126000 : batchVector 125200 126000 = #v[321, 4775088364, 599716694532587, 302587005539831, 443374879928149, 225529907228133, 495017375934747, 249337793073316, 369092117909257, 186970024030862] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
